import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x112a23)) (.fork (leaf 0xfa1b43584d) (leaf 0x149862))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xeedd63aa)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xb7d68236)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x122e3e272)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1021e43b839) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x109e0c264)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x124818)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1418d2)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x12620c09803)) (.fork (leaf 0x1e61ec39853) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12f8ae)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc7d8830e)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x132e5e27c)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17a2ec4e89b)) (leaf 0x15e2444788b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x114621440)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xe2dbe37a)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x148e8a288)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 6 6 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 71 [72, 69, 87] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x85)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc0d7a2f2)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12a64d276)) (leaf 0x2023846e8d9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xf61cc2d853)) (.fork (leaf 0x18628c41803) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x134838)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdd5b324a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x142e7e284)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xea1541a815)) (.fork (leaf 0xea1cc2a835) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1035ff260)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x122814)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x137e6827e)) (leaf 0x1ea394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3cc728e3)) (leaf 0x11218f)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe7dc8250)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x14f69728c)) (leaf 0x1fa3d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 34 7 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(bitC h 6 1 2 (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da1b42682d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x12c828)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xbcd722e2)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x126645274)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xea1942a845)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ce12266)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12589a)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1428d4)) (leaf 0x1da3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1005f93f0)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xcbd9031e)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x134e624c2)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be35c678c7)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x11762726c)) (leaf 0x3a43c86d0d41a630849052))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1288a0)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14c69128a)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 22 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 7 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 29 4 (by decide))⟩,(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x79072)) (.fork (leaf 0x1e61ec3a873) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xfb5ef25c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc4581300)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13d84a)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023f44087d)) (.fork (leaf 0x13623445883) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11161b434)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe05b924c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x145e84286)) (leaf 0x1fe3bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x7a0d416825)) (.fork (leaf 0xf21dc39837) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x105e04406)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x123816)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13a66d4d8)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x11a804)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11ee36270)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xeb5cf252)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x153ea028e)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 5 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023f47a8dd)) (.fork (leaf 0xfa1b43284d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf0dda256)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb9d6c236)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x124e42274)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722dc1c837)) (.fork (leaf 0xfe1ec3585b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10ae0e264)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd8daa248)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13e675282)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1322240c809)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14e86c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xff5f725e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xc9d8c240)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x133e604be)) (leaf 0x1ea3b4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ee39c5b8a7)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x115623444)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xe3dc037e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x149e8c288)) (leaf 0x2023c4768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 2 6 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 11 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 7 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 14 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 43 7 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x5602c)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf95eb25a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc2d7e23c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12c651278)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee1cc33863)) (.fork (leaf 0x15226444809) (leaf 0x2b5))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x110619430)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x144e82286)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xbe16c0f81b)) (.fork (leaf 0xfa1d42a835) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x131832)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xd1d9c244)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x140850)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xb1d5c2b6)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x138840)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe95cb252)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x14785e)) (leaf 0x1141f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 0 4 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 46 0 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023e470881)) (.fork (leaf 0xde1ac3384f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf4de2258)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11d88a)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x128649276)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xbe16c2784b)) (.fork (leaf 0x14622c41803) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x10de14266)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xdc5b124a)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x141e7c284)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xde13c1780f)) (.fork (leaf 0xf21d439835) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1025fd260)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xcdd94242)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x136e6627e)) (leaf 0x1ea3b4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de3ac678cb)) (leaf 0x31c3385709e12023c4300e)) (.fork (.fork (leaf 0xe615429843) (leaf 0x118e2a26c)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe6dc6250)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14d69328a)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 12 5 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 41 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 38 4 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 71 [72, 67, 79, 87, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x640a813024043084)) (.fork (leaf 0x1e61dc39853) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xfc5f13e0)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xc658523e)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13065927a)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1be33c4f88f)) (leaf 0x13a2444688b)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11361f26a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x12781e)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x144858)) (leaf 0x1fe3bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee1dc39837) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1328b4)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd55a3246)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13b66f4dc)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xb5d64234)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1398c2)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xed5d3254)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1566a5290)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 70 [69, 72, 78] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 10 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 1 5 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023e47a8d9)) (.fork (leaf 0xda1ac2682d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12b8a6)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb8d6a236)) (leaf 0x115197)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x13a844)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xea1cc1a833)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10a60d264)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd7da8248)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x13de74282)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x18620c21803)) (.fork (leaf 0x1e61cc31853) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfedf625e)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x120810)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13365f4bc)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da394568a5)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0xc214426849) (leaf 0x114e22442)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xe35bf37c)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14968b288)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 10 1 4 (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(prev h 14 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 43 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x87)) (.fork (leaf 0x1de1bc3382f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf85e925a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11e80c)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13c8c8)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xd219c32863)) (.fork (leaf 0x15224444809) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10fe18268)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12681c)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x143856)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x13e25c0f817)) (.fork (leaf 0xf21d42a835) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x103e00260)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xd0d9a244)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13866927e)) (leaf 0x1ea39452865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb0d5a2b2)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xb215429815) (leaf 0x11be3026e)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x129822)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x15069928c)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 23 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 0 2 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023f470881)) (.fork (leaf 0xe21bc2782f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x10213d) (leaf 0xf3de0258)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xbdd742e6)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x13b846)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xa213c2684b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10d613266)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xdbdb024a)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14167b284)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1308b0)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x121892)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13f8ce)) (leaf 0x1ea3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee39c6b8c7)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xb615429813) (leaf 0x117e2826c)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe65c5250)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x14ce9228a)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 41 4 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x610a212422843084)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xfbdf025c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11f80e)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12f65727a)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2b44e88d)) (.fork (leaf 0x19623c45883) (leaf 0x63e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x111e1c436)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xe0dba24c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x146685286)) (leaf 0x1de3ac738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xea1941a825)) (.fork (leaf 0xfe1dc39837) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x106e06262)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd45a1246)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb4d62234)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11fe38270)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x12a8a4)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x148860)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 10 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 1 3 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da1b43284d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf1ddc256)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xbbd702de)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x125643484)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xba15426845)) (.fork (leaf 0x102a03) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1338b6)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd9dac248)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13f677282)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19222424809)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xffdf825e)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xcad8e240)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1346614c0)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc5a8b3)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x1368bc)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xe45c1380)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1458da)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 22 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 7 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 14 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x6704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14c868))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x12e8ac)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc357f2fc)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12d653278)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023c440871)) (.fork (leaf 0x1922a444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x110e1a432)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdfdb824c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x145683286)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1422741081d)) (.fork (leaf 0x1ea1d432855) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x105603262)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xd259d338)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xd619431823) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xb2d5e2ba)) (leaf 0x14224446889)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11de34270)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xea5cd252)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x152e9e28e)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 0 6 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x20238460881)) (.fork (leaf 0xfe1bc3584f) (leaf 0x14b866))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf5de4258)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xbfd782ee)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12964b276)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c2884f)) (.fork (leaf 0x14624c41803) (leaf 0x15787e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10e615266)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xdcdb224a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14267d284)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xba1540e815)) (.fork (leaf 0xea1cc32855) (leaf 0x150870))) (.fork (.fork (leaf 0xa212422809) (leaf 0x102dfe260)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xced96242)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13766727e)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d239c728e3)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1378be)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xe75c7250)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x14685c)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 23 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 38 5 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc31833) (leaf 0x14d86a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfcdf23e2)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc758723e)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13165b27a)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17a2d44e895)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xc214427849) (leaf 0x113e2043e)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe25bd24e)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x148689288)) (leaf 0x1fe3bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1021e43b869) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10960b264)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xd5da4346)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13be704de)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb6d66234)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x121e3c272)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xee5d5254)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1576a7290)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 28 4 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023e47a8e9)) (.fork (leaf 0xfa1b43582d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12b826)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb8569236)) (leaf 0x32c2d84f09812e24843016)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12363f272)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x720dc1a833)) (.fork (leaf 0xfa1ec3985b) (leaf 0x154878))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x109e0c416)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x124898)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13d673282)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14620c11803)) (.fork (leaf 0x1e61ec39833) (leaf 0x168eca592))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfe5f525e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xc8589310)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13365f27c)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x17e2ec4f89b)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0xe214427811) (leaf 0x114e2226a)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xe35bf24e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x148e8a512)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 2 3 (by decide))⟩,(low h 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 14 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x7)) (.fork (leaf 0xde19c2782f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf7de825a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xc157b2f4)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13c848)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x20238440861)) (.fork (leaf 0x13224444809) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1348b8)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xdd5b3364)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x142e7e4fa)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7e0dc0f817)) (.fork (leaf 0xf21d432855) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1035ff3fc)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x122894)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x137e684ce)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3ac738e3)) (leaf 0x11318f)) (.fork (.fork (leaf 0xb215429845) (leaf 0x11b62f26e)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe7dc838e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x14fe9828c)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 23 6 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xe21bc3584f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x12c8a8)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xbd5732e4)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x126e46274)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xde19c27847)) (.fork (leaf 0x1021fc3d877) (leaf 0x185703604))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10ce12422)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdb5af24a)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x140e7a284)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xda1341680d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x130830)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x121812)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13f84e)) (leaf 0x1ea3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1de39c678c7)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11762744c)) (leaf 0x1111d3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe5dc4250)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14c691520)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 29 4 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 15 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2102202402803004)) (.fork (leaf 0xf61dc39863) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xfb5ef3dc)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc4d82302)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13d8ca)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023fc4087f)) (.fork (leaf 0x19623445883) (leaf 0x2bf))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x111e1c268)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe05b9370)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x145e84506)) (leaf 0x1de3ac738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x15a29416825)) (.fork (leaf 0xf21dc33837) (leaf 0x152874))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x106605262)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x123896)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13ae6e280)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xb4561234)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11f637270)) (leaf 0x1be36c6585b))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12a824)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1546a128e)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 5 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 1 2 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023f4768dd)) (.fork (leaf 0xda1942682d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf15db256)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xba56d236)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x125643274)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x20230440841)) (.fork (leaf 0xf61cc3585b) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10ae0e41a)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd95ab248)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x13ee76282)) (leaf 0x1de3b4758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15222414809)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xff5f73ec)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xca58d240)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13466127c)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17a2ec5a8b3)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x13683c)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xe45c124e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x149e8c516)) (leaf 0x1ee3d4798b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 2 7 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 11 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 7 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 14 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x5702e)) (.fork (leaf 0x1021c428831) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12e82c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xc357f23c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12ce52278)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xf61cc35863)) (.fork (leaf 0x19226444809) (leaf 0x2b7))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x110e1a268)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xdf5b736c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x144e82502)) (leaf 0x1da3ac5686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13e26c0f81b)) (.fork (leaf 0xea1942a835) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1318b2)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd1d9c336)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1408d0)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb255d2b8)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1388c0)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe9dcc252)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1478de)) (leaf 0x1f23dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 5 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 16 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023c470881)) (.fork (leaf 0xde1ac3382f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf55e3258)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbf57723a)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x128e4a276)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x18622c41803) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10de14426)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdc5b1360)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x141e7c4f6)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x7a0d40e815)) (.fork (leaf 0xfa1d439835) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1025fd3f8)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xce595242)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x136e664ca)) (leaf 0x1ea3b4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ee3cc6b8d3)) (leaf 0x31c3385709011e2284300e)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13783e)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xe6dc638a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x14d693524)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 19 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 41 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 38 4 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 71 [72, 69, 67, 87, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf61cc31853) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfcdf225c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc6d8623e)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x130e5a27a)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1de33c5788f)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x113e2026a)) (leaf 0x3a03c0700d119832048050))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x12789e)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1448d8)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x620bc1682b)) (.fork (leaf 0xfe1dc33837) (leaf 0x153876))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x108e0a264)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd5da4246)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13be70280)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb6565234)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12163b272)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xeddd4254)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x156ea6290)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 6 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 4 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 1 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x10ea1b)) (.fork (leaf 0xe21b43284d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf05d9256)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb956b236)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x13a8c4)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xee1cc1b833)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10a60d418)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd85a9248)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xd219431845) (leaf 0x13de744e6)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x12222408809)) (.fork (leaf 0x1e61cc31833) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfedf63ea)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x120890)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x133e6027c)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de39c578a7)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xe214426849) (leaf 0x11562326a)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xe3dc024e)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14968b514)) (leaf 0x2023c4768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 18 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 2 5 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 14 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 43 6 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x4f01e)) (.fork (leaf 0xfe1bc2782f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xf8dea25a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11e88c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12be50278)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xea1cc32863)) (.fork (leaf 0x19224444809) (leaf 0x2b3))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x110619268)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xdedb624c)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x144681286)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x13a26c0e81b)) (.fork (leaf 0xfa1d432835) (leaf 0x151872))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x103e003fe)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xd159b244)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1386694d0)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xb155b2b4)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xea15429845) (leaf 0x11c63126e)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1298a2)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x150e9a28c)) (leaf 0x3e83f07c0f51c83505a074))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 23 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 0 3 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 45 7 (by decide))⟩,(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023e478881)) (.fork (leaf 0xfe1bc35867) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf45e1258)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11d80a)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x13b8c6)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xba16c2684b)) (.fork (leaf 0x12622c41803) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde14427847) (leaf 0x10d613424)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdbdb035e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14167b4f4)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xbe13c0f80f)) (.fork (leaf 0xf21d439855) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x101dfc260)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xcd593242)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13666527e)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be36c678cb)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11862926c)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe65c5388)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x14ce92522)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 12 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 41 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2402803004003004)) (.fork (leaf 0x1e61dc39863) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xfbdf03de)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11f88e)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12fe5827a)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2bc4f88f)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13583a)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe0dba372)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x146685508)) (leaf 0x1de3ac7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x7e0dc17827)) (.fork (leaf 0xee1cc33837) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x107607262)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd4da2246)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13b66f280)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xb5563234)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x139842)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xecdd2254)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1488e0)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 13 7 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 10 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 1 4 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xfa1b42682d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf25dd256)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xbc5712e0)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x125e44274)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xda19426845)) (.fork (leaf 0x1021f43d83d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10c611266)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12581a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x142854)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xba1340e80d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce12423843) (leaf 0xffdf83ee)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xcb58f240)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x134e6227c)) (leaf 0x1da3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17e2ec5b8b3)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x116e2626c)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x128820)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14be9028a)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 22 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 7 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x6a054)) (.fork (leaf 0xf61d439863) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xfadee25c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc3d802fe)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12de54278)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023e440879)) (.fork (leaf 0x11e23445883) (leaf 0x2bb))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11161b268)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xdfdb836e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x145683504)) (leaf 0x1e23bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea1d432835) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x105e04262)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd2d9e33a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13a66d280)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xb355f2bc)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11e635270)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xeadce252)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x15369f28e)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 13 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 0 7 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x5)) (.fork (leaf 0xde1ac2782f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12d8aa)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xc05792f0)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x129e4c276)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xba16c2a853)) (.fork (leaf 0x18624c41803) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x10e615428)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xdcdb2362)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14267d4f8)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13a2540e815)) (.fork (leaf 0xea1cc32835) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb212422809) (leaf 0x102dfe3fa)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0xcf597242)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1376674cc)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac728e3)) (leaf 0x10d18f)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11a62d26e)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe75c738c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1468dc)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 34 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 38 5 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x11620c05803)) (.fork (leaf 0x1e61ec39863) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12f82e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc758730c)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13e8cc)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be35c4f897)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xe214427849) (leaf 0x11462126a)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe2dbe24e)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x148689510)) (leaf 0x1fe3bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1622b41882d)) (.fork (leaf 0x1021e43b859) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x10960b414)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd65a5348)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x141852)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x11b806)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12263d272)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xee5d53a8)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x157ea8290)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39b61398e269cd70b6c16c8dcc9cd30acc15c8dd09ccf329465a4e1d9c3a2c0a732ce1d1601398e70e8afe9cc3387457e4e5f9c3a2bea701ce03143939767018a1a9cb7380c50c4e599c06285a72bce03142937f66fe8a0e9cab37f45064e539bfa282a728cdfd1411393e6fe8a069c0338044f84e4d9c0227ba725ce0113d9392670089ea9c8f38044f44e459c2a2782721cdff131539066ff89889c7f37fc4c34e3d9bfe261271dce0b12d1381670289589c7338144ab4e079c0e252a6fdce071291383e49d8e0f1bf624b271bce0f125138d641086629c6720942814e31904a1372717c82509b538b641284d89c571fd4714c6750ed5389e19f832e9c4b20ac2e888bb0b9d388e2af85611079388607188269c3f2c5433b8b169c3b2bdc6ed8af89c3706044154e198f6a1ecc41580551059385e3a187451b9d35ae0b585b299cb0a2c67282929bef20a42d888b50b5d37c64b089631be7022c4174e0193ca37644f34dfd940628146fcc597026620aa6fac9f310e627d2701ca111bc2284a709c9d1139e21b44d24d699372032c4dd4e159c2a272c4dc89bb1c1238547068dff139635a44bd898b133a38546ff8e0b139635a44e689b1136626944cc89891c2625e2704c98f10d626426b4c9bb137225c443289729c2b38546b48dff131a38344bf8e0912de38144af8e031bea37e46fe8e011be637c46598cb111dd37c66f888fc9be737cc4854e019c0224526fecdfd124537e66fc89329beb37d44a14e039c0625426b4cdff1c1a382c7028e071342268c4c78991131625ec4be897112e625ac4ac894b1ad237ec6fb892b125a249c48d8d6b123135a649d8935126e033c6b44e159bfe383470589b5136e2694708899d131625f4709c96912c2217c4b14e11934a263c43389909c1f383c48b8dd51231383e6fb891a9ad314f44134dff9302377c4c14e0d9c1638244b64e0b9c1638346ff8dfb1bee24f449f8937125624b4493891b1ad22462706ce071299382e702895a9c1338247038e03129d3826702895c9c0f25146ee89469c0b254c6eb89549c0737d46ff89409beb37e46fa89309bf337f46fc89209bfb38046fe89129c0338047018cb1195e23b2701cdf111f538066f989089bff37d46fd892e9beb37e46fa891e9bf337f46fc89109bfb37f46ff8caf195a23aa6ffcdf111f137f66f989069bf737d46fb891c9beb37e46fa890e9bf337e46fd8cad195623a26fdcdf111ed37e66f989049bef37d44868df71bf232a465388e49bf337c44794df79be624026facdf51bee32ac65488e69bef37c447a4df5920637ce41188fe9be3207c4784def801222cc0054ded801222c40054deb801222bc0054de9801222b40054de78012228c0054de58012222c0054de3800a21340034de1800a212c0034ddf800a21240034ddd800a211c0034ddb800221140014dd98002210c0014dd7800221040014dd5800220fc0014dd3904a208441c4dd19046207c41b4dcf9042209441a4dcd903e208c4194dcb801620740044dc98016206c0044dc7801620640044dc58016205c0044dc3801620540044dc19022002a6dfc80f001536f6405800a9b7720240054db9900a002a6dbc803001536d63e4800a9b671f1c0054db18e46002a6d7c721001536b634380069b571a140034da98d06001a6d3c681000d369633f80069b4719f40034da18cf6001a6cfc679000d367632d80029b3719640014d998cae000a6cbc65500153656329800a9b27168c0034d918b42001a6c7c59f000d36362ce80069b1715dc0014d898aea000a6c3c5730005361628580069b0714240034d818a0e001a6bfc4f5000535f627980029af713bc0034d7989da001a6bbc4eb000d35d627480069ae7139c0034d7189ca001a6b7c4b5000535b625980029ad712c40014d69895e000a6b3c007095a00126b2c007095600126b1c007095200126b0c007094e00126afc007094a00126aec007094600126adc003094200026acc003093e00026abc003093a00026aac003093600026a9c003093200026a8c003092e00026a7c4930011353624780089a9712040044d4988fe00226a3c47d0011351621580089a8709940024d4184c6001269fc261000934f612f80049a7709740024d3984b6001269bc259000934d612b80049a6708cc0004d3184620002697c22f000134b611680009a5708ac0004d29844e0022693c147000934960a280049a47050c0024d218282001268fc13f0009347609e80049a3704ec0024d198272001268bc1370009345609a80049a2704140004d1182060002687c1010001343607f80009a1703f40004d09814e0012683c0a50009341605180049a0702840024d01813e001267fc09d000933f604d800499f702640024cf9812e001267bc095000933d603b800099e701d40004cf180e60002677c071000133b6037800099d701b40024ce980d60012673c06900093396033800499c701940024ce180c6001266fc0610009337602f800499b701740024cd9805e000266bc02d00013356015800099a700a40004cd1804e0002667c025000133360028023000d332e0028021000d3326002801f000d331e002801d000d3316002801b000d330e0028019000d33060008017000532fe0008015000532f60008013000532ee0008011000532e6000800f000532de000800d0005) (ReplayFast.packedGroup 6 0x3f76124882e9fb73cdc26a88269fb31e9c7d24fd7831220aa7eace150c7618f441588270846015470d4fd38fca20bc12483969fa30ccc44b832c9f0720b413483571f053f3e3dd8e0f9eb21e4a722c7bb105935a6124846b072d384612283c7073537fe124845d072d383619d8351066d382e20f814f07ed385670a82250c8a20aa70ac649104d390641585951e75390e08e8f3c9c030bfc4174dfd855620b2701c36907fa0e5a6facdd5096d3f267e48df51c0637f47268a011c02390c7208e151c1638346ff89e1139e278c4c78e111ad226444e8852712c535a64b4897d1ad226444c789d1139e25c44b980c70a66209a6b4c98b12f226244cf89b11ad2271a720ce411332391470989ac9c8739147098e431362272470a89e29beb287c5144fc9947a28ec7e48a2b1bea28b27e4ce4d13fa395472e8e07943e289a726ce4d1c0e38144e48fc91c8626ca703c9df1c0a270c4dc89bb13ba274443789ce9c0b3f244d789ad1c223f3671f89949f9338fc720899a9c7f38fc7e48fcd1c0a381c7e58e0e9f9b37c44b34fc99f6a25da7e5cfcb1f92209c49a84d5126d3f2e4168fcb1f92209c49b84d312693f2e415893700b624d27e4c9351e6e24da7e3cae91bca2baa7e2cb231bc62c927e1cb3104ee2cca7e0cfc1104e2fa41ad8bea9f832fa438d8bea9f7f31242068c4a9c7732546f68c969f7b32746f78c9e9c8739044cf8e431f6a38344bd4e419c823ef46f88e3a9f7b3ed44bc4fbb86c23a827dcc127031e06227dbc82b032601247494fb592e23be44b94fb3939e27442b685671ba53ec65b18b7716f22da45b58b5d113a2d4a68bc82b0302345c0c24faf9ba63eb66ef8dd09f570dac12083a09f5312f42d94fa79bb609bc7d34f9f8d623e7a7d3c23f04693e963cd88d90f293e8e19f882e9f4330b41e78c2e9f3f1ad46e94f9d8f4e1e627cdc50d097612da7cccdf91df2182c0f04f978d1a1a4c1974f95905617346c68d7b1ba53e4e0d7883a9b1b20ac79d8d8d0b993e4616782c91ba13e3e2088ce49f1b04a47a54f8b835a05ba7c4ccf719f6074a7c3c44f10613e1632085489f0720b47348dd100963ab27c0c8310fea1cdc3e84f7f8e5e1cc46e74f7d8b5a20a27bdc05105493de6413854b1e9e3dde2ab8dd29eeb06c40d98dcc9ee70a4c672839f072e35046908dd09ee318b410688289edf34d46e84f6d87f2100441d4f6b907608640f681e69ed319d43704f6790c2075a7b2c829029e3d8e4148115031e05da7b0c1ef022a07627afc46503e607527aec12f03c13d6e0d980789eb31a2c3488dce9e6f3cdc02b882a9eaf0ffc1b583969eab0f1c1e48dd09ea70e041bf8dcc9ea320b415582af10ae1c6c4134f4f904e152c6c085489e9b39a41464dad8dc236b436b4f4b83de07a27a4c1e103ce34647a3c1f11ba13d163d5824905153d0e2b4856b10793d063bf877b0ef21df46e985630aca20f279fcc2d0f0230ba79ec1d310b6075a79dc5cb10553ce61e4811707393cde02c84d710593cd62b7857110793cce2f285e910793cc6415882d1de2107c76b82a5030234d4797cd171ba13abe3678eae9e5b180c30b4f258c563c92768ced1105d3cae31586169e531f6c3708db90dc620f2793c6eb0dce374a792c50f1e47190430c4f2188d60bb278fc877030d3c7675f87d09e371cec39c8dce9e330aa44164f1794b229ba78acaa103ea2a8a789c7f50d8e19cc788c6e1117e1b6a787c0e7104d3ace1b48eb29e1b19d43e087769e170f5441d4f098afe15e2783c5910ed53c1662e8de918bd36b66c18dac9e0730b461787870f12374a770c6750fea3b82780c0e9104d3bfe3868e949dfb209c43180e29df70cc444f832c9df3024c28088269def2e345d04de797ea379c5fb4eef98fe3bba77ac45f08993bce1b4844a9de320b420f82a89bd737ac6444eef9bd6321a776c77b0ef220f2775c7f10fd620f276cc3631db13ba62a688b70a9d3b9e3f886471025364641485ad1b2216aa767c7f51d9d3b96416841905553b8e416841f05553b8675f86d69dbf11840da844e9dbb17cc2bc4edb88c2113a76cc83108ee3aca76bc82b083e3a4a76ac5d70bb620f2769cc2d079630ba768cc7308da31d2767c6750dad37ae6418deb19093b2e41384d11d953b3630286031b9d3afe3648ebe9d97209c320850f0a913b2630085ff1b9d3b1e315850f0a513b1631586410a1e1862761c7370fea1daa760c7371c55361e6c385aa9d7f1b1c6e74ebd831620aa75dc5ab105138962d28e249d731fb43f9883c9d6f0e6c448839c9d6720c40da8eb29d6b1b7c46d86d89b5b36b46e94eb388be1142758c6410c313abe3668dce9d5b20b4755889305513aae156882c9d5317f44184ea786d20dbc71588309d4b11344184ea384da099c6e64ea1872e0e7c69083c71ba13a7e41581310836386a740c2791d01368636b8da10db93a7609281ea9d3720ac2c885ca9d3337642be85789d2f19cc36b4e958dbe235436e4e93830a20aa748cdef0f7a1fc44094e8f8d4e234c3554e8d8fca0bb2745c73f0e82373a744c82d0d261ecc3514e878fea20c2742c7010e1620f2741c2dd05be3732740c2711b9939fe23b8e7d8122078273dc5910e8215e273cc82b0ba2231c2e64e7781d603b46e84e7583d621e40f34e738d5220b2738c23d051539be16a82d11b99)) (q (ReplayFast.packedGroup 6 0x3b763958dd90b22160476e4f099bb21cd43018f08a1f71c7c28250f98f8a199287bc7c509c53b4640086d29c77201c2f64fbf900e1af271fc48d042939367268e3e9f6b39344df8fb51f7e275a72bce4d1cae38ec4e04f059e0a3b4285fd0bf1da1430e78290c2a1eb42fc86150f3985630ea878cc29187543be6158c38a1db30a461c50eb9816306a874cc0b1831439e5ec8dfaa1cb2edc5e550e3976a2f2a870cbb71791437e5da8bc8a1bb2e345d150db96ca2dea86ccb6716f5435e5b38b7ca1ab39245a74e1d958e3872869cac91c39434654f8ab2a19f2a7455950cd953e2ad2865ca7715113f267e48a66a1933f245324e3f937e395a726ce4d1c7e265a726c9931355399e6468e669c97322c7334e55991a324272ecc8b1921431e8638a4e9c0f431c5264fc9a18e3f245284e599cb228d2863d0c71c0e397472a8e4b1c9a27fa863ce591471431672c8a369ccf323c7334deb990237aa768cc711da1430e6378ed0a00331b480050c198d64002782cc471e0942fe6228f049f97310c7e54fc198823f2a71bcc3f1c6d37ee5f38dfa9c732f9471c4de797c6379c7e08bee9bcf379c5fd50bd974e42ee5c990b9970642de5b68feb96ae387e7e18b409c932c4c7244e5196223942729cb0f1ca53f165858e5a9f87397c7e18fc51612387c58c4fc59f8a2c9a7e1cfc31669387656c8e1c9ccb2b5c7324e6395aa398a7e3cad11cc1397e85a8e5f1f8e2b3c7f58ade9f8f3f1c57650b5957242ce55290b1951e42be53d90ad94da42ae52b8e479486393e8548a2e9caf27547da50a99f7e42a472b8e4f13ee274c72350a9943e28827dfc9bd1c77264c4d34e3d924e38f27dec9251c79399e7338fbd1c76326a7decfbd1945399e7338fbf1c7632627dfcfbd19413c167828c5b1f7e3142782cf0518c93f2e7e58c591f7e313a7e5cf0518c538de71b8c571f7e313271bcf0518c137ee6fd8fc117e537ee6f38bfe9c7338e47e08bf09c73379c5fe4df19be23f045f64df19bce2fe2724ce491be2387c5904df19f8a2cba724cfc3167939467288e491c3e2c7a724cfc5165939467e18b3a9ca7394c7288e1f163939467e28b2a9ca73f0c59c4e5b9cb6394c70f8b1a9ca73f145944e5b9f862cda70ece1d1cb63fac5734e5b9f8e2bd2732ce651cb63fac5724e5b9f8e2bca731ce631cb63fac5714e5b9f8e2bc2730ce611cb63fac5704e5b9f8e2bba72cce591cb6392c4fd8e529cb3287c5124fb59f6a39647288e4913f13ed650f8a229c7b38f47da8df11c7237ec71b8fcaa14f1c6c413835f0e2e20b2794cf2910613dbe6ed829319ca3dbc11a50a582b2056c6918f4c9f373d646e784cd1f35428e235882e9eb7375c0488f5aa14337640aa812b020d427e6ed86890ce219727f2c6411fc942763f187e51fba0e7a84dc8290bb23ea284cc8290f4e161c2d84fd38fc63f4a7b3c1ef022a3d9c7b050979baa3e6a7c5c829007e3e2a84acdd91e113d066eb8f5a9e9704947a54f438ef21dec7a18f409bdf37bc4094ea786c23a9a773cdef1dcd424e2458796a12338543264e7b9bb239ea847c41d1bde0d54244849499cf209c6738cdd01d142366f083c9024e063c08b8148a11720a40b9887102e942264188451114211326c3cd8710513bf677e8f0ea10f377c05450858b9a20aa841c451106142062248830a0ff114c418507d8b9e20aa83dc5b3105141e6176882ea0ef376c32e50758d4620b26f6cded09213a463878e909c673be471950739bf220942cc50719bb608d2837cddd09e13a3e747882ca0db1ab4416506b8d5620b2834c6a51059419e353882ca0cb3764083506385d620ba830c2ef105d417e178882ea0bb0bd4417505b85e620ba82ccdd700f1415e6ea8030a0ab061c41550539bc205226f4cde9085941460c1882aa09f05e4414504d82e620a2825c16f105141260ba8828a08f05dc41450459bb215e2821cde504514106153882ca07f16a4414503d8b6220a281dc5ab105140e66f6880ca06f0abc4165035854a20b2819c7d5106140c63ec8830a05f37bc409502d8fa220c2815c7db106140a63eb8830a04f1f4c418502581c2209a811c0df104d40862258830a03f1534413501d9bae13da80dc551104d38262a488269c0b153c4134fcd8a96209a7ffcdef0929392e7258fff13b2384c4e789d113b615744dd89bf13523f344c7851b13213ffe7ff8e05137626e47048e0513723ffc80d8fcd1356264c71e8fb51be238e46fd8fcb1c6e249442889269c1326944d48e091f99406e4c780af132140665dc8f271775405e3158f2ca02b05c4414501384fa0a0c6e65011816e02d46e6500f905605540958e1aa01b20ac092818f1d79402e413821d009e037a804ca530bba2952803c3fd081a1ed43cd500586da3732801c0e5104d39e64158e791b1a17646e94fcb9f9624e2702ce0513853b467688c78a0033b4463b4fff9c0a27126f8cdf112c93ed67da89749ffb1eb43cd4e4584e609dc1348e450f253fee0ea887503b13fe662987b718a93fde08c8d2703ad3fd65b482bb16d53fce550860d154534ee1458d3b05193fc6737834306693fbe2f081ad1ba63fb66f18dd09fd72b7470a8ada9fd32abc5588aa115462a544448a8c9fcf190430a4fe58a4218527f1c4210f8620b27f0c293109e0a3a686cd0d1a16386a7efc24905d9) (ReplayFast.packedGroup 6 0x47746f84e379ff238da6f3d1dd1bcd431683e90c49f8f463c7e34e53a31e394a728d18f1ca143568c790d49c0f41f47035227a0fa3962854d1df20fa42a2863d07d218d3f0e83e918f23be3f0a855d07d23be42aa857d07d23be42ba85bd1df231e41f485b4feba3be41f48c78feb170942e68ef907d217142ce83e91df216542c68ef907d21622aea723d07d23be391a727d07d23be393a72bd07d23be395a726d07d23be3932865d0c9219543d67fc90f49e0b3fe478250c39ff2430a7e5cff91f953f067fc8fc0a1d738f487550e99c7a43a271cd1dd1c7137ee8ee8bdb1bf5489671e8c06a44738f460452218a2614546e7521f88f6105c1ac822109123ffa90ec5130a2a385a90dc12f20c94836314920ca1fb43f43208dcf0a3a185290ccdd11eaa091c1cc5217a02a338c82352159ba23d541228398a42704c40f452119e2a2aba907c7a10f4a20f27bcc8271ac213147bc52059052426c25e85d9240936762fc85fb105618ec2ca8d9d1b9e35bc720520d8c821882905c41b025a386a904c827015a400a903c82920f648164628f7ca407414443e8ebca24320a40208209224148065b48faf16d547fe41684d10f8241d28fec26f04ea37328fdc82f011211ac83151f9906217f43fc902ca3ef27442ae89cea3eb17f431e8614a3e720a425d8631207547c68ef907d1c9e3c5c7239009148147be15a82b7107547b67348251206d47ae044882ea3d3020c0f881d8a33711ac8cd51e78c32187428f8ecca3cb20b47fa8b76a3c7294c8d285e510513f267fa8b72a3b33fe461391af21e6430c7e091db9bd6430477791da9ec73d8c73451e1a14e1c2477d50c9a0fa43248f08a3f1f7a47647e451e19c0e3f227ded1a5145538f6600873d1805477e8ef8e3d097e3ef28efc8291f7a011471e51dd97be46e45ee51db9926399a8ecce59218d475e20c83f6a3ab402451651d3884a106c3cb512f831e44ba6d1cda30ee547461a18338a2f745ec4154e999b9e3c6c2c98e989b3f01448e74da99b52367c37051cf806a415a8e6c8bd0a55472e2ac855b107947264138dd3098e3de28e3c82d10561eec2688f94a38b209c2aa84f9203d470e20d83f6a38319d43bb506b881a1e5a8dec82d237a20ac098906b20da3f6c2128e1aa37f09048dd51bd905a1eec2689074a377094c83851b9869e20ba8dbc03920ad368e6d1876aa36b34946e851b388ee11526f7c7f31bdd360e2ea8dd2a2ff1b5c8bf86e11b06374a8d8c4ff0dad46be61a8c371da6307461051ad859e0a228cdc08923353ed652981a114a9384e8048a41217539367268e131f6946ae5b991a9968e2d728d3ca530bc629528d2ca53032e29528bad1751059468e27e8dcea0fb27d408e89f29b2720ac2c587731b2641f28d0cc111841462e8c5882aa33f3974725519d94f22a028cdc11b03a1466608d839c9bdf1ee46f75197850209ec6e65067905a419c4688e72a32b2e445cc519394a6177c52a5191809241428c7cb0504962c1a8b7c3c522dd46363708d830dad462e2ca87b51c8235d483e518989a2209a8c3d0451b9d46165d88bc4a3070d5c413513180a644c28c0c25520e145fe41686690dc236a4836517d8cd241b28bdc7b51c8145e660a9177984a30d28bac6750f6641b28b9ce011ba145c687a8fc11bd6430472e8eef1c9545be1e1883aa2db0ccc44c832ea2d72a0454a503f8bce40fa8b4c8270aaa13ec80f516788c240828b2c3ff1c15458e3158620a2c302c40598dcca2bf1bf437f8eeca2bb198484f515b880a0104145515983ca21dc0f351579bea373a8aac829080a046c8aa8153202945564148405023608fc8a89014a2a73dc430d515182a237327cad07520ce367c7ca514f86ce0d946e6514d9b9a3dd48a4514b821e04b48325149821e052c83251478f761e4a8a2c28d111e0a428a1c77d0efe374a8a0c14f1e5620a289fc829032600fc8454f1f90563c7c749513d8f4e1e7a89dc2730166445a802c36b200944e610b821f107544de08d840b049235a44528394a26b18e43118618a26708f48385131806a02cc0a69056a25f045c823512d905e118404090789dbf3b7c418512b80724462894c24120e1449e70a8614a24b04ac832512386fa0dec6e651219052102c08d911fa09621ec80a511d831e064c6e8511b811241e288cc24908160a2a824c829007e064c8245117806e055c82b501d8a3a407288ac285050e3732889c7330e6a373a888c7330cde41da887c34f105d36766cc8d9d0ed54436313861ca217303c6115109981e307a6f8cc0517c237c2883cbbd179d44165ca8baea2072e545d4510196de2e12856cb4316b13f165a18b5e9f8f3f1c7e250b5954e2aea72fcaa7158142ae8558a909cb729f45484e6194fa2a5a723ce4714dd42a68548a4a9c3f28c452550b9a152291285dca31148942f685b90bd177d42de85b90bb175542de85b90b9172d42de7f590b7170d3fae7e18feb16e13f0e7e18e1f16b53f0e7e18e611cb6397c5864fc39f862d12730d0b31cc242d456950b3a16242cc55e50b1a15e42c455450afa15642bc54950aba15642b453f50ab9c8e42ac5384f6b910a116c22c8f6a9c8f393c7238a5a9c9f42a47278a46a153395c8548a32a1ff32e465b8dd500a23a8c0184faf859e1acc35c82c91f5d3fbe2ef81a51fdd43f6320851f0c29))) (q (q (ReplayFast.packedGroup 6 0x34841cf536d89fa3822926cecd24994d4e2fe9352a227354c6ab857f0b1e444a771c82d1cd23b8a9b5c1f303da20ea780c08f1e014da60f7812924b94d9e416903710ae37f29b2c82d0846015481a53638b2641129b0d31507ba1e6a9afc8310d9640b29aec46f08ba40c2863cacd26262b2a875d0eb218e4d6c52450c7a18e29829adca5314aa29044408a3ea6b330b49328c2ea62b4c543d9882ca227444c8c3535783620de490d5355811208240e8904f9106073a66dccdb209d3f8e7f184190ee54d4e31d8614a6a3093c838534f9052189c918534d906239ac8b34d9f82a6367a759ceb310614d2e415814f1c354d2628e851f1b9d4d1e416805506ae40d29a2c195032220ea9a1d0a70e120cda67bcdd11e8e021c67fccff1a0a33dc8435341867e0924672533f945a387c4148a5d14be469451f90baa64b09a4992533d8c7a143c310533b8c7a143c31053398d9639b2995c829097a4caa99bc8290baa160c81e53358e1a429c1984f3783ae4a746918e689fb73f6c79b8826a66737cc29853318b2a1ed43b5532f808a37d2996ce191c354cae6ba9206a6533d649455327868a20ea992c33f066d4c8e08c8394a643075c43081d8a0b720bc82d886120b94c7e2348deca63b1ed43cf531b8c7a1852866c7a70f29434686890cd15422a8c54c88891519394e34b87949b0b14ac6c28528a447146c30b51dda3ba488a6fdcdfb244543a66fd90e89cc7398c7294e079c0e2982875d0c714c5488e91190eaa633488c60b4e499bce2ef45e94e519ca2463c7248b50a62f39445a652259ca22d2a6f3cde7244938e65eb8e389ad712fc6b553158f6a10a44155313841a18cc4144f31a4e23cc2988c69725414c3e6ad87431eb2092c83b520d8a1e4832835c3fd20d546fe13d82d1237d446e417846b223545c63209170a25f44bc4144f799abe3de26cfc0ab1b3d482e0aa920aa61b143c31c85591f994576394915ca6170ff42068fa4a2231b1c888514b8296452a88bc279222d4c2623787e6a37709f48dd4e999ab63a62949c37b252537c63598f910d7237c2932c3d924c9480e901882a9bdf1c4c6f753078be615f48224e35849638d28f1d1e314a9387e8628e1ea60b209c0479002a6071a5c34a8dcea6031fd481552ff897a450a97ec7f920514bee1bb83791b994be64188f5320414bde0e7811b10514bd628c92f38c7617f48b151bb86ee46ea978cbd51c714bbe7ac882ca5db134479d52eb8e7a1cdc81052e9881e37b2894d1291b994b9e25f828aa5cb20a425d9230a5c7160482252e18e6e20c296fd1ef052538ae39b87b31c554b76336918b1ba54b6e1b883731b994b6625c8df4a5af0d5c19c4e999aae354c2f88e98a5ab477487452d3967e2d1a963c63b0d2e4b1a723ce4f1c8e3c5c8d28a3ea5774aec4174fdb9fb6134c4154f01904e400c42b8f0099ef33dc67d81d4a5a31c943d9913ca59f2f04966d22517a2379a965cccb1986186430b8e15119e023c7a452c98c564ada963d2bd0c2945666658cc31e8e023c8ac4f3394a63ccc52a52c594a6068c52a52c381e615744134d059a0634240ea4cff99fe34140ea52c18a5a22d42974d838bb2360a95fc62b0c424af62fd85f91b9d4aee5dc830317754ae64e889cf01e647dc41352af99fe4aba7b8cf71256f18644678616a56b2da444e8b6aa20f441c71e52b38c761872958cf3f1842303460852af9a0a074a956c5250a463c6a8bec82d0e1245f2955c8270e223822954c73b0f253a2641686751d114a9e414904f10a6411a952c33f105d4a8e30a88c10c3938a63d98e28a5431ed43c9529f9a7e374294ec1d11a02075a94dca95155545e67e0922322f1479661a8fc09f633ec48f24fb99f7220aa7a3c1ef1e8d4a66169846108a94a5e4188477036a422294ac6bf0d86373a7eac12f1fa94a4e16c823d04ce46ea948c03705154a3e23582471f753ba67748826a51b08f414a528b899e4a2625d8df49e1708449144fa1985a30bc7d08f0aa50f0a3c446828ca50b0ff47a64fdfa21e3f7c4175283834e06ac41d526587ae37443c39264a503488c60a527f911a417a93ec5250a46373a93dc7090dad49e6417905d10ba418293bc5f724cd49d602a8ef0a4e71dd4463876ea4b320ac92c9271905a20ac026841f1e3233ac76b526f80963bf2936c62b021e20a2935c6270c2d49a62fe87f70fb93d361358f4ca4cf042c0f78f3ca4cb37746e9526384923dca930c67320ed497e915861d0bfa49760f4886303c94156415905510aa3f5a92dc10f0412074292cc0551e61495e0898396a4ab0d3491c52538f8238aa7b4c7091ed1494669b8dd0a49f087470d524d8e4e1fd43ee510d8c764432925c11707920e82924c82f20be41740409247847a3732922c08720bd33e67108cf92045490e2458e6ca4832d4c5ba8b3f215948fe3fb902ca47b294c52a81a5035a37427bbc5551eed48ee1248e8ca47309241fe828aa09b405468e904c9a3f074468f81d4a46f090c14952358216048c83252339a863742918c8290b0a1e9c81d4ef3906211747794fdb80b63f6c416522f87fa35a2916c245072946ce22f91b2a457385431d81e8a45314847584df19bc2374a873c5190c2d45c6287861e9cb341f4520882b105228b48d28e59149229727fccff922e142fe7fc90bea3bb47748734e3d9c7a) (ReplayFast.packedGroup 6 0x4b763fe882b25ba4cc2a4bc3470515514e7ac9452a92b20c416993cca05f190c81752b38bfa4acaa49c5f70c2d52460478dd0a91f044c832533d8bfa4cf27cdcdd51f3552362c79044a66f20a43d39336a9170cfc93154898e261c0c76a54878cd61acc83453299aa24ca2a42c7ef1079520e6ef9142a903162c3c493bca8ff1c9489e547d9052176425e8f7ca8f706dc30b5473947e51cc4154d799af214b28d5cb55105a2cfc7fa91aaa8e742e4a395479899e37d2a3bcfcb23b5471e8e3882ca8eb1c743838eeca33f3c14800919ea8e73c5c8ea94109f932d544168b4916ba3f22a38c719205d51be0f681eaa84b0484a12538b8bbe17846e94e09904e20b47048d89271551b60879356a8d7209c32091c8a8d339a48e2d3130c5650d280dcd651ac63ddc80d88b92389504e550941315453de67bb8f79098a22fc80d4f95905620b426886410e2a3cec7ca8d891eb14b6626192d91b9d3826413882d0e2a20ac2688e091afa471e7ac91c6a3b3043c83250bd8ffa38a28b3c83105a6459a83ecddf1ba5477e0949052a38f20b441584d10e2a3d3c8e35443a88614b2a25c0332895463e3c1878510795156a2a8dce9c7b1acc6e953b9939e4ae49dc8dd0a33f37ac777919e9bcf133c9975377983a30849bb50c1a1823bba723cf5922214f4e9898616a82350449e98e46a837506ca0893d31bcd431ea0d93d32822431c71e918f23be41f485e8bcea83b50748ec51f1a8224f4c8f84ff9a83a3fe2880d41b22014376a0d90dc9def506c77b50a9a7a642a2855d3d3282242aa857d3d3282242ba85bd41b28224f4c86390b6a1734f4c85c50b3a7a6504485950b1a7a650448584e4fa7a6393a726d3d31c993c5ea088f16a197504486550c9a822432453b8a8a9bd750746f54eefa83a3bbaa33d41b17115196a088a74a8c750445395461a8362e2aa2fc46f08be409a6a0c29319ca35047a3545da65e4052a2dd3f70b4e4052a2cc6030c0a3d643cf54578236117c1d054559e36164c3b55453905a1c542669074a8a31ff4392944f8cea1dd2a26cdf91c51512e0239056a0ff20c483f8887204151261978869066d511e8329010a5bf162c3bf93bca64f4c9c96f5445811e4092a21d1b9051551063fe9330a1ff00e405b90fea87f00e49c9543d8236117c1cb543b843203bc982543982424192a1bc5190c414726413850f0e2a45a48e44feb868e456a7e1d41128364f4c7e19101283e3faa8edd41d2186476aa1ac829022a4a9c69181d6a8671e9c3ca5431811220ba72fce5f1cc550be301874526bd50b644a8288a857044c9c45429a05223849af4d279a86349c6e854279a0e33a494f542582124192a11c40b0511508608d9388a83f2d4c95a8b54a83b31ec3ff8c7ca8372dfc41782d7170149d693a882ca833385430d541790621cdc81854158a36143c8c18efaa82708141008dd0a24b0444892541194d206dc5355211951a2a64908540f9062117416990209de720c424582d31de5503601f828ca103354c41684cf25dd4f2641893c92101502e1cf8875073550267a38ffaa80f0d1c9ee4eb19d62209aa02c03f05724a1aa01c03f1e99500612492db19a20a2a8bccbc522f14ffe9408c24a7fb1a243478dcea5230d3494853fb8492380a8a8c15322a14fbe7b393eea7f342d47e352859ba200f494253f584924fd29fbc4bf008a20a29fac45d073d4fce13591ef1076104c81b53f184920a4a945c5170d1e4a2a9f7cf471ba2021c0ec53ed824237429f5c24907294fa653c8f1515024a6a9f3c45f03ad4f9608d93e3841247a29f0c33511360cca9efc357015a0cc29eec357015a0cd29e0c519278141de6e7929520ed4bbe9779066a7b74f4c06880c71376273c72752a58d961b049528334a143044c85053d9905a107c13f9034a7af4f4c41389b923ee393a9eacf4703d5395e72b93d3931e146c4c853d189a21c5435753cfa44a2d829e6c45d06d23bcc443907ea2f34bc48bc519987fe46629e5c6430f7e40ba9e4c8a71f0d4f1e2f985f51b9d4f1673481fd23dd4f0e08c81d29caf395c72691f713754f063158618a77f1ed43928798a77b1dc446a8772a777054c0a88e82a7733384674828e9c2309147088875073d4ede297852d258201149899014a64f0cf499353b58c52185a9d9c5f70c2d4ec65b48f9116d54ebe7318aab157d4eb65b48df116d54e8e9d1902ca7570d8c6ff53a98b2a1dda9d3c111072d340e83c8d0320b9379e8638de720fa463c8ef90bd17a5398e8638e629f8f431c7e34e65a18e3992869d0c721a538768638e1c9f87431c7e14feba18e3faa9d2c46b02360e544528396a747233481553a18fbe472a9cfc2bb05254e76237902aa10b1904842539b8f761e7a9ccc7b30f394e5e80283fd07ed4e56169833f1f2d4e4e05b804f20ad4e4623c8e28a71f33c467981e09f632d8c7d8538d90621b04816538b9056134479d519d82320f241ce4fe9955e3fa47f9919ca71311ac0e85387881a1d1c39e8396a70b294c2f38a549b1b20ac26886411b194e0e5b486b916d54e0678a8aaaa6ff116c6f6537d8d1e133c83a537b8ed623743b6510d8bde44329bcc4c90d7241a29bbcc3118663cfc6069108a6b330b4617878926b1390e9b58e42a6eb378c6e953739c060ff4690537183de075a9b7c1d703a64c4c6f985289a43)) (q (ReplayFast.packedGroup 6 0x35866af8d60ab432f0471c559f815a4b5aaced31716c1566e5e18e389c8320ac31d84cb1c8156663fa84791db5392e80892d69e6b274479a89cea8db0544a365067905a132435c90669fd709cc7f5544f8fea513a72ece5d1c95565e2fb862921cd56562c5876cab2700e47a9550f967e5394a338b6916d6543c8565591a2ce22a476d558f84d24b5aac6ce4d2175562e5bb9464ab132e94881558785a6561619f94489db70b4c76d558388c202240ea5581a7f23f12abfcc13184230dc7e08f051bd6399ca648e371da630c2abecbb3178955ee52981a914a94a5e1b1845f252d55e62fb921d276955de53c90af1e2a4fe273fd43f1b9a06fc73f5575904e146c9b654e3a6d60b2ca715573a02204bc92e53c5a78a07ec8f74f49811e3d2273fc21d1cfd3b2e92e81e51df23b2aab8c26905360c14a5450dd9cd23ab27f7cfef14a54e2e529938b14a939467418fd0a5b314546a892d8a037406c413533d8c564cf2a4fc73b0be6527a889cd5b0bfe444a869d0d31ca1387670e8e50a1ab434c86a4e559c3a43526f5cdeb1ca939766f58e5ca8c3518486e556fa8c22e7aa32d4611739381e7039464a1d743aca324e65958a3992a31ca5f28c54fce9f9882ca49b1b049265511aa2220c2aa2d545106155b60db8616a653354c99454158a325052a17d42f1061516e208945aa85350a441850819aa242029e6d3cd10614de69bc882ca72311dc9c85085a10a20aa9bed37d10594b1e34a92c6a61f3564987528f9996331c9475277836e49daab5c361029e0ffc8e15569a626084a892c37322494b8e39592e2a6ff103c9bf54198a3650629b0c40d26c135ae08e8d6aa37f0d948df520ba41620aa986d30d104d3f1e2fc872b0b264252717cfdb1c5d38b67ed8e2c9a4f342469350aba1563f1a8bccbb122f145ee41584cf0c7645eaab3d2db2a8949be41380ed24dd4b763fe92dca31f463c6175557906206d4aab9540aacb093483855638122408aa1fc275287d3d6e0408f5aaac3164c85e555f837a06fc8fe51ad807e46b2a5ac08d29695536aa692ccaabb05340a58dcca16342c47e353df83ce07ac6fc9390a80f09a41a3940711424f7aa1fc14d287d556e1e983d11ba1511631786251dd9536ea6d8c2ca587209c9619444aab31a343c95331a6624882aabc2df2aad33ee0f08cfb03d140be3fd902eaaaf3a0c96d9124aaab181498155539556397aa1dd43b104d55461699528a9c7538c7a3554f9e8e535aaa6cbc12a972e945d64f799056209c32091c69ac3209c6b08f78aa930b4c713554799f239a2aa2c45d1cd641faaa1d1430ee9550622f953fa5b6408287bd0f70c9d514e416867528a552ae19494aaaa7b3d9c2308cf6aa7720b47348dd1049a3aaa96ecd9325b954e622e8e6b25d545de8769176aa6f192ca3850b5a5b641faa1ed2db28793c5e78b8e60a15742ac78a90b4a9cf4b6ca73553585a64c928cfcfc11c6e467a800cfc120014cc63fe86730e724cc272cce5928c54cfe99f9462aa6718744618616a8cf2dd4a3355318a1e4db2a97c6910d164f1aa96c63b254554ae4158a41234a3f0aa94c33f0669549e8fe91b6aa4b39a4a544eef93a203d44e750019e0a38dc6f590011caa3bbc733531b8c52488430b5349a6924c6aa91c9cf295b03dca56550daa1a3f1a7d6cc2d185e3c0c1ec83d71f59548601f9422aa3f1df43358774aa3b0a5ca54512582964492a8dc21d2045546601c828ea3b74b3498c90f3984a50748798c11181a3cfc8ed55178d1a53aaa8ad3191849544e9fb85289c633f6c7185511a5b6503aa87c6b305923f1ca5f950da9a242d2971c5f125c5542e1cd88a707293e9e96d8fa6aa132cfc4168b551fea440271ed19324014e0e5b48b6b270638f26bccd790a51541e3c49264a48328b4414882b14824694a7052b5a8ce4ad4920550596ba5392a81c51b0c2954066f08dd0a9ff2b0c73254fd8bde18a430d537f89060d149bf54fba57a18f495154f9a2464a5aa7bc3631eaa515a9f3c11b27cd53d631d92bd254553ce6eb8f58a9e33dfc3cd54ef99d64a7aa76ca5d28c553ae3cb88df0f2553a615992369fdf3fbc52a54e78816515aa72cb7328cd388e7119142a9c70b149b554e1a1763c5aa6fc1b903763732a6ec88303c5536ea518c2ea9b317f495154d783a621c40ea54d59e2e2a0aa69d11d21154e1e9c38796a5db190497654d19e2e396aa67cd1b03c9533631d92a30bf217ec78d8fcea03713e480d54cb9c6e53268008eeea98f2d245ae54c59cb64fe2a61cb7328ce2e627e4cfc928cd530601c908aa97f294c52a923d1bbe4e2aa5ec63b254552ee6f18fb2a9634a0463494b0a9732eb49674e63957e398aa5bcf1715062a52a5ac07b20b152ce01f82b9051d52c661291db986a3f048ed54af881a1e6aa56c0f910753bd639e87371de94c9e1349326a6ff082c9bf54ab861a0a2a8d5d1ab28cd52a614988530521529e22f811b08164b6c1cb50b3a1663f1aa52c73d0e4a102ca1e4ff9a1da4a048bbd1771ff1528e1eb83d91ba145f68be882ca27b1cb489e517d8d6645f2971c59325c5445e02780ab222d52869a48dcf099a37d2a4fc57b0b124112892c1bd224952768809102a9371644983525788be495a9b6c6411fce232c30c51c7904e20ac41691c709a21c549b65499869237b2880d0ad2201) (ReplayFast.packedGroup 6 0x5ab641e870320e93b2619f8c3d04fe3b2436596ad289253ec41356ad823a30f424583f107c2505c3a98d68ad5720bc23082d320f152d680894b4ad53086c0779042a6d706d49b581d6ad4f18a49e395baaad30d5cab456119e3e3f5c02696109a5b09046968f6ead271cdcb494cdd9fae337470d56a58c32232c30a5663acc61e5a687c87b20a1341628d8519066934ae0438d0320be34ac6848d052022343c0e753dd86864f727b0c1b70bee3d82b51c7a7008220a2b50c72d2865576eaed933ea9df340ca77905ca40b20a43159204a5fb20c436092fd11c247e2819c5f70fc640cab4fc7090fea19d4360918cad3b19dc34f9034a7e30ff49f8569b9cd2577cb4cc08729ad5a5e5d990e525aa43b487a8deb21823f0461a8c2525024bc4b4ad54b178d5a4e3d9868d0f25346623784612061348e298852b1be646e483c54e1947e20ac4148a2b20125382b3dd67b039e348c68c92029e0f1cec3da8f069ea31b747a886daad231b94374883cacc31c94b30552185725482b47c7c127a15a36416841904a640d2863cb91218d5a2e3e0937a9cf7180c73d4e37846e4d42af6cdd1048a3a82a64d4c926ee442caf68e369d9f1c24767568997864b32b43c82d206a0144b42d1331b995a0e1218294ad034d9c78c804b00a237441268dccacff19cc7668dd51b9a08f48c0567d8cea20b29b9c24926e559ee68a8d1d24053a5e3868e96acf309041cb5677a62618ac0409151242d3cbe6758f2ea9c707bc0f894e3058e0b346e8527f810e49fca6b5403880a330c6629402aceb0af49b5567387824972b38c82b223a37440939054a13f3a2c6e78eaf213d59be89f8dd0acdb0494b06566b831e04947eb566987fe4e9aa89d079051637cca8956679a063dca748c63f1d215906415814f083e5902800c20703ad461e2c891869eaf046c7ab5377983a304c6109377186e4002b1ad6351061403e415841f00aa403ab32c82d262a386481a88952081598e4718794acc31ed43cd51dba8ca2ec45e290df25e237ec5cc8bad1782476a680c73d0f6a1e4a93fc82f1a1249fc68055dba18a20ac5208a492bb53fa6540921115363fa2b2fc82d0e121a3433a90749a0334246809060acbb17740cd882aacb74c4c0db8616acb3092417b5657904e3734808805119f159567aa91df9ba23d1c8ef54a19eb25282afbceef1ba1567e1a1959ea1632a34858518fa31e30b2a8dc8270122546a9c9cdcd222a4e4a8ccc3611eaa4662affd0052bfd3ed665b8e6b0102416291eca5314aa48f4414900910563ed4afb56539df2150481156518c5211ac04392f7a62618ac97b523f906217f491f564f9a2a347482a501590524c4c08d9014ac9b0cfc91c564b8bfa40b2b24c1b70bee535ab23c8310d823e02b22c82700aa3bf2b21c8310fea4e32b20c193009a3c7ab1fc2d326bd58f613f9414ac7729e45468f15298958e66618cc5198e3e0ab1bd0a706ae45a2b1ac4771d4958ce08c83c9073158c6adf8cfea2c719048b1549987f612141079498ac5f0464b148394ac5b044c79e562b9a363454a854d219a420e5ab14cd251a360632b13ce8b26c5589678c8d35206956de31595b6ac4714648a055e39c2a578aaecc1252bb1588641887f52055587e0db8f2aac3b3bdc86f561b904e08740da9159011e11c481280ef107558661df8c1cac2f06dc30b5615856e3f82aefc2b30572577ab09c25105660ac2b08c1251ba1583e7a382c126d558360a7911d03194f1631385852079577eaef93c49ea319dc7a8500f843a403ab05c5910ba5581691394ed2c0a2922b04cf251481581e33b8675268d3e8e7d190a7066d48d691a82511ba158167928a40a8ff4c0ca3f56039eb251fa711cfcd1e9e388a67fcf4719fe3742a2cc7b328b158060ee81df03ad42860d890a0abff37347ba90a0abfb18acafc52fd906217f497e55fbab8237340298e9eabf3488430b55f78336374273ec21d1cf957d670a95f0a50b07bc94255f3809a3c62942c1f1250951be10b946eaad3404419a508f88f6087c8474e3f9c7e55a2af8c62b0a1e1862af7c7a30f3d57b67698c30abd707dc8f755e9843a3a7aaf3c5dd031957060ab95c0abcb346c6929054abc737e42e08e1aabc3164c82255df840607fc6e84d4b9a8e352c82955dd843a57328a5c1b92295576e7098fbd29d957660cd92029b5336a46e955d7a6061beaaeac355066133fe0418cfeaba7066482955d18d1a4b42ae7cd3d1e8d388e3bc877b1c45573623b813103c1484e23b9212ab97189cae4d3c70c2d4a6e540929b1cc5571e2028e0a9c27387ca768e1328c557167459260ab8719dc36b4f01904e03ac78055bf83de56faab1c82702ae05546e690112ac557060aa8dccab7f046479e513b80a644eaadec5f70c4e56ea982c82701d64c12addc61711861872adcc6292b6f146430b55b595563992ad9c59326c61d343bb555b93a2273c07a955aab631cf43c9555ba572556ca9155af8eea23243b855ada892209aa7ec50f29f94aae72b92aaab5720c42fe87f7282d56a65bb94609fe74fe47f99576ab4f063c95352ab9c3e53b29c3d3870f2554661369518aa0b20b45aa8ff52a0956167379584a31346249554e6787fe046c23583a0a933119ca4c4deb9bd6399aad2c6dd11a21b6a94cc1b52531548ea9189d0ab4720b433a871523fd)))) (q (q (q (ReplayFast.packedGroup 6 0xcfc23586cb0492340c83c905b0e5a1b1c61e827328920fd41f583e107e2122c46d945b036e070c9519031074238543ae87651a865a047499217254618acafe8f0925ce419290bd217254d4a362fb87e3206146d6417824908d6340c9315217a42e46d2832c5b70b695a06414862b25ce40ea749c82f067e20ac7db943f2cd63dd411e913320b6340c928545b8e5a1b2436386c1187a09cc365882f067e51241fa83eb07c20fc424284891d92236ca2d8c3d07ea0fac1f083f1090a1224139882f067e0c5c28d8e9303e207bca71968120ca376480b9011105208f4899928d007e416c69b8f46ad0320b478c804b246e3d1a749c3170e5a30f41fa83eb07c20fc4242848904e63a4c28d8317187a0fd41f583e107e212142448273067e021c43081d7023a5a04a1a81d70e5a30f4139833f1bf2342c68a8e2920225ab411e8ce519ed50d6a1a8e15043a034ca81882b0c063b0c7ea5435810e21840eb9681023a146c61e8273067e07ac0678e1b1d863f546ec9017202250d4a344e939ebe07540ec8d19023a180c7668e930e5a30f41398f59246a3d6428d833f1c2a087430c882b24da133c8ab901127ee39c291ad2351eb2146c19f9329099e455c41493f7021e5a341455235a89a38a49688df9105207ac067934a9d2720b47499235105a02d461e82731bf2342c8089687269219dc3da937aa46b48d410c80d32cfd48d641681eb018e033c0478f1923de48d47344e93905a30f4139882b289a087493a96b100aa47bc33b8e1b1d2637e4695878d26f5516e95290a706ae20b47ad945b187a09cc417833f03e207bca719247187a09cc417833f1bb2426431587a70afe5a149fb8f2f20755a1661e8273250d426641788291e5e4a1a923d22120c9516ea2e87bb2416516c3968dd90c06491c9518d1903ae33dc08e8115238a41142db9098a8b7373c9108f591baa133c994939b1bea41d4414945b0cee043cb424f2f905e00e401f8dcd1e8e08f48998d3720b541966e78f5920ca3f6c9f68df4a0cb482c1468dd127ee338c6fa84cf1e3d4fb69fb828cacff47bc78c52359a3a410ab46c23d202151a611e8f6e9fab1eec6e79329099e4204a1a8f911fa93b0e28d8c3d04e60cfc73d8dcf2652133c41494352d363f52b40c0b5187a09cc41696811d8620b428d8e1501a61864a348f189d8707ac76180cf2d1a58e481a923520213b0e416851b03d6033c70d8f19206a1ed473486771d8604548e290990b6e1862b40c82d1a1634547349680a89b20ac10e95e9019e39d2b59c21d1bf2578c06781eaa8bb20ac10e8c3d06ae5174b59882d289a386a783d3130e5a1b2436386c1187a09cc365882f067e51241fa83e107e212142448ec911b63c1c365882f067e236ca2e92a52446033c0698e7503d637e490587b51c521dac416967f00964fb2783cf07262630f41fa83eb07c20fc4242848904e620bc19f9223062e146c3018ecd20ca4ca47ac84cf24163f544148de70516422c11e8f2f288d419661e8273105a40d478c86771cd24194b46935720214196989872d105e0cfc93987b50f024dec6fc925f20ca414c8088d29047a47bc6a4905a9e0f4a94853835306ae20b43dd920b1e0e30f41fa83f126ae51348324f07a48e37446f08f070d8e375482b91b71d7e3b349fb88292546185c78486110b6e481a783cdcd047a44cc82d828b052619dc9fb93791e4e1b6477c8f071ba24da473a8473074e086441d8d4523bd3c1e7838dcf24423d64a3c524799ca512c923545d86ae036c06b882d1cea51340f54fd5851a3c649fb8f5922ad482e4178243246e5ad669f905aad6720ac10e95e901ae39d29d2c82f0492446a7dcc0cd01893b26764882b0bfa52f2764cc3d1d9219dc33a96b1104e18f4a6c4db3847a41e2b58c82d04fe107c9a34ec98bfa3b244148f2b243a146cb5886c1105e236c3658c3d067e490c818846f049241e2764cec91b663ee49d25671904e0d5c02a8cf8a74b20bc12493a49f731cb461e85fd254618f441396b10d8220bc46d86cb067e09cca24848b206211bc12490789b670ffc61e56b18d921b1c61e8ec92d621b0441786cb1b663ee41ff96709b6717f4951863d104e30f44148f2b2bfa146c6ec88610102021c88a8db32d660fd47364fb9810e20bab38c081187a20ac20d814f0bfa4a8c70a863d104e3edcb388fb92d6a37649058fd5021e373cafe92211fb620b43488f7128b95ad661e9115067e50fcac282431b9a0fc47b74db38a3630f41f08e6cad6720a43158c3d1056106cb5987a70afe3c246fb903b1bf212fc82a833f2cba34ec6d956b3987a4a3c1b0919d2682374275bc36122de3ada6f6c4851bd95ac62fe952cacf311acb3c56af810e074aa7dc087039d5ab611c93509e633c9c75a4cdba23a374466d8e929a5706440cf8df69b67374488e81a11bed49164178465060249129a4c23d2375514e41687b328a556b620292869d931b0461e8273105e0cfc36586c70bfa3b246a995ad0d8e17f46a99349104e236c61e848b282e11bc1fa83eb0e6e510441592a30a2a087431a863f0c2e4c4c314862f1b6630f4139882f067e20ac39b86cb06ae015495295e3217a4d1c6958f309b6720b434887b31c521dd43cf95e31b6e36cc7ed96acab5b4d24ad64ec98bfa1b1c39b882f11b61b0475f95610b264d8c4168ec90edd) (ReplayFast.packedGroup 6 0xd841fa92031c225aec8fc4e119c220ea4a6e4e11904e502c708823f2022339c9f556bd8d821ecc39b86750e121fd4760944f1b1e36b2b5dce8323655376a6e81e09f7f3efc35d53eda0ea1abc6fa82bb27d95ae639b87b30f2543e60db90f8ad6f20ac20d91c328f30eec70d4d458fea4c04466902ca88f4b34ac4d589178543e6223902ca61306dc2fb919a9c6b38d498490f90fd13cbe3d9882c9d671ffc75956a983fa5aa274dc82b09a21f0474d4d3d9a7a350c1ca5685a6261862773c7bd1dcd426610e80550319491e13993409dcf1c74773564d84e65932695d3f70a6159fe13c912a999f422c6678f1ea33708248cd563390623afc7c05411829e470aa39ce5728e55abe23596aea3e347c4a088828a33b467444796329d9f3be476755e5abca593c1ca4e079c0e294c8759227145a28ac43f8a54a69320c441782d30da134b628d80b8a38b18a48e24cdb99b620a2a8ec2672a3934c66988d2cab671cacad95611ac2220aa8c3cd53230d57eeafd882aa7bf39d49ef533b8bfa4cea8d9c1b52365595eb2b88269d930dd476454b5997e52d2b13cd532c4d4e4eae09392a8b31cdca2c5541aa8220c2ae2cd592b894b666aa92d8a8a73544a2955e9abd220aa7dac1bb1f6959aeb35882aa5ef18a497b50158c564052b32c7b32cc95766aec882aa2c7143c8b155c784d6571a76dcedb10615646ac88830a90f521c416502f8f7e40baabfd57f26ed409e418903111b6409ab43c7db10615a7613b969caca73854b2950a186da4282898c2812261367e1418d9ea52f4a5c4185173a2e62ee2709ce13267d39c619f912aa6034c04418526d891609ccac34f1d9aaa356c41887f51e394f666638cc3247950d66668cc92479540e2fb86292b754fae7ba93d49fa711bc7e9882f114a4faab3bc40d2cc5496e23787e32862496aa10d4212cee33da679ccef19e6535a848d1431ba643ee33692729b03046c6c04e338d2a1a5c71988311d9a1bdc7c04e33905e0cac34b86951c6606dc76691669c671a34417923510520cac18682770a3656e494c937f08ea11840da882d27a63d9cb4d94a9048654f42059404aa3b08f4a8e91329e934da4b1c8f491f0536062058d68a23f447c4144d9787fa3392960ce3917862e448814db39b6620baa34c7272601592eb258830a46b48d4191832b28d220c422f907ea8d31a5c34a851b202e3b34afe51b18ffa46c268acda11eed48d634a8697246a3b34adb54e1871a4b9a953cde120314e863f093a0a46b146c91a88310a364a9ca708d150de20c3413b946910620dcc1b891612022209c76384bf1e8a20baa34d469258202cc05892daa5831cf428d92c12b6e365c6c085351afa209c71980b5016e43ec7a9865121221e6aa34c831036a0c8c195946906560c8c41881b50de61bdca8188312b6e36240da873d0d1a20b4191832b063609dc1b1836927921e6c23c93150ede5a7466a92db19de50d2a34d3031bae51a423c93c8a8d30c6c346873d29c220ac41886f30dee1b5c33b946910621a34416827706361bdc37986d7262a5a7466a92daa8d31e6ca3493d8a46b18ac30c50918f624242a34ccd51ea53f566f08e049d874c543cd550390621cf41b493c90f3611e4b56c7690dad5aceb59882ea9c356dc0db94e1104e18ac91454e190620c8c19580b5016e5502a39d47329c134566f994349a1739a4832543586460c3474952a78c564ada832c82d1d56216481b52178fea1b82749c82f04923c82b59c461036a20bc044907920be347c69e8cfea4e3190476692a2a76b17dc9da4f5788d609047ab544da94649cab2bc3572cad51de6188c6728ed37be3218deea8bb09fc9ee516589160da48b2566f810206cc0e8534b9bf24d2a716cf771a4543de84890f71c593cc66b28e04a25f179c7be51e79c2a08748f38826a4a307bc0c79052a11b07bc846504f823611ac8279420a9f707c4a7d4ec9891611dc94c517397764aec8b94f0789120d5419b51b5905a19a483486b3052538164138f771ba613ec7024f85904e132c28f8f84a8b7516c4138c3d04e620bc19f86cb07fa09248da882b1e4a143c32088292a623f9c30c81b70c064c4c2358f791ece340ca90920b1ba146d636386cb11b6516c41391b51e0e1cb476492510a1a37544178249187a0ff4139833f225e06dc2fb846b20b641e46818df301024014aff91331a6e3cc4315966f23893cc661e8273226634dc33b850d07fa0cfc8f38e15268248e46968f4727ee378474e85311df214e42ab8f30a25f20bc12483fd22824d7479595bb20f241746818829202a4c4c01f912f1ba2046c0408d431f5657fa928d1b528b6236c36586c71d7e30f4396882704e620bc19f882f049230f41fe8ecd0a1e4d7480b95bb228241e482e8d03105240549898081007e00e4aff8f65200a4944899566f829e20a28e2c62b238a59ba783c82f04920cfc88d51b58d8e20bc1248c3d07fa516c41386c104e60cfc365850f236a11ac1f883f320f239b404090051baa334475f8ecd202e405430b545b8d8230f413986cb105e0cfca2483e107e2122c46d91b50e5a4a343608c3d04e61b2c417833f28920fd41f583e107e23b2446d872d049211ac82d90791a060204a2d9313038a072c0e08f07074220aca2e95e51a8608749528d051ba2513430c92712d6638a2a2dc6c1105e)) (q (ReplayFast.packedGroup 6 0x9a47a3803f20964a0c19e8295049220ba7a0c1c91e813dae23b882d036a0adc15a82b31ed608847a451d9905e20b41348357106206d4169833f067202dc05a9510a2eb2d544168ff521b54eee9dd882ea1bb20b406c808f21b94eee9dd862910622f341858327262645d29ddc831036a2f348b3873d277620c40da8ef2a7774eec41881b505a6459c5e691d906520a047ad9540a3b30b4c1b88373067e392a9ddd6e9105934d698a87b50f66386478f903510563c6469a911ca2eb45d40da8f6708c25bc49dd51758e1a06d42308f6719ee20b434691751f224eee2059236a7331a349cc4f5d88ee3d72bb5c831015a18a4989976aa14b429482550839062122c0da902121064eec8ec8e82aed720bc1a182d32ed55c2e1a6970a9c27384c3158a2caedf0afcb3a576d8e7a36027cdc7431f355dae41796b32ed30224076803b01893e6e70b87451f35384e709862b1052395c4d28629262620bc044904eae971344ba553e5a68e34d478c51219c26395c4d288290082489c89093e5228a28fc1598a49247a53b2bb3c72d1f495c8641683572e414076302901cad6320b4b58827f06ae015469a8ef0aecb0104202834704e634eabb1c82b147e4024ba457619fd253fa976d2ed10555d7e7c388ab1d495d7623784612b5533de6618ccb19ed51cea398e5aad8b5b14415575bad9e52bcb949404aeb31894317883caeaf1ed43cf57558ce641da953d2a722e55d4e41484bb240d4df641686750f824df2b79d6f3177149ee33a927aaea320bc16d912ca2970df48a5574f9062408439e83691b61436622f83632105435e86b90d9283e2d82b47c6752d1d42ee72b90baae9b13fcba5c7150aa53946a1f8e50a49f20ac098924ea95f1ed4a575381a702398aa80d2b91dde54047d95749949253b26d7c387185936ee6dd8daf1b7220f2ba3c697212d5d169818f1b2dc941c61389070a73b1cf41ba9272ab0702240ea958327395d0e3939642ae8311acadf573f84f24a42a14c7ff0d9610e4a145237a50e48dc01f953cae7b190430f573b8ede238c3b657398c7a186ab9bc7bb0d1a1e5ab70c26b2dc15cd6333865f20ed5cce54c8aaeae6303c417d9086a98b51cca62507da70a41f2b69ca791e2a42ca74fc11f1d79335697d8cd51d3d51e61d894789dd73bac41e87df0fb94c7e1a5931ea7531ed49d4520dadca483476e96d2ae5f1e9c3cd4e239c46209ab96c7a70f355cae1ef840d2d7d5ca613b826b29d556ce3fb95b2ae4f4c5420f879aad8b04940c796c4ae4b40244144d459a8a20c2b91d3611e3158067b38405280653a46e851d9a3b2043cb005721905a094c9b254378c5650da6bbcd7720d9547e393951eae3f1ed4a3f571d8b1a1dfc392876eae2f39bc6d952e988d24ba299bc829266e1e9c41596c52e2e40f2b8dc12b22915c6696f882aae2f065c2f18828ae2b20b473484232be647b2b89ce6904a237f27ffc4271ffd549608a9524ae2310343d3913ead970accb65570fa41e3ff2b86c40d2d460a2ab85c82f011211846d950398f4a18bc37f87e120715c263469146ae0f20c43019642ae0b20c43029646ae07209c2ad8705203d5c067ed93150b92386ab7fc6411ac15bf673496f8adf74fdc69156f9848652a2a38c7fb0c8e1ec4a3856bdad7a20c2996d31526595bde0f78e9c99eb20bc12488a7280233d4b7accef20f15bceb488bbaade30acc15c8cf6addf59bc96d56ed8f6a4b7ab75cf592bd14dc608c9370add31eccaac4d0b905a09a468556e78d1a57a2699cd3319b23732acad5950b165a2c1cf56e58f6a1e4ab71c11d1bed5b861fe91d6a9774ae48d394bb2479470e1fe91c2acef092414993f12ced5b7e20683fd0f35338e6718290adbb11bc22e9026adb70d340209118adb30ff420f83f6a88720bc231830120c55b5e14991b92dad34ae69594429a37349468d96c4adaf0a3c9fb8fe10a55559611d9564adab20c439b9300ada717d49815439821a50e2b68c45d1bfe09243c083a09beb1a5c6fa521b8226486a8c4c8270c8214848c456cf880a09aca0256cd8e6e06d40db9642a11720a4202818f21155b2e1218290ad9318a49e38616ad8f332c666882d04d639a4128841926cd46de0a98279236d3aee08e811b1d754f263ff87f5279156563c49594a4b3496441656c590563f5c42c8ebcad87598c29086950d2e572a74bc4ff0ffa3a5ab60d6c10d2e598ab60cf1b0f3541f68d3907d24795afe39b87b50f35339e3d98f590f315aee6e7866f20ed5af639696bc9c231ecca8f5203a03237748b9544b850e512ab5ec7e3204d416603e808d20b13efe38a86d6a7c30d4c19d93e09b5711bc2189030a0e7091c70090629b6f20c422e83632c695ade169882ea4d33be427f81e4a3db47b46e84e91881a0ff4b31500d8f66513a6dac7f50dad4b4636087090d1e149496886faa69750d490055e98e6e36c63d987929b7b09a474452d18a4a1a3cb5c82731aa6443c33a87090e6e1ecc3cf840d27da3f6c26784c3099a209c41592d10f661cdc3cf8dbd081a09cc384814f1b62107c0a795e9043a4d2c7604db1a2ea36c46da900d0d8247e42fe8e9124d2122c30a8e150c6a5adc41e8db7289d4036af4821d1d82513c8068d8f20e636ac7d78fbf0b354b46414868f25a220ac413821d0e6e5ae43608dd51d9e4284b5e95e90262) (ReplayFast.packedGroup 6 0x2a12730d0eb150d432687590c8a3e347c47304e5ba3e2396a70fd1f11505395e72b8e1ea18b395c8624e4d9c9a387a906c7252419336e66d882aae6b5cd46e751eda3da20b2697cd2f1a6156ce39e95b2adb309acb6c51c386c2470a839d073105d5aee9fe96ba9ea356947a851879ab6461a73dc7411cf5498639c9260a65b1ed49964ed79dae20aaa34d469106133de6648cf6ae875d0c418528da51a20c290dc1b12435576e396972ca3670d8c8d956278bfe589a96ccd5325b13d067a08830a6f702d49bd55c59aaa57129d1d3a310615d7ebaf8830a3ff32ec8ff571b83625c6aa25c0b7289543e639e90f8ad0b146cb4254539aa6514a935c51524d5443685091daaec34344bb054fda9fe3872bb0d7611c39433e5468f15219d425e3489096a67f393486251db905e39bc9d254b58e5a3f6284bc4cd212d3a0e55b8e551d064324a5a91db21a22a1453c933f0c7a53f299fc9bb1c9a4cfc88695da9d0743ac7039227218a29045168e4d13761904287862b0c315cce5468f152e653f861228fe0a3b72a348648f15219d52d68648a8721a13d0639b923eae8b17e42fd97449c6f18f4a7e5401905e0b4c9d253b7905a514c7ac87b31e361e4a90bc675242d44b6237845f2d0d45de39b931099f74c0c3cf4f6f99be374275ec14b02563af274dc82b0c823a6a7f9c51b1e5542be8578ff2ab9b189ca49537b85aa3d6a753c82706ae4fa2ad9c3612b663a9a7daccbd1f6956ce6c7944e9cf71644929563bac7620ba930c68b24c158ee28d87f50a32143c2898515118258ec4168e7b0f663a2c169939524861e4a73dc7b30cea3a2c413848b0886110421f8435086257a47d296eb04ee10346ec86030c3a38544179551067e42c4b978e7b2b6620a4415943f26f620ac19f95cd0262035c0478e7f226608f47b783bd031e41429bdd37b1bf2078467d80911b9a08f47a58f6e9f633d54a51900cac77143c41385190a360d5c1349551105d4f96417911d048e4f94b77830720b94cb670c93151056414443d932ca72318eca6c4edfa24a465a7b5c2692aa1553e6f9954ea777091c69e9060a1b34564b8a4e5f87fe45441fb52418b223c228bfcd7722fd39ee2c88e7b1ccb1d348e050b1905e092416996669fbb1b2c7ee96669fff088c1ae8ffea4af0dcc92b4ff39fe642c29f4c82700aa546a7fec7a31ff93fb695c8eef1fda3ecaa64cc0d182246bc7e08f05299237aa687d3152b5d533e66281172a16349ca675191905606848c8524f9056108c098924f043a01546875191905608748c855c59ab63afcae255d584fe1224aea50838086010481d4ce9a62a1064836558997224414ac44d779aee41d28fac8310a1e47d295ad1a510555416a8292b529c9337e66f8ce91df941564159345029e4152976c6cb106142b6169882e9c4f32f465b8e6f1c4d519ea729467283e42b29d2c82f069a4e92b85c82f2e16537a927c82b00aa108c9275237a82a18a430b4d158a6a34528ffccbf23fd34460dd94df23ff08fca5350338fea40ca790c82f01023c82b77c2fd05f24d126f6c46904160d046f64ed780aa3b5a964c519259147368e6852eaedb180c7f34e1393a2273c95c856727595c3e312970f2eb15dae205882f04924e9c19f8e711cde599a941c8290f4e37da8ecc82f23b218a4941883105a606d498984610f665dac19f8e132eda09dcb7791ff036a1eccbb68483090e09dc230873d086634447d2840d246e538c0eb94d724ba05740408df905164bb411e9082a3ff58d475287ff0cea1c943ba874f1f495bbe2308d81023639c4b774e13a3b24a0c709827710620b4c38a832504d23d6c33a91ff105644948fe4e1388164764314833f10620b4c0da931308c23d9c67b87b30e2a48dc7c896f10cea41a4268882b24164712841d43f1b995db6a75976d0f255dae2458830a50718a44189313250620acbb5836908be50fc841576baed6269472b90c521d643247098a8721a24844546862927d239948698f1514f218ac94192411cb6397c98b90d7105643648ec87b30cea30745d293bb106206d446093131ed644944184f6b905e2e447b38f6b05a63bdc76f87ff27221dd46fc8d8f2406437c41881b5105e11848108f6719ee2e4461e882b043a31a408d904f06e259bc6f98dcd156e0534027963b1d7a2d240c9911d1f62536c6f194651eee2ec45e292f11bf645dc9408c0d225a0e349db512d8e4a1ecc3a7811b081609243ce96d1225a09dca008f96a76f46e49db5283905e4764941883105a64f32941c831036a20bc9418f6b8e7a459a941d1472e12437613b9586a1b320c423b81b521b14f9e6878e1aa3b3384cbb589a51cae43148758a8724222a3431493e91cca432486890d322ea4eec315931323b220b47fa8b551062122c2438483156e398c98b8b6116ee51849f3882d04d220c44508483090e0d5c0da847726d24374941882d04d20d5c23b81b526d24374450842f1ed63ab406a805101ba3d247ae8e751c6e3d046e65283a1124a0c1be882d04d20d5c23b81b526d24374b1c805101ba448c0f094b5075e47b2941cead056e0accb0781e5076e0ebc81a53e788be20c40da93e70816307461e8ba518d24a0c4168831036a0adc159960f27cd4a0e9418cc72356476c4168269036a2e3c19f9236a3b74dc48b991daa50707cc205811b105a))) (q (q (ReplayFast.packedGroup 6 0x5f6641782d3067e45b41348cf4afaf3cbcac395bb104d5f5631485190c2d35c6378852c9ae735ccbdf852b1be63f7aa49c82f08ba18a4169907f2c76524aa5dc6172bfa144c39c9462af872d1cbe15465967e4f3ca3297ad168d518e3d99462a9ab5354a5d8e1e9aeb35d46b88f7cafa718a441795b924da209c4618616afa30da41fe827321615bbe417824908ba5ef468196ee9b2f20bc12497bd27e2365c681929eaf5f5354bd757cfa9aa3c5aaa1d18d2a855efe6b997beaf9b26ec2a289b8af9758ec30b57c9887e42c2be3c7b309163a6498d87390d161e4abe2c14f2bd15276a4e9106ac071eccb0157c3aee25192be0cab72f593a7e0c78e9e9f5335d47d48828a5531ecc9545669849259fcb3453a786e64e9abdfcd710a614a36418872725193a0674083f6af7b20bc124845d20b95eee3959094af7320bc124845d20f15ede1de83c127cd3cbe13b82691e5e1e4a9ddd3bb105d53e6a7c8830a55b4ab430b57b58e7a0f7c2068fa4a697396c9fc8b3f22024d2c7e157b387fa10343ca565988d659627fdc0c101863feaac7c2d3067e563a7b7ccf91edd54365468f152a195ec62459494af5f2a54bd6cf15275d5eae53c978aac8b092414a51b9ad0e1d4493950618fbe5a1ab21c73d2c8549e682e927920c237cc8dc86290a51597e3d9965e9a632d1c6984d3588ba41fa7bdcfdb1ef55b661b496d8a6c74d8c6e7511ba23620ba890d0bb29a24fe45a9882d2202384c7e150b1905e117419f90b0a36319c4363871523615bf65a48fc4a1e709e40ab91c29fdf396ca6892b91fdd584e211805506ae584a9a8cdcd1cde4d42a48d49127a94446414814f080a44fa9c1d3831fea20b28fcc8310d8e47e2b96d5a9283e5182a0ecdd11cd25e42bd3ce572ec628b2bc8c3472f214a4612482752521433e6e6914f022635a2801c82f0bee17f478a8ab7151a29e428789bb200628ac7268a81152a4ebc99f90eb2e6653fc59f8b472ee2432c86790d3244a180c30296eb105a3fd4ad48b5516ba46acab7851904d2209c1ab921d0a2a58ecbc4846f18ce5e9c5e6851b036e30f419f8ba5066a2ec4872941d167e17dc2fe8f15156e2a3453c850f1376400c5158e4d15022a549d78b470c061814b758b5516ba4cfc875973329fe5dc48d5956f2196433c8699225105a3fd4ad485190a362e945d890e504d2209c1ab963b18ce20a490e8bcd036e30f43d3972d2d7e4c54b328e19172220ac5208f192c4a2e6410e958d2d2a59c49788e69247a37ec7a594d12c324fe488890f2a83b303496a93c3178a4bc4940941d18224b345e08bad17222e629e1cbb922e60b940f793c2a2234404ac492cca00717f42fb8a790a1e26ec99f90eb2e66432c8678ab729fe434c59f9225104e14543019221243a5e9c28c8bcd0a3606dc61e9003222220b45aa826906ae3fd49e795a90fea58ec339978918ce11bc4178b91067e562c5d2833517624394b7e846f249e1ed4b5f840b0e9253a43bb8f471bf2535c92e82e9010e0ea41458dd12a4a477c0b38f66adfb3074b4c882d0bee17f454681b72dfa20b478a8a7905d20b94a54952517720acc9f78bc525e237ec87992cd17822eb45cc91ab275e2a54540912102da4462890ca2d22415bf6b2481ef2dfa3d1ab4cc1f12d3144468018603244248743028f591f4a1d7c88850038c061814b758603244219cc0db85f7243a180c91086c70fea44b4bd3851b0a1e376c4169003049220ba801c269104e0d5c08d840b072e0e544529003104e0d5c10e8ea72ce25574a518d350ee9400e415927329460f541e7943b011e4a749579003041608849935773947e5dcaa32d58b28ca507ea0f8b5c99bf3f84b184dfd9bfa226482057a7af4e20ac28d86050c06143c90e88271f9e20b402583571dfa337c670882d06ae012c1348f1926c24a1c41757a78a365e9c416804d0a1e487441383572c8a337c67082691e324d84943882eaf53209c1ab926eaf4f181430196eaaf4b4f5477c8db4acd337348029668af471a5c9974fe185663f82bd0cd571ab21814afe572188164a1a8cbc82d198232fc8cb9720af3f385430c579d86c2502a9add313041214a2a31cf590f25395e72b94ed28c64d6c85d53e7a7ce20aabcdd4d12aa55bbeb77911caf331ffc23b8774af2f122cb975795ac764ecabc9c47108ea47babc8c03d22895e3e3659300af1b209c1ab8827105a20acb389258af173c5c78a93aea2370d0c88d5787904e26e4bc357899d7e4c02bc3d1f721715e16a768fbd1c9943ce98c90f2af073afc6a25781a9a23ef472d535588d64d52b02ce4d2c0a26eabbfd0ab22013dee02a8f3aac1f18ac30f4f5d837a3d729e2d3c5105159d6b3a82c31e8d59d6b3a960ea42339849085013905a404c7bd8dccaefb42eca68577b84ee09ac41687091aed5de63e086750d5d583620d960ca4674fd46909232aeef536c87790f51bd643047e08c35184a30741b18ea0aeeb2a3478a8a952b69393672694ed28c64d6cac65773a67e2924a319763145a5632955c8291456402495552b59c3e53545169009256a28aabb0d0cb2ec153f68648e6121a24844a7e4eeb8e4e3baa854d33f215151965bc9464aadf2de4ab7546196f2518286bcb772add4c5e98b90d6aee34c5c5b15225a44a435a698d22516c5398e5568e629c0f381c54250eba1d6) (ReplayFast.packedGroup 6 0x5cfe124973e9ce720b483488d71ce55836024960ca78b53949e295049be337c49f84d2ba71e33527a7c0871d255b0eb6194e49f473e8c7a756c39c2642aa872c0531ea54dd634a95caabd757ac73451a7a34e4e149ba54d5868a120c19b533f87220e34844541fa1ae507cab757cd93a215b44e74e9f82963a7a711c7251fb151d6a3a8e22a6371eeca754e3b8f52598a9e2c9bb27894d2e5a9934b105938be90e8e2ea78b384c8594e2f8e8a385c7ac9288a4632d245ae9504a657357c8804d3fa20e55fa6cdcaa303ea2a82670cccd19964ec26afcd5d1abe4e0a6b3cd651ace4e0a919ccc3198a4ec2819c8310e4e40ca7b7cb3f2f855af641885f72d794dd69ba923cae1720bc0dc8e6b2e15388688086eb27593fe69788c691ff1350e34c869d29d55dee33a977aa8a31ecca2855bd84d2505276fc82d104e0d5c10e8edf2b79546ea338b98af0b2924bc24daf985a36bca6d83851a0552162fb8830af635ec441757af951a5eba6c7c6750f661dd46c78e2899c709a415c9790af6318a4bd885f50a26554430d57b1aaa25ec4671850f104e145478d851b290a5544314926d1ed620b4a8d9462af6320c42fb92a2aa3717cc30e4ce38c52554430c4ceb99d6338aa42d5510a325a9294fd29f105d59b6b368dd09b7f36fca425551aaa220bca8d85f72f6220c2be0ca952f81546eaa885f7252e546caa885f50be63d643d987931e361334a75873d2cc610342fb81b71c2a3f6c418882f21620b4c22e940f067e09249fa8315064a5ef4beb8d211a8638847b7923319c20a22a8dd51b105a55442fb85ef0c2606dc3148d9b0e4a34fa6cdd51b2aa220b413485f71062184c70a8629105e366c29b96da9b3717dc418882d105e44941698269104e50fc7538ddb278e35bcb318793081a4cb4092929e9d4f209c8088ea71b9934fe417833f10620b4c1348d3f2ed6102cb6d912b2a2233d46cd551baaa220b42fb88310bea546c39e87251e36238c6b78797081a09a4858551b905e20a4aa88ffd105a09a42fb88310b8a18a4169833f2a364cac97292310f4e38bc9fb93c509be365471d931b228a5f5c734551b84920cfcaa885f710620b4c416882904d2184c31497b91be6546c5c89551156e20a42e28a412f9a28acac685ef151a4cfc52497850bee20c416994d5152a5eb48d58b99067e5ee46f9882d1fea2d5490894ff167e4f3cac5824929fa45d4ad48269183a31a430981b70c5219cc87285370a865b0c14580c11a5543966ed8c0d17664394b4a90e910620b4c19f97d72f721174124882d105209a461e8c690b8a209c1ab8ba5175a5f4c24184872eee30344168c3d1fb61034bd996df26c235d434a8dc11e3243dc5e682b51bca3e84b4b5777a68253a4973828b2eee374406092811bc235cca498e38aa374f1c6ea8d6f2cc65ecc7a290b119ea030496d8d9b1a554c6e6f0819b0bd5366e29b8ea6ad8730344148c1d187a1034bd996df1aea5b0c6cd8bcd2d2e30bc78187672319524e80c8bc0afa720c4169940f06e6392ab77d6ef105d3dfe28a85131efd5bbe19f96eeaed720bc22e840b04920cfcbde97d704d234847349233007e0a5268ec27f1c153cbe5c8958a9983330465f91fd2b093eeea72956e9dbf3a9c76f5365af6e4d9285ac83108ba42d2bc6c82d04fe5e32746c51b0c2d56f64139315265a589478c81251edd55464178fdb1c2a1714aa895bd1d1a04c419f88312d7a09247c087f50e6e505c365930b2dba3f4c68195711d423eec1d88f2f20a20a4c68e94ee9d1b20c419f96bd04921ecc7c087f50e6e505ca2786cb26165b747468d032ae2528c0e68394aae3491c7979340a46f09cc79755bd905a554441885c51c2a18a47ed82692b7a102c7c087f50d96505c417846f067e0924a028d0329d248dc6e89223024a4a94ab893e6ab7b20a4416955104d220c431492232b7a209c1ab92a51f013dae1ab8f6aaaa35544bb597d30f66524c971931aaa6709bc89957c7a52655a298dd4eb0d164c6aa49c82f29265544bb597c71052102c33a87fd2fa618a43d992b70a2a144c78d87930d164d8ca2a9183823a4eaaaa8d76b105a18f4413835704d218a491195b92aa220babb5c82f2fa6524cbb5918311423854a9957dbafb64b32a99c7251fb220a433a930b0f661c947d28f2f0e9e4a7cbcc81b51e954a7e19f82492fae5ef49a0929f2951460e41785c529263f6c70a9183105220b413488a10c52092419f94a92b7254cc09293e7244655c47b55533afae39a28c1d76b0e4a20b4a4997d30c5250cc13b9183067e20babb5c82f2ed61714be994932a6644943148fdb1a7e0c9418a91fd2b76546a69fc33f11425ef4bdc97d70492102c8588e712952339421e843325b634fc67694cf1ba154ce33a8e150c5220a4a9987b3255a5562a99d7cb0c2e54cca5d926b0a26356c2be873b2552527c8228fa926163cbc3508e3109c23b44450882f21624d2419f843d08665ef47cc8f270dbd5dae417845d049220b4a498629114209a419f97d72f725ef48c1882908165dac73894a9087a10cc96d8e6919da533a8c1c8a11e5654cc8c18d04a6674ccc7ef54d5a9aa4e944d256db85a60cfc124845d2db65bec88c57dba2e62f02b9dd73b1bf24cb2bebc24908ba340abeac33f04d2392abb5c2692ed5524ebe994932faa20bc39e86292fad)) (q (ReplayFast.packedGroup 6 0x20bc6c0846b226e046c2058249072a3d5c1b687c10e7a5204a278787202251aaa7dd14704ee4f4c9a094fb1f6152366689014a15f5cc428d862b0c2d5cc6417882d10565cc441890af291a0b4c9518641104e3d6c41782492f9620bc169833f2fae121c24192a3036a09242358f2b0a2a144c78d92cd29da5fcc72284330526482ca718dd12c5648aabe5c829294e09d4738548dae6220c441681b5272b20c4417939508d65d3e41882d32e9d42be418848b10620da46c088290c56552428c8616aa9309ccaa45731905e11ac416882b2e6242bca4690af105a20ac31597cb105a42bcb98882b105e092423592f32e125cdc39e934aa5e72e4441690af25e63c5451f89a51056402453c8a8d22c62d4c59f882f08d644dc51590bb29a25e9c5408f172aa62d1c5ae93c5173243148758fe92eea3dbc76990c921aa49ac77b89bb0c561eec61e8c0d179a2adc30e86172242190c31b921d220a1e6c6b987a90f464bc45d296f321c6440c96794c8af9757a434897cb2ff952364148d81226e1cf421f92a1affa1a4495054c9a5aa5322979c82b0f7618ec9798513243a3f3c3cd948d0b1e3892bfece7b2c654d2e417833f06420c9cbf250afa15e5cc4416882b26962e444d290c514f243acbd38fe921922a0441597312ffa5dd4869926b1dee2a3454a8f1522c626ec413862b2012122c1fe882f049211ac51f83611da644dcbce83c31ad23484515811d21765344aa98f6f2b6e556a9a5c62b09165e8430b85151d1639ec78e9220a15f20bc4148f5708d6092419f96432cd1556e4d297a715022a544159009147e28ac85d94d12aa60ff44178249181a2e445a98bcd04e61214244833f156e556c97390af174a41ec91890e30baa2e6496a9203269655f45d6910325e24b3c8838c11221638e48d79476affb18ec9515731ae6220ac417882d067e5ff475b8f812bd21b2c7cb57fd9cf657a49ca86912c653ade16991b2ac8720bc16a8f20ae6320bcb988d812c860cfc1398f5708d6389cb34573190565cc4414862b21ce20bc7648e6d0d963e02b98c829105a39ecb98928b2fa258cab98c273105e39b4aa486cb1f0146666f683ff251e51b47ab811b08d64dec8a88dcd289646647a3808f010e53ec10397311d6d55fe878957eafef30d4bfb57fb974a438c5d68d73299d5e9e86297a6aff33044bfbcc2128ef4a04a3b57f5985a536c1c19340aba747bcaf595d2afe73e9472297e4afe3378469750d196a62e9486857ef9c9242dc9ec9172a2f33d147d24de982fa37a26a2c8310d821cdc6a250d1968e3dbc5ae90e321a24b545cc90ed29ca43d49198d5f1bd64a9c8bc57ed9cd204940cc9050adbb20bc7d296dd2fc9506e87a941aafcf43046f552c594a62954962923d033e5f9abf5c82d104e465c7534ed1a5e24ffc87092cf25aa30448788c21186e3b42b30c7a72cc13b867708e56afd330f47e04db18d1a36c294dc1f92bd55d26ba4929aad5b1d9cb564e978d7e3a5aa9fc45d2a7d4b4e969941ea19b4c0c8664d3fa1e234fabf3c2f905fa20ea6bac82f04920d346ba57e58f4e1034b33532ba656440a710ce2122055f8e26693ec9e0b303478257a9904e02b4bd457e197324116a588c2d185e0f6487192d5175a35cc97893ff21e252c4b4b8c2f1bd61e24b3a920320895f7e7378d029a4b34941cc57dd974a4342a5dd0e12afa43a4a5d52ada1ea4ab2a0dd41b1bd55bee871910321d2566c8774f05a92646bc7e096751e0a37aa770cfbd2e9138c66068bad1ae64bc471893ff182243c49679697177639748f2c6eb2cea4d648f24ff9acea37aaa64d281220e5322768d6971da152c68718bad25aa35cca5850a99c9a3ef485454b1a1da4bc4a5850dfa1be461496a8ff89da33b4472e54c9a55253228d1c71523463b827efcb9921a14d2694094b09da33f04b3a5179a2f24302718cc0d292646bc7e096751cba3c167828fa9a1e24a047698c1ca08b4b3c7e08c11235d4aa66089492a4d72cfc91250d1a1c62eb496a90d1297743b497890f527fe4ab66f58c352835533e96a92f121df43b49ff90f5186a3974a0dcfc1218142de85b8bc3283539265e08e48a21344246195319a63243ba71cd319184d4a0694090eea9274a046134d7397662f1a871cbb121c543465d88bc6a193432486850cba196434287acc6721e9430e63390c2a183319c860569798d243d28c3cc69218559d663490c09dbf1ecc76f5475a8ea209ab87c7252e1d5d56baa8dcea6c73c6c9b15527996e549abd1c5172f455e26bc48830af075e0c418578faf1e20c275ecebd10555f5ebeb882eac870da4b21576faede59d2b09c2692c255b861b096e09fa71f8c7e94d579aae461a7d0c515251154ce1689532a3e3387c8f84ded880637b290dc3672435589e6ab9626a5b31a4496c4e1f9cae387aa76d2cd2ae14ddea0088310e6e17dc3fa935f27494d468fe9350ae9b18f4287974ca59b4c2c74886911e3555e6abc9146ab132e447e1958922064b349bb9107218e480c6c78b54a15342a4a76506d8f6a1e6ab80d5eb208559162059644acbf597c4164e8f9d1e5c048364de59c2a5a9287bcba5218d35d673491ef010a510abbbcddb278d5f4e33b9132a51b122c946552984d254a2ba6c4c70aae5d32b7cc33f2df15a564dd8d9b22413ffe24384751ffd34d641882d31a69) (q (ReplayFast.packedGroup 6 0x26947f794d0ae9f5fe4ba78ec9279538f651f89a521763c545468a791c7a20aa9e5c727105620b43e087090d82513c96f937d0cea1fd49e5882d0f825a7c6d6917f09921a247398ecd1f3e51148735477986a51da71ed7f31c793b26ba7882f105a5fe44158ec90d1a20b436087090a321bec37e86ff0f761cb46f7879f0f42483c3128eb92eb1483e30c8637241e3ae675c9060a47f1c9c91f574faff220acba78727105a1f044178e7b289e4b7c3be878128d64dec139833f24da11ac1fe8249248e1d543a787572f1e5e249058d031baa37448029681022a0e82956d18525e237ec8819107175a4b3c956574fae9e226c417882b289628ac516946d1e4a209c9bd924aa8972e945c889a5218a29e487597a72e9e2adcbb08fe929fe49ac77b882b2ff2122ca258f1515022a3454a93af1ede438c59f882f067e226c5e68b53105a28fc85d972517322eb46b992f11bf64484b4a8bb917764aec37586e7275a4e2c843882b105a516c3dd9526a10f4ab484384d10e2a1f0433a8df120d15a564158b91179a5d3c55b8ba5167e122ca258a3f134a42ec78a8a792f4e2a045468a95275e5c945cc8bad224243148758fe929fe3dbc6b9976124d63bdc87192f11bf620b4b4a89bb0a1e190469d8f94ad2b28fc4d290bb1056512c78a8a8d156e2e4453c969510565fe4416945b0f76549ab4ad2ad220e440cb4a88292fe638f2925c405105e0cfc23583611ce209247378dcd1a06492c6979070aa1f2d4c59f97a715022a549d78b4716ba20b451f882b29ca543c70990b8a10f269441389bb2ab2431a7cac82d10561eec7f386051f2934ee27d85552e955a5651f89a5151a2adc53c882b20123c94b4a55278e5a5b547c086050c063d643ae879ea2432d4c4168a79259e5a245dc8bbb2576440c37586e7275a4e2c890572596a62cfc5a38b5d1e2a2a344168a792462543cb92950ca89717f4a9652ad982638e476992acafe73c545468a79134a54349fc8fefa326396c7f78d651f655d3eba797f9105e20ac9c897f328da101419f82731bda512490f958502a602dca25952700723bec06d80cd01ae5c841458d3b29c60b8c17382e9210e59246e8942929b95fce413850f2eda3de2a6ec12929b95d3e415882d1e125fe2941cc131c713c2641487bb227a5e84348868b1eb23b34784857f254616dc9415121aa1a440271eca3f1c7a50d48904e3d96a620b451f882b220238f489055599dde5f3495352ada6324ab2699c7a70f355cc659f8fc2aff320bcbfc88312e6209242059257067e590ca5391fd22555cc6bfc9731036e20bc235882d14f22694bd38a81218a43ac7f490c9147e20ac4148a2b21762cfc12490d51a6620bcb9881b72ff23bca699c7bb1a665564346873d0f2e4d2cba74d33905e20ac41681b7105209248048831181a2e4453c8bcd05a60cfc55b96432fae53fcbc5926b1ede3bdc6998ec5104e5fcc39e843306e60dc496d97b51c8a40446ea93412416533419a8dd1214e07bcb158ecaafe720bc41681b71052092441882d3067e416c3dd8c3d0c5640242358b9116a629e484497f30ffe362c8498f590f1e35f46bf85fb28fa543494b9231183a2e94ad28b990dd63c0ca584d33905e20ac4168249067e590c41882d30f7611ac81093952a820dcc1b8851b202234cc6688827066e45142688641214e521c7d18e78a12720bc124833f2c860b4c2359093270e5f94945c11323f95fe6417882d10565fe49458d810e7a5c244178249067e590cb34528b905a5cc430286032ff24ff4415882926564a2c7668eaf2b2a20b49fe88290c5620bc1b0922f023a426c1fe824908d620b419f827325ce41ec2ea82931ee6377c6e987bb22f956561fe882f049211ac19f8273052620b4338928b1d161f0438495950fea419c6d6944eaff320bc12497310c061814416882b067e590cbfc8d810e7a59a47e757f9905e092419f8bcd172226948628a7921d65e9c7f490c915025cc42fe977521a649ac77b8a8d152a3c54301860508d62d4c4168a3f105620a4515900921765344aa98f6f26560ff413997f91da62e4453c89a52f4e2a0486290eb1fd25cc42fe97751e2a2a3454a8a3f145642ec415882920125344aa98f6f0c5620bc124833f2c864324869926b1dee11ac41683fd04e60d847648d69073e4b9c8ce811d02263aec1e1907b21361754792882713760a2c14996671ee63ebc1688e6f1bbe40446698dd32ab63a043c8866923c233a2bfccab71e4a5434413923117322cfc92382932d2a44146b992f11eb220b4995882f24da0ff45e68249181a30749ff882d0f82565483390191f5a43849678c3525aa5fe2b34c46b067e3d5cb34532b8c0618148018fcf2652385aa10c3ff023611ac9899420a333487c8cc5493979a2e445d290e3175a4b546b992f1250243d46f590c11f8230d4a498c11259e5a2499592a6ae7b330486750afa20e4422acac7f50cea1f04ad99594ae6320bc235882d10565cc428d90af10625cf430b93130c5620a408d82491b02102c70183950e7a10ec21e91471fee09dc94f573dae6242bc418882f08d620ac124973d1052360420591ff274e0cfc8089751104e4b6c8b88cd729195cf6418851b0c565cf441380b7016a06d4a8850afae62146c417846b105a20ac8578829023609246c0840b072a1cf4a7d882b1052) (ReplayFast.packedGroup 6 0x5f8660e8c0d1ede5f82823d3130c56411ab9ec2b92e7955f65c88c0d2fba30bc3c483d92406438496a957c9e7317f431d92a2aafb3034abe910528374bc496793ff182243c48d7941aa4673dbc919958aadaf4c8c6e84fdf983a30345dc8bbb25761bac9ac8b911fbd3b4619f9642a32b2eb48ca957d1da15d3e1248c2d185e5d3c1ec87870f1235746e98f771bbe39a4b6b54958b2a2a32774c4fb1dd153364158e09299a52544178f3910523c94413937b237e5934b7083fd233d3ce68df827f06c21064b1e846b07fe3ce472f928f196e3dd48cc94211e46209aa4ad4cd105e525470494cd105e3d5c4158f2525ee20a2b24c35720223bea97bc27f07fe046c23596cf1ce209246c0833f200a0e5416a80812cb2349c97b964919e6439c7134f5790563824a66882f1eae58f43158619104e4dec1ab827f1c2a11ac39b87b50c2e06dcb26824907fa0cfc9a094e91ad60dac1b690052022595c6ea8efb1ba256dc3fa81190ce651341ca4d6b87fa11ac91792631ad6377c96585b71b061ffc6d14f57a99a20bc41488271c1236041b6826b1eae0cfca8382d51c95541e7ab91511b0243fc8025481a5725204a8390fb1f65465660e8bb92576465471854cda99a5dec704882f1db220bc704977b2e593b66413850f105618ec41882d32f363b64b1b95349db320ac3da863b1062117c0da8ed925d64b72bcdc63b036a09243da979b286e17ecba296c11baa4c4420692572a715cb641882d32b1e02dc05a81b52a7d5336bbd8831105e29e44d297a7150243148758fe92eea43248698f15151a2a54a66968b2aa64c5c59f8b472ee25cb4413882b0f6a30f470486410a1e3584acc8d350e7a56c4a579320ab3320c40da8ba51db2307478a8d352b323c0c39e8d9320313c0e4188ff5181a2f34a9a9637156e3c0c9fc90df1f8a5394a0f54cdaef620bca66882b23da38244188d352b1e48d46804ed99db220c28f6c82908165dec418882b105e53346c0873d26425b92bbdd77b272220aaaf6d5ed26c247b28cfccd3219d5dee53c89a52f4e2a045468f15152a5dec55b93aea2cf28fc8b3882aad172694b4551d5947e20ac4d28829145a42ec8ea4d9184ee1e2c14893f71b2155fe60690e322064b54b4490f1182255fc8d78c21220e467c5dc8bbb257630c43759358a64309dc4178249036a117c169833f26821bc437c920b2fae544c7a38dd126260464990577b90565deca0a87370f6a45dc3c986952b6f3b34adb5415a82a20acbbd8e0904d220bcac38f25104d5cf601f9644a82b20acbbd8e09282a3c94413882f2fb20d5c134937b1df602dc39b90072e79505651f89a5282a28ac85d882b2ef629e4bd38a81218a43ac7f497752192434c98b8e09183a2cfc5a39771297e3fd439b96e504ee5afc20697d9179a2cfc3fa9009187a303453c8ab71e4a54344138fc506ae5394a0f882f17220cfc99295711df62e64a74963f05a24044bfd8f47036e044cb5794daa82b046c415977b1c121cdc3da96bf0f26103413b882f282a55c4124833f1e560a2ca7481b702da4fbabecc7372e0a5b94b839302aef75dec41591770fea1cdc36088291c121464b7294af225a1a54766964727a620bcb37c1b526e2046c94e8e69049259bca8c94a6aef75dec4149137105d5dee5d28e0914f22694bd38a81218a43ac7f497752192434c98b882b167e2d1cbb894bf2d7e10341348c1d10525decbec90b0aef72cfcb5f840d04d2046c61e882f172211ac124833f1ce24d04a0a8d812f860e546a090e32ef60cfc2358bcd181a3304a248f7527865abc8c297f5299d5dee4138fe70c8206dc30c9543a6264c8294ad50d2a115e1e4d29786af3720a412494a50a324b1e96396e4a26f11ac89b54bf9fea56a2919ca7919c248cc6b39413297e5e6a7f7d31b0d2253d28ead4d123aa3fba96fd79921115a2e41389b923ee51caa66c8312b0e0b4c9bd8275216945ee8bd94cca0433c54ada54bb973652eabafc713205d459e4148a2b20125df2918d231173134eeba98dcea73b07bc829574f985a4d641c4959183e25ababfcd4e31ce938264158e092ff25644416882b2e9e20c40da86750e4a20bc3dd82d308c24dec9ce97971c8a3e944148e710e9e4b6c69d539daff220b441595910f76545c417937b2e9e20c4169958704ea42d2704c8270a1e19047044d3baf323a92704c82d10561eec7048614ab235d3cbfc882f2b2220ac41386410a1e20c44168d611a7619d48a181b5091656649ce9166ab235d3c41881b52e9e56442458830ab235fe4ac8882f2e9e20c4936846110560b4c41686750e124df43e0975f20421ffc39e968b25be164494a954322fe4814bbd937927fa56b46eb803925f15646ba78831036a20bcba7883109165642ba7d7f9105a20acba7931b27965fe4416882b2e9e1eeca8b8bcd167e2d4c4d290c514f243acbd38fe9150220bc5c88a3f296a28b485d8ab729fe4f3c9c88f15151a2a549d7882926361a4434592711376543c9698b991c7a44146b992f1219243549358ef71d9a4a8c31b864304ee5d9c3d287a1081630f45d296f31c722adc5a9882d27223c2454697f31e2a2a549d7923117322eb4967968917722eec95d8e209c73440c87191071bf6304c71c957f183a4ab40da847705a64da494f53cb8d221a2c93888269d93143c3208d3a9fdf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87402a967919f2023cac88087016e40940898d07215d59e6b3c957d105a209c02a873706ae20a4b918269043a14647e0833f104e332467c808f010e0c8c91a90252cb2509cb3b4fc1aac61b04abe882d104e0154b2b873704d20d5c19f941f145611ac3fa8c3d2662087460e8c0d29b648f46e88ba51e965bdc77c8fc1291610dc55b8b91297d59e65e6957d105a209c02a96570e6e0d5cb918269067e507c53c89bb14563934540846b187a4cc410e8c1d181a48f4a6d8dd11e962e94b3c957d024a536c4168ff516aa26948628a7921d65ccca1d8b3f21aa436cbba93cf2b5220a43158a2b0e6e30746068409081a401c9b08a411e32414485d819903365e4c7be8ab7097a4a9ca5d5679a91610dc55b8b91297d42be7379658ae4720b413482b92e464d02ab1c1b71e553f069b097b32d3a1bcc36b541f905a58949b094e89a7320b47348dd11a724192a5fc82d134a431453c90eb2e6650eca7f90d322ea2d5478a8a8d137639345408a95275e5674a5f8b3f168e46aca0f90e3104e2e645d68d7321d243b487a8deb21823f0461a93ff2b42566caac91031c9e4a52b2bd57d214220b420f83fd04d6209c10e805506ae5ac477882b9105e0924235833f26f6595c6e881192ac658bab2bc82f2cae0b4468151af983a30349ff90f12d12304461091af28ee430c6168c2f1bd61e248609203215e3f2a69ecd3d105d558e4138357043a01541f983e32ac659e44175331904e20b43fb85fd0e6e4cc428c851b2c764d7c1ab94cca66355f441393310e6e102c4168ff50bfa469408d87f716aa26948628a7921d645947a0935f105e2e446c083571ec6053c43d9353156e3cac61e8f71209629045168e59007e42ec5408fe92ec23c5c810978b21b65674a5f8f6f23562e6436097dc9ec755f49989165105a20bc124840b1ec55f764178c1d181a2f3419f8daf2fb93d8ead5846f105e17f439b87f726be591ca948ff304d20cfc7b894a91a063d8a8b2c82d0236209c02a845f23fe0d5c8b2814d2aba344410e8f7119de07428b2c45f081620b42fe811b104e01548b28e150c36454c823901502fe00e4688929d1e6e471482082451a72542a8b2c82d22ca117c20585fd0236209c02a882f04923604a85843f088a111ca9a979b1f123cac68d90491cd23744a8c93bb0102529a677cced19de408a8b2c26b22c94abe1ab9528a0bb20bc73892629a7b34f4123905c9f133e249579024a6631fdc413882d10524cc42fe90d70bfa4cc4b2350d786ae435c39b935f299b54a441750d78bfa146c7955331905217f4b1d8f2aaafb55f494b957d1062117c41593310f82435c0da917b299a3b146c684d10c82143c41490850c32046c205931323b24a749b88f8b1ba2378ca3554cd905655f4418933121ae209ca66882f02361f0422f8249270e09dc8b3c40b04924dec738943ca99b38247fa8b3f156e5334abe933121ae45ec78a8a79134a5e9c5408a8d152a4ebc5a3916727f23f14a7290c521d63fa4a7f97712ade20ac414943b21aa4894ad48c1d106230f422f8c0d105e2e441248b992e6e2f345d29044a2f745ec41550d7a99a55f42458830a66355f4418845f1c1220ac99886410a1e3b14414840b0c324c4cb37882ea66355f44189331036a209ca66845f1c1220ac417824921ae046c2058d812cde4fecac8873d087610ccb728277280a517ca6b925d010258acb6b94a6a1af2adc53c89a52f4e2a049988a8d152a3c549d791ab16aa20a4515916727f254247048ff5134a431453c90eb2f4e3fa455b94ff167e4f3c86b8b91173244146b9882b20122a3478a957d1376209ca1d90d5244a56a451f932b299a55f42458830a65730f45d2932aadaf39a4a8c545f9e8e07149dd532b981a2694871910321d2566c7828c11216e55647245331aafa20c43fe882b266220a4417811b08be20ac6c093fb0e7a5b94a5e87b51b394cc631d862b254618642fc9330a73b0f649ce57378f761a34b9b55438c0a3f3aabed57d0a1e20ac3208e091e4a20a4205811b04d220bc19f940529d23d1c9518619036e550a931c82f04920cfc6c0964320095cdead897369e5b18ac28c8f2d260555f6abe9263105244dc41755ed8c0618147ac52639c12209c93195ed06ae09a4415957d0c564cac91192a52f423cac30e921d1c2a517c9858fcf1bb220bc134882704920cfc8df937b268253a4b2b8f552dad57b6abe95ed105244dc41755ed956e533441392632afa20ac3158e0904d20d5cb1c882f067e40249c895ed137628fc89b8a2b2b1a29e4a868b91134a5e9c540978b23562e647fa8b55167e43148758fe91e2e40849e7958b2876435486d8ef71da630f46069493104e18ac13483572c7220bc19f93912fb257b6417846b086a10fc22184412fae4da468295ed0f9a185ab9bd34b2e6d52ee53c978b2356435ca869509297555f6931882b0f6a1cdc70494cd2dca09dcb6f8c3d137629e44d2882f067e55c4a7494132f925f645e68ab727222a34abe868b25421a44766543ba1d64322a21c3fd04d609141598292a4c70ff4704826b104e5334417846b049212242428357067e0a4c1f892632cce021ca21831f287647baabed0c521d65e9c7f494ff17222cfc5408a95275e5f0c86490d5244a3bdc4178249183a30348d58b992fba30b4617957d07b20f5ca8493b92989) (ReplayFast.packedGroup 6 0x5dd45468a951e2a2adc9d78f6f10523a5c41896570a1e405ca1d90d322ea3bdc39b8f2b2be244d479491e51d2e20c441496572be21fd451589a51e4a290485d8b9114f2395c54090c521d63fa4bba8a8d152a3c5455b93af1ede20bc19f943b21a645d477b882d23ee2e947ef89a5218a29e48758a2b1cae3fa4a1d8a8123ca5dd4869917517223bdc5468a951e2a2adc9d78f6f2afa20bc19f8ba521c620b420f88291d2e20c4b2b850f226a3cac30294710e6e3c9452090bb202e09a48fb8c1d181a1b043868f2d2bae510c8d586fd0dfe2e648c78bad1ae643a4acd8f15151a29e49fc950d23c63714799559baa12440cacd93ff28ee30846088e492bde5bca7efcbcd288646ac5cc8fdf175a516c6b992f1235e54249fc950d1cb641f44dc866d0a8e150436b4f29987a3ff45d28f2910621814a38850f0d821c34b6a95d71b763c4cba38e949e532f348d58fdeae8f3b3429f9746abdf1eb4af751e390621fd472d94d11372478c83e96071e5143be78a93af23562e645d68d7321c643a453c90ef2df656849a4d50925764d22bfbca79145647c4bfb4fdf981a438c96a8c1d1fbe2e648c28bad28354796b2b8e9710624cf44144e97905a55f474b91e52cae3a5c417850f08be20b4205862b0c323854320966f02c25b1413482d3253d4796417840b0236117c169833f23ca5f5c69e814d0072534a74bce97134a431453c90eb1456395c7f48829105a3fd4b2b8c1d16aa55f4606882f17220924ab6882f04922e4474b89a5218a29e48758a2b1cae3fa4540882908be20b47fa965716aa55f4288862b174a2adc914958f2ec253fc5208a8d21b642ec78a8a951dee4ebc7b7934b09163a5a9a5cc3d269646ac5cc8bad1ae6120c24388a106165f5c82d8f05258a4a52ab6cbcd0916120c24388a104d20cfc55b8ec5187a5f5c82d850f0c565d84a7f8a412ada4adc30c92c521b642ec70a97af2a1a3bdc7b78fc917322e94bf090e3175a10d439b97c925aa35cc7a595092dbe5ecc9788e69220636449ff9689240634fa9a5c43f202e5e84981934b2cc53a5eb2b850f105220b4315956d1d2e09a45e68ec7134a431453c90eb1456395c7f48ff523ee2d544178b912b0e3bcc55b92b7174a26e461e976129fe2a348f897f721b63c5472d8f6f1dee4fe47e491949d2f595c28888292afa20b4315956d174a3b1c4d290c514f243ac5158e571fd22a047fa91f716aa50ec4178b911d2e2a34bba8f15269a2a548699175187a3bdc59f93cf2b1609a419f82d3281e5f5c1b883731c9626e472d955323562adc5cc93f9175a54246b98f049d2f20bc12485110c5655b431e8e97257e37541699541067e3c82763c9a5218a29e48758a2b1cae3fa454088292cae47dc60e8b55167e4cf454697751e2a4f3c763882d04d22f347fa8b55218a29e48758e571fd250ec59f90d521b656a45408a95181a20bc5c897d12b0e562c61e8ba513722adc72d8e6327f22e64a84957e9d8f20a4b2b882d04d255f499e95f50a1e18acab68737105e092419f82d32d565f5c6f986c11d8e39a47a596f7086e3be4858901d1e5a5eca763d677228a1bc49fb8ec6a32b303487192d5183a4652bfbcf15275d40060f69000a9b717f431e8614a35f303460e93ff21c6440c96a91af2d1233146648c1129b65fda670ca7929ca54146709349a47a5432abfd105220655fc6b9959b27fd46565cc91949cc7398c8d5558f8c564ada6cdca791376366ab2bd6571062209c416957d2b1e50fc8ff91251d4d563eb2b88312afa209c10e8f15105a563c24589bb14f220a451593491052563c1958bcd104e595c418862b0a364adc30c8309105a09a455b88a106ae5f5c72a5349ace22e944168ff516aa269486290eb156e3934bb090db1fd253fc5408c3d10623074606882f17223dac77b92c9167e2a349e78a952b164ebc87191ab17322eb46b98f0521d254249fc8e5b2ab23bbcad094db26914796417976b04920cfcb2192da9e0b307460690e3220643a4acd93ff1e0a43c460896971c9237ac5dc91e51775563e41688272cae563cabe9617105250fc413835727d2555aac7d657104e55f4b0b8829016a02dcaab5617905a595c41888272c2e563c4175617904e595c315851b016a02dc417883105a6585ca9f4d4b94f2352a72ac82d1fea2d544d290c514f250ec59f8e5521b643acb9994ff279e56a478a8a8d2cae20c422f89bb104e3074abe8c0d105e2e44124958b208a20b41b4937324e9411661e8ba5208a2e648d593af152a2a047269785215228ac52089d1139e046c20594a50f6a41b431b85670ae20e547fe87a91b7e52029b9d3731cd14d3641883692db2428441781572699352e78b90209b3739345408a951b364ebab2bd657105d34e6205811b105a0d5c134821d00aa34e40c781ef024a3d2c9b890531a964004996820b29461dd433b96071d56109c8f74d399ba234e49165331836e06d47c056578fea20b4413835704d2595c39b8c3d2afa4cc460e8c0d049211ac19f9679023646942058d8122ce52cc88c94a9072a53a46a082b7156e3e240db963f1a0a36bc5c8961f145a2e94a5f4f89823611ac1ca882706ae087402a90011f124fbc6e8820b02be0f4c99384272c5d59e619f87f5105a209c1ab82690e6e20a4b3c81b72ac658fc6825679867e20b441383572afa)) (q (ReplayFast.packedGroup 6 0x5f44418957d0c563a5c41782d32ac24e54a52850f212e56ec30c8e152a223bd478d87ff09fa35fc33a8fbea94b5f444188e972afa4e542418487172226948628a7921d65584b99943b105e3bcc3d98b3f21aa2adca7f92251dee2a3461e824905a60cfc82d97d7104e26ec10e8ba52a221cf4a528ef521264a2c5158d490d1a101c6cd8bcd2a462d1c72797e0aa2320bc169833f2fae4c2c91b95712516482c6e884331e954e564178ef310620b4c19f8ed108be4e54a8892eb19a209d48bc5561905e3bccac785150a263c6cab09462ab0326944dc97872f01393e78a8a8d14f2393c72d958119c15f46be8962f1d2e55f44178249226e20a484b8ed1067e1c54287933d026257d4ab190171e565e8475f8ecd1f363d646ed866f2616433c13a934105260a2cbd282b319a60b248de576daeda550c7f357d1983a58bc8fb8b3f1d2e55f460689a5218a29e4a1d90eb105e2e442358249067e5f4461e87370f6646c454697331e2a43545d287150cea1fd47608d8f201a37e490a92630fea1ecc39b882f08d6425c3c982770d16468c6c497b52c7e4d04681920b1ba23ec49915263905228b408d91a50816498c9ce8e57072a26e49eb920324022a041eb87871cb647c46a5946b2392554c9128a411c2a2d1cbe18ef72166438c8c28fc52a0a43a45cc8bad2b424ffc8788ab72b122f34b4f86c124ca43e466197a4a42b1fd43d98737105e0cfc1248d811052425c3c982770d16468c6c49214a3633a5c3d9882f067e0924b1791b10e2a19d426694530d2236f4357906b273d4a2e417833f049211ac7689667251635a2be8c82f067e0924768962f1d2e0ff413997d12c9a0a4c82e882929161cf48028dd519a2143c7b48715202e468c75f83f10fea19d43d983312b660a7c345917ea91709cc1fe882f067e0924235966729161b2c043871520c60c0c90b562fac5e486489b882ea4334864b1788271d2e498cabe4e7d9cfa4b6a931c7f5287e1cf4205811b105e498c768846b04924b6c1ca900d1c5251e41ec83d71bf20874ab8882f067e09242358fb12922340c3659330a8f31fdcab0965d2dd54866b178d81105d5836661960cac5f55f474b88292c5e18ac413882f08d60924768833f043a48641b388a5229e5ed48fe8395009e4b9c145811d20f6334ca3c5219905255f4b178e9724325e84413821d105e18ac717882f067e3b4412485fd0ff2563c90e930b2c7e35a494596dc9c5f04c4717882f08d6467419f8ed10492209c6b4940b02260f1c8fe8fdd26824cc4a484e2fa616103490e87451c5e385c7ac84cf097620a481d8f7d23a604748c85219905e0cfc124846b104e0ff41b0921904e6522cb338113043a0b44737901121e6013c67c562f905258bc683873d1d2e5e84a3190172c76209c3018ff3246e4c2cb498bcd187a307459f89a5218a29e4a1d90eb1456395c7f490d5156e53fc9128c0d0fea55847c0942f151a20bc5c892a51b360cfc9a08ef706ae36bc868562f8fea341c1b4873d2cba3a5c33a836d104e0dac808827307fa55f44178ed108d6092419f93f1200a57046ea804f1ed20f9c1f88e291b1e0874b178e6d23c259246fc8faf285e3d647474f698fea597428c86c10e123da4b8393fd2d764c046dc8da70df61bfc71a4d0790523a5c68387372f4248dc98594630c06405cb1d90a31f0220bc19f8fdc9a0f55f474b827307fa209c417846b04920cfc6b4948b2cce3f74089808705a239bc8319011009e341c1818cfd1e1e429c90b5479a8f20eec1d895e6a42b58fcb6e5643879a3742768c82f04923b4290cc361245d597630286c920593d5619f8e6f066933e667c830f1a05464623581312ac64644ac88f552cba486280dc50f0c7a406a675c6030c2d46c639b91b12ac2468a9a3c555234d41fe245836920fd4e7608d818f27395aa60c882072d51486e0a5921a9d2f3a5cabe882d08464d1c026882f226e20a4124963904d20cfc41395f11e4a38540988ceb20a15aae31e94d8a68f20bc74b957d04924d1c4188363067e5aacb21808724294d1e74b882f226e20a4124934708d655f4287833f2c865c4c04390631a1233f499e95f52ac639d2b89c82d04d2143c89b8829049211ac2118f55267a57d40989563242a453c029971302323e341ca847b08e60ecc20495d31bf948564168269049211ac211919d242a3744b89811300a64d42b89c82d2e263742b2ecccd2cba477a9a3c82f08d620b4abe882700aa092419f8357268e021c8318d0719fa08748125347aafa3a5c417882d104e09a421193472c2611ac6e883b92339595e2fe863d0c2958264d290c51cae3b84b048a2c9d2f3a5c41887f52cae143c55b882d23ca09a439b840b02363fd45aa89a5218a29e4a1d90eb105e2e446c0833f2e7a5dd4546973329fe434c8ba8ef7167e4174a7493cf187a562cbee882d1fea2e445aa8ab7134a431453c90eb2afa595c74b91e50a1e5dd4b9994ff167e4f3cac58269105e0cfc12494a9056a0adc82e8c3d2232102ca74943b21a645d477b973d08d6046c1ca8d8110621fd439b91f7183a3034989820b040e596c0b6974f2b2234e45168ba51ba226e49eb83d323e243bc8f791391a9e3d2abeed3ef036e558cb23963f145a5f7472b8b9915025f048d55775a9b620c28f2cb9114f226945158e57150243148758fe923ca) (ReplayFast.packedGroup 6 0x92422e92db29523a9415a82b7174a11c4abd9523230a42ac978950923ba43246a4576ba5b65daa949cf6b016e02d46708483090e0d5c13482d3067e4a4c23b91232ad255ccb1a8f5d08ae023c06795eb1d594ef641588270a1e4db2840c82b0f6a20bc169882d1d36420428a85130a363c6c70793bd1f4a3f3c2068edd0b22355c08e82492ae239c46ff93ab2a1610f49c053bda10258ec74d882f05a6561c13a937b21694e0696d93812779420674d882b105e4204ac38275287a20b433a882b105e3a6c840958704ee557c9da82d30e4a4efc6db93c90e9e49ca840c82d0f6a0b4c19f8f79036a37548408691099e4cbca758e912b6237fc1249119022e0444144826f064a54446e64e9b904e143c74d4cbd997a02d472857e39aa2354c3d986751eb25f8a707c5f31c1d3de631486172d9217cc2fa87391f9d3a6e413882d1d363de2894d5b12bd234d2735ce9b1eb14ffe8c293fe9d474b6c7518e6b2251590ea8494e4a7eb11741249523080e34849fa92b91dde590ca915333a66647328c3d3f71a455c7636a971ca53739a4092929b03d14d664d290c521524844a7f8d3129fa48945c88a8d2352530c65f9359230e552c96a8d5d25e23eb4b4b93d92efe511a9accb91174a562cad492d52986461caa58bad26b24bc495d9280a4d70cfc9355287af264a1a66cc74b24e5551622e954519b239acb7a9566aa8b33d489595449f531b6437597bc9aff1c946bf53ffa5aa4bc49ff52a9a5624aa460e8fa91da65f9a935c26925cd45fe6c7917ea7034164a514d338f6a1c946995193947e269485d97a710565ebc8c993809fdb2e448c35381947e269485d97a7151a4e04bd78fed1c3d4a069678d499a924a02864d7ab29713ba641385551dd14ac6a8a90f121ea37ac860936325625fa2a8dd6fd2a354a066069696a1db3cfcbb8958b1dee46149788dfb21da43d46f590c126c654549678bad29862cfcb7e53ffa7fe4a04bf34e61967e30344d290c51cc2432490894ff24d6587496a8b53105a2a3485d97af296e51948d4918525e25b0ca065697a5523ea4b4b96751bd548c65a99230a81b3034a0657e7a1ea4d8cbf350bf983a42faa06d2a91f525a5c72e9675acea4d8cbf48ed3183a46826e5d3cf23523eec5c894c3197e552c6e551879f76530c65f954b230d4dd65c894c2af6b06d430c97b5262653a4a02953ca5cb20a497293750e5e572a9bac82925ca4dd4a1954e39e8e538ca065555a02e3cacaaa96a0a17f438cbf490bf1cba532c79f8c30997f2e94a304dcba5aa43b46e55187a5aa4bc48c34ff9905629047fc4d49aa2a43c4b4b8deb2cea3cfc9b14ff9a34a55da8c3d3ff2502461c9b18ff89b975a5c9788e5d27fe4d8cb3a55d399920494ae94dc39b86372c6a454dba9b620c265dccbb197e3e9a974c34b04164ba2770d0c51dc25e9a861cc3721855fa661b97e89f9730dc7e55187986a461a9b1cc352fd1438e6098c20aee32d24bb854cb987a532ab4bcc3d2d2d43d661e90f4a17f30f485f55a9ab52438aa30d46121c53bde77b90e2a1c356a4870556fa8c24382a33d4672add5eaea338b9aa9cb53945cd5285a626185a6cdcd9b105d4d461219350a887510c94252b5a56a5eaa9b7cf3d26dd559eab38830a57b4af49b1507fa0fe20c2ac0d5812d155c6620c9718acbb59744184eb38fea3acabecd7d910615e06bc09472af1f0b4cbc7501ba036209a660ccbb19813a7e74f882aa56b42a495a4f17a152290485c92b51e2e20aa935d0d324d53c5e78b8fbd23e133861ab9534a3fb47f4ac354f78492102ca7b4fefabbe5a6c08a81d6a513145c9444f7fab1e3dfc7ec4df5897213046fa57398c56143c84b92bd2e714c6e98d868b1fdd3fb6a1a8fecad874b3c5d68b992d86519a7c9c6370c4a1862abdca5314aa55ec7c9517990621f7c3f6902aadc71e9cb7150d9a6d243626d0c7a11b415f86b7c8dd0aa9b45ccaa64fcd857200fcb904def904e190428788310e5a4c6c6f7976709a21c5434586910f423f3476693a1204d42de5d290b6a25f20a425e912e9c9f05b40b593ee9b431ebc67d53d59bc64f543fa8ef91b4157d610e95f5104d366e04081b320bd352674286fd0df53e867ac8fa0a51720c436387332d0d424eac2937b23f939c613a8e709f7f54448fe52e5905218c49724d7f8f4e3e928ddc23d23753b8e0268ee2a15342a4bd34ef5816e3dd4ab94f659eca3742a88d0591f2152962c687fd29831dfc3d9872523815df64158a412ef9557633b9064addf269441389b923ee396abfbca411056209c8fb9580af575eac8d297f6aefb4694bbe4e9790623a5c81651ff90621cb4816573bae7656ba91fd23f10615836663960ca4a304949285655acaa059c9f74f8784fe171c20f85c12c0e1daa74bc8e1205146ee16891ba9c3f387c54a557d9722511aae7c7371b1d5dde7469777202135ce392906ca88f4414a23554baa9635ca928c11524a1417ea6b905f2b9e41e28b4c8270e1a45a2b8cd315083e5c62b13c57f2c4d5f46be88831036a55f4be888311d2e3e1c450848723fd4fb634893ec9f0f3a5cabe97d110623e1c169882e9f0f20c422f8f8708ea47fe414937f23fe102c768943d2dde5574a60543d881620bc768824928793a5ebe88831036a3a5a9cac50f2b1d3a5ebe892971d2d55863d48fa49d2f))) (q (q (ReplayFast.packedGroup 6 0x3ac26e5cdcb28f6146431492b69abb3574798547b9b963514314851928f620a4add965f04d256e42f985f52606598c71d840d0f4620bc124845d05a60cfc9a0926b1e8a53a499992792fae544c8588dd10dda1bbc1b983711a0256c46f0882b262a1ec4bd89289278e19cc669855723963c9c3f786e099a7209c7538cd32bc956e6adc8dcaacbf372c28c86292cbe185aa16c249081650b294fc82f04924a7ca54547b9b963514314851928f656ec20594eb0be617d4981965f04d220bc124845d05a60cfcb9e912b22324b949fb81171a4249e49c3950b25b65ee43da8d2719da20ac6f28e9cacbf17d46e5882d2cbe1c246d8882b26fa3c6aa75d5b91b954b9620596b6ab77372cadd851925c94a7ebeb8e68ab7756ec3928dcb2dd220b494f85f30bea4c0cb7294eb2cc620ac70c875f2f625d546ea97a31b963514892840b241a3b7c753823f295550b6a169118a53f56e46e555bb9b9614649728827241b372c906882b08161c9491b95bb0be617d49819663105e1d7c124833f2eaa0a2cbd897a2ab7718a4add56b7ad6e4a7ab2fd7b12cbd372e3148dcb106217dc39b87f5105e58fc74696bd255e540c41356bd9b9620c42fb87370fea5974417833f2d7a4d74b1f8249246e409c91d8d03105a4b349a08fb1039a0e526e5c82f1b9638dc4138e890a2a144c28d8f1b1ed620b474c882f1b9638dc4138e890a363dac416917b2f62372c4178e37104e3a2428d8f6b105a45ec28985151e361ff43d9867508160cfc169824925c651546ad943f08ba4e9c6ed8dcd25de47f48d691372b5e360421e90592946046c1ca4e9990523a64a315455a8aa460c95e52e38f66144c9718f5929d53a266e58629256d47f6ac391fd1d12429c65e4dcb905e372c28788270a363dac41685130a2a3c6c3d98e0f22524b3433a9081043a117412482d3067e18a4ab08dcb225220bc28788270a363dac840850f104e50fc41685130a2a3c6c3d98e0f259a19d4b1d845d04920b4c19f86290c3a48dc3c995511a0a0a4c7ac90a7293e41a47d78125022e3a94219843d1cf93a96b689799036a3a92ab0c8291ffa518c7119561260e15f430e9237293e5544682829325ce429c83d91b520d235ec6ca86b71f5e374c6df8d211f5210cc21e8f989b9720bc22e82492252120c243908105a60cfc6e588291e565a942fa8e152aa2387c7d0882d04d24d3c7b580b5016e4b6cbf290b12fae5ddc30391f2aeef20b402a835704d218a478d977726c241b40958f191a1a41446928e689f433cac2fa85f31f425b2270fc82723ee26946e58a2b151a26e470f8829156e5eb48628e57242253fc89493b7212e5b229dbcb552b3a3cac2fa85f3276e3fd49b68a41105e5734169862928f636dc60e8483090e42045e68b3f269e46a46068fbb26b14d3e1348629105251ecae6824905a60cfc2c287a7269e5a049fb8393071e4cfcb65914508e20ae4ae997d71ba1372e8949081105e0b4c19f91251b9609a4b8095690c5253f41698cbb049209a419f840b05260a6415b83712a3a4464b6d805506ae0874b9e845d0906121ca3d96c51d4a4b0c23897932a764f94af594ad208604940af818cae0344a441390811b9620bc24184872d8b0cfc13491190492102c14986292db61574a74936d05a65a94a3d8e152fae4a7c94d911d2d8a11c4bc9815f2e01372e41791292102372c41687b3224a102c22e824905a60cfc31486172d4a51eca9796c90be617d4aa8873d0e4a1a449778d21265e4464a1183251f7d372e416882728a65b26314952f0e725b22a70ce692df154be3d986172a5e1e4aa7ec5f72c76185a894ca8d105e2adc4d290c52252338441389b923ee42a490894fd29fe53846068dcb105e44a419f82d322da338441395031a6a102c1348cf49b9728ac70f97ad262e20bcade88292b9a34d41b18c1d0e7a1174124833f05a645b499282691fea2f343148b3f1b96092419f8d032fe9372e6e58b550f6620a414f914505264fdc668840d207642d43cc857d29e55386417912919c2209c134950329c220bc8948ce1104e0cfc169908122da4494a819544a9c320a49a7833f0492538469a55458816092419f9544aabf30746a45129905e0b4c41687b32252561c13b955f08ba4bac3c95129905a20bc41394530f6644a434596a6a1032a3441782d3156e2f3431489a5218a20ac51f97a7242253f4a7f9081105228ac80490bb2f5e4c5c9de90dd181a1174abc848709063b14bca89bb2526526c39d873924424ca4ae5549badca526c348868b24423de2949c82d16aa3fd47b5959d0a3602d405b979f036a4b6c9498ea5183a2e9423893f52156531c7dd8fed28c230b461792d507b21e24901918525e25a5c9679643175955e6417882b210220a49de90dd08ba402451587b5134a5e9c51f82d3156e2f34ac38ce104ee09d4aaf882d2af2568c85a8db727924bac33a89bb016a2e946c78fd1214e2e446bb90191cc143763da87252f2e43747ce53bda10220ac4148ec5104d420641782d321024ef47b580b5016e5dac415882f21024ef4670953113763dac28d96a50c8618a491185f50be63e4cbcf81b52f2a02dc05a8483090e09a47fa8ab7134a4314bd3921129fe53f451f8a8d05a60cfc5e687251a6635cc3d28fcf167e28b43d096f316aa45d48c993cf23523eecab79293183a) (ReplayFast.packedGroup 6 0x87419f97d10e4a1ecc3fa965d2d7209dc348868b1eb253c47668dd9285e10348138d191b9a482c3a48db3047a40347c792df1a06070c88e91df07460eac89952df9e8e04c4b4c8dd103d20ea492856b9ad7220c2836c269105e102ca0257879b9620a4b77977126fe20bc23081b5287e4dec19f978710525bbc8368dcb2ee220bc33a87b308c206d4a1f937b2fa21c94205811b25b65b4496f5787905a3ffc134840b25b65e1a836cdcb105e118441481b52d325dc4b77821d20da5dc46e588292c763c5453c8a8d134a28b472b916b2dde2adc9d7882f08c206d4b4c82d3043a431487597332b6a50ec8698b3f244a0cfc5e697d10e4a1ecc5c897c3174a1fd433a8ef72e524ec4b468dcb2fa21c9453c89a52efa5db4722840b1376482cafb8e5aad1b4fe4a8d954b175a4bc4b468dcb2fa21c94bb8821d0f6619d4b94943f105e4dec8b99203009253046c78df90b16452c89197b72a6639fab46d2cf2d1a37ec7d88b53293941b64168ce12d1a10d47a5568d85a60cfc957826919c239a421f94a92e365a32b94c1b52e515bbe6e58f15134a431453c90eb2e662a345168e5722d656d4a1d90d3167e48944148bcd2dde554c6988b912f8641b46f7882d16aa3fd48d48cbf2986552c9788dfb2d5e511ca848ab727f15abe134882f067e0924205952129d25aba6f7d7711b9620a4836883114f22a344d28a2d1cae45ac78a96ef2aa62cfc86290eb2e6656d45c897c31a62209c28791f7137250ec8699225234a2f34be88def148242ccb7e951b197e552c9788dfb1ce2511c55b8d609ce35dc4418882f067e4ac4124846b1ce23b44205811b183a44fc846921b229e4d44bef8dd0a0db372c53c8a8d134a28b472b916b1e2a5bbcaa98b3f218a43acb9995b517225f0c698943b21a648945e6906d105a2d547fa8ab723524fe465f94c32a12552ca2392f11bf64a5c5d29466a0db372c0da8829105e1184b4c8a79151a26945168e5722d63c54b779553167e431487597332b6a2e44be18d31104e143c8fb89b92876434c912833f179a5f4439287b320da372c0da8829105e1184b4c82d314f22a344d28a2d1cae45ac78a96ef2aa62cfc86290eb2e6656d45c897c31a625dc4413850f23ee26e4a1d90d3244a469419f8bcd2fa21c9455b976d27f22904a9596fd2a36511c65f954b25e237ec5d291031f62441c5dc8bbb0dd61ba437293ad218e2d4c13487151dce143c6e597d12bd2102cbf1970f0d163b3430b506da8e219d438a8ab727f25bf4a8d8cbf2a964bc46fd9297288e54ac83684d11c8a19046af87a5261a51d4880979916a65ed48444fb19b9606d441784612d325dc4be88725217e0924205811b087e0e8489f8fb09abf209c38a8b6b1abe359c9d88d431fa9519e4178dcb105209a49bf8461036a0cfca338487087e102cbc35467979a20bc59f8dcb1e2a26948628a7921d65ccc5468a2d1cae45acada96ef2aa634c48d488292ee22adc9fc94671fea4404bd5954b25e209a416981b5104e47dc4dc91a5067e5f448b690bf218e29043208fcd08165a147e15787a9d25e1a7e1d4e92a795e1eb4c82490816046ca908293074240046e895ed87a647ba88fc2b9043a39a4a4891591bf21ffc3b74f49843a20b40da84772c263d2289fcdcb2fa252d401f913f223e5f14af693d2aa9b372cbe889a527ae5534bc355599b965f444d28e571dc255365168d3314815ca67a592510f025e62b45d18124e547566fd92979a924a5c60e4d61967e54aca8494b5145942fe79f9319250646cc85f577190565dc4bec8dcb2fa220acbb888310e4a41b43fa8d61036e1d748184d619b963c544d290c514f243acb998a8d2f4e45acada882b2fa25dc45c887250f6a20c4aed8d6113764754aa98f6f1c123fd459f8d312876434c9128ba52b525a2c417972920da103419f94e9179a20a4a028a2d147e2adc9fc96fd2986552c5d692f11bf65abc96794472a9a5564a1a8fc29ac3372c41597d10f6a5dc441895db10521c94704882f2e5241b42069405067e53a4320850f0c324c4c08d93eead17372c704882f2fa220ac3da977110625ca4392906d081a0cfca748bcd2bb620a4a028a3f134a28b485d8f15218a29e48759733151a5e9c8b595b52876434c59f92251fea209cb45850f0c82554c6988d611bde2e449538b55246646a487094c32a964bc46fd96af259e2e945d656af9b963d1c19f92b1183a5abc8df8e711ee95abe08d942d2d5e5952bb8c82b2ee2372c704882f0a325f44b3088290f6a5ca439294af280a4a1c0da84612dca0cfc378937f090e53a4a71953d10e24dbc9fb9118a50f372c41597d12ee220bcb3088291c121ed4b948725295e5b9434a8697250d40be385902ea50f4ba4a02851908c206d419f86f129d254f47a3820710e24f4c9b78ecd27ee4a1c76d5771972220bc169833f1b9638241348bcd08c206d478a89a5218a29e48759733151a5e9c8b595b52876434c59f922510563fd43da8a3f2fa21c94699906d105228b420687a50f425a6485d940529d248f455b953d1ba23d1c6cd950d275e4c4cbb896fd1ede3ac465f94c32a964bc48ee947b104e3dac05b851b1f2618643218ba52de62eb496794f905a6372c0da97d10e4a1fd421f843524ba4da46fc81210ed65f4c80854f9a9f2557aa3dc50f0c821862758d5bd19c2)) (q (ReplayFast.packedGroup 6 0x46945168dcb14f22a344d289b9104e47dc854916b1e2a5bbca8b954d2f02554c59f90c521d65cccada97d117225f0cb5787252e0a5c1cbec930314825ae4b69882d16aa531ca848ff51ca55abea8b96ef1062372cbe896af104e1444aaa50cd8e4a5c14b8390ccad5f372c78a89a5218a29e48759733151a26e441391f7215245acada943b21a65bbca8b954d2f02554c98b9771105228b48d296af2fb22cfc5c88a411a625f0cb6996fd2a3632fcaa58dfaad5f5dc441491a5145a372c53c8a8d134a26e441391f7215245ac78a96ef2a2e5534bc095532fa21c94b8297d92e0e2cfc5c88a4126065b4cb5c95092a3620b45aa91051fea5abc55b90b6aa2f372c78a89a5218a29e48759733151a26e441391f7215245acada96ef2fa22cfcaa697812aa634c4a8b8ff5249a57445aa91a91f762e9491292c12a122adc9fc5225aa2e3fd46e58a79151a26944dc882723ee42a48b58f152dde5534bc095532fa22cfc92695d116aa46a486290eb2e6656d46988fbb26ea50ec8699225197e37ec89292972a2e5bbc6e597d1104e29e44d28a8d137247dcaa69781224a4934ae88f151fea4e84515966114822adc5d289a51372209c8fb90a922d6554c59f8b5523524fe4a8494e5175a5fba9d0c82f2ee2372c84497d0a49b20a48928dcb2fa2545c41790892ee1394e5d292c0a1134dfc134833f08c206d4b4c8249023652a48008e692f2649441c59088a24b209ca3896ef105e372c28897d10e4a40e4360833f224a1e9cb31862b1ca61a547fe924d1d9a4e84a1b86391dd61bf429682d31be65ee2892cdcb105e20a4bb896ef104e545c38686c1067e1fd49bf826905a611840da824922564a7c7689125023652a409281ef1d464004bc992692b854dd69ba954aa5835394aa58bad25815fbe5d2882723ee26e44d28b91220642dca1a97ee9aff5c5460e55179b965bbc41687b32a2e5f42b77d7711b963c544d290c514f243acb998a8d2fa21c94a1d8bcd2dde1e9c6bf88311fb22e94bfb8ff504d201541ab94b516aa1e6cb9387b52c4a55645c88a4122d656d48699175167e4f3cac595a9156e4ebc8d494c32a962eb49788dfb2562372cbe88d7f17225fdc7fa8f15134a431453c90eb2e662a34418955922d656d4b778fd904d252d45aa8b3f279e562cbb8821d0e4a1e9c3cd805506ae5c9c78c82b9156e4ebc8d494c32a962e94a1d90d322ea56a45e692f11bf62eb499696af024a5f6a958ca2b21764ac46e58fd92ee25fdc02a83572fa25bbc6bf883104d252d43d387252e4e589478c82b91e8e1e6cb328c1d2c32465c77a90d9254a4cc2958d2b1288e4d2496757f79b9635fc41897d12dde52d44164fd99fb220b45d28ff5134a43146e58a7921d65ccca1d8f15151a26e441391f7215245acada90d322ea2d546bf97d12dde1e9c5e687251e7e2cfc9e7879b0f6a2e4452097f72b163bdcaa991a92986552c9788dfb26323c54abe9509156e4fe298cd6af263228ac87a8deb21822adc9b193f925065424863910327b24e1495391069fb335fc4188dcb2fa252d4b774d7f9b965f4439297712dde06d46bf8fd9105a09a402a83570f4e20bc7618f19056e0ad47b580b705a653547ff8ce126f60874699846125b64224bc9961b105e372c23097d10e4a5dc4b778d7f19c206d49bd8fd9105a3dac05b92db21121ffc124826900aa0d5c3d38ec31e32589410e94332d3a146c31586191e920b4c19f80d10a76151c2a096f71a463ea497f911eac37586cbf64ce1843a0b4c0da87a7296a20b4134805506ae3ffc67094d5086a5c9c8ac929b1e3135fe5d28d7f1b963c544d290c514f243acb998a8d2ab245acada943b21a65bbcbe88d332fee554c98b8bcd167e34c4a308dcb2dde5f443928fd8a8c320b45aa8ff5156e46a49fc8fbb28c25424a72954b25e255f48ea4d7f956e372c53c8a8d2ab245ac78a96ef2fa234ccbfb9553134a431487597332b6a2cfc69888271afe20b47fa8b5523523eeca1d90d3262e5dc4afa8725174a5184287972f286618ac13487f51c4628ac8fb89b9148220bc1698461036a0cfc5e693f92a125394aa592f12afa37ec91e96ef105e372c23081b52fa21e9c19f808703e2074c08e824907265a0291ed23d218e42fc1248483090e10d430b861925361f3c8a28d9127ee348c29c8d14a47b09a419f91a7247a155412191872d9535feb778dcb1afe5f42711cdcb2dde5f446998827105e11840da87a72ee21c94b4c862b1c46143c91b8ec30c323854416833f2c2233146668e4f2859584673496f9223a3744b08816328095bbe6e59771105220bc19f97d10e4a5bbc10e943f2f0e20c4a78882d04d21fd4a7081b71eea409cb1f8d19047a52a46818e69024a4cb43ae879aa9c35bbca78882d06ae5dc402a82691b9620a4bc38831287e0874417833f2fa21c94a7094f1105a3fd46e58f15134a431453c90eb2e662a345168e5722d656d459f8b55279e5dc441497871722562ca1d90d3244a2e94ad4882f2dde08748d2833f179a2adc9d791a92986552c5d692f11bf65abc967957d049254848b995092dee4f6ca8654e1a55e0cc47aa978f029604acb8d810f08de4004b4c906d29c23d9c0f78f4b24a23a7c6a681d31a8e353cb14972b05d2105499354e184d25384a4854f1aee2372c414978710625bbca1f882f26f6) (q (ReplayFast.packedGroup 6 0x372cbe88fc725fa5bbc7e388310fee3874a1a8dcb2fa21c944d290c514f243ac5e6882f2e063dc455b93911e8256ac2fe979723f259745208b9105ae1f843ef9559137639947f497612546087441694ff0c6a18fc7fa835700aa4abc8ba8ff31d1a20a4516970f26ca42ec6e48c1d2f5a5bcc79a8ff9174a43b27b8cfc710625bbc9c8882aae075c0c7e3cfc71c3a5bbc6e585191ee2117c0da93709f8f372c70e96ef2fa21c947e3882f05a6390495783572b0e146c05b80b529aa121cac78829022a45ec02a914b217a092420592db28ae5b441e9931b043647bc7558f190cee343a98dc82f05a63f1c72092af26365bbc28d958f105238748bd80551d3e404411e8dcb22961ff408a80b5016e5f44392840b25b65b448c0973aa17b3f1c4178dcb1c82561c70e96ef05a64abc28d958f105245ec8a58cc9199a447408a848706ae535419f97d10e4a42f4a288df90f02414caef824929514c6e6e58fc7105e5bbc1698e41255e146cac3958f105245ec8a5848706ae535423097d10e4a4c6c0da94411ee219dc7f79064a2f75bbc3fe8fc7105e0b4c72092af0a36561cac78829090e0d5ca6a8dcb08c25f44392882b22f61ed42ca863b036a5b94a5e8f7b1ee236747f78eac9c833f1c41788271c825bbc9ca88292f2e372c84497d0af2f143cb2b96ee9f8f3874b778dcb2fa21c944168e090f663f1c41795872f2e20a4a1f94f728a21e041248ed129cd53de6648cc529ed3f1e41688271f8e38746f096ef105a406c9c18b531b962cfc4d290c514f250ec875882723ee26e48548fe921aa436c2878bcd286a331451693d723e22adcbd690212b3a46a47dd8cbf2cae2e94ba68b91254e4a5a70ed6ef1c3a4b24a525547aa8e3c62a52ce1d2dde372cbe892fd294a5ba49638dcb105e20a4b77975d287e0cfc169927f1cd25be46e8840b280949fe043927f1b66537ab74cdcb1c3a5f4439296e910594b1eb77882b1c3a14646e597d10e4a4b1abd6d7cf2f593876a5296ef1b965f4470e88311b6220bc19f82d31efe563c41683571a0936c670e882f1b9620a46d896b710624224be8514b85a60cfc8a597c69b635adca528e1d106220bcac388292dde45ec6d8824323155ade6e58e1d106220a4be887252d6e20b28c5d6ef105618ec8c587b50b2a3cec3fe8dcb2fa21c943c994bd1ade3674a7a8f830ce6520a732c7b30ffa1c943cd87930d223d6473292bc9c3b5bbc6e597d10e4a3874b13862b0bfa185cafc963b23f13876b7787f7179a52946e597d10e4a26948628a7921d650ec4148a2d1cae3fa44178b91156e4e442fe94ff1c3a20ac520963f21765364a52882f067e372cbe887252dde1fdc2fe963f28924e44415975d10524dfc2438443087e5aac7b5969b067e52a411e901102564522b55cdcb2fa220b439296b710515366b2595ab2cba1f843ef821d29b25aac31f89bb244617f439297672dd61d6caf05223905a45d47fa805506ae4abc9b29223183a5c74b878dc91e6a4ad47fc8ba521d939962c98e64ad6f4c2cb5b52979ede46149788dfb29862eb496792969f8f372cbe887a72dde1c947e397391ab2339aa52d6ef104e4e54a52571d8ffa2eecb8e9202a94b5294b81c831104e5bbc27f8dcb2fa218f428794712b565c0c3ef970f267536c62438dcb26fe0cfc23081b51b615296414882f294a20b4169833f253d3906b7788270c7a13fc287970328e21ff46e597d10e4a20ac3da8e4128f653d4a228673275152964178dcb104e5bbc27f87fd2fa2529433a87152e9a0b4c19f86d91e4e5ef2a41d483275136c6b4d94a8addf5bbc6d896611b964334be856619b965f44b778db12cc229044d2932d145642ec8628a7921d65ccca1d8f15151a3b848b595b521a61e9cbb89517043a1c940da96111fea015428c95d10c562cfc5aa91751d864f3c5d2972f198a50d409281ef29a241449099553225e30748d492a71f7632fc9ba8ab72aaa5434a8494e525822eb46fd8d491c922e44881572f9b625bbc9e08dcb2ee2545cb0897d12ba21e9cb3182770e4a3b0cb978055036a20bc19f8f4906ae1bcc91a86f72c0e507c78c96532d5a447ab08cdcb2fa25bbc6d895d110594cb66e597d12dde36c48668dcb2fa25bbc6d896610f4e5dc4a8b821d105e1c940da84612d32574441696632e5e09dc761932d024a58426d8cdb1105a20bc6e59399106211840da88292ee2545c10e97d10e4a4dfc1ab82692eb6049408a8f4b265a4004b9497932ab95d6e6d8882d04d2545c1ab9771105250fc4178dcb26f60cfc02a9399106206d42309699043a5f443928e691e324c54a5496f9047a44746e88dcd2eb63af26d8d6ef1b965f443928db0a73320a4bb89517043a5bbc4178dcb2fa21c9436087f526624e6441680551ffe4c04b8297072fb211bc981924f2d320d5c6858125265a1e4a685c82d1cd209a46858f190cee4c543ba87490f393ffe4148dcb2dde1b04998882f08c25a649cc882d2a2e5dc419f826926fe3ffc169929b08e210dc21a971b1c9608f4a92529ba73220b413495172ee25bbc3609331043a20bc7a5929b20da5f82a92d4a92a4a40048f753999b965bbc36093310fea5dc4a8b821d105e5f4439287b30d1a1c249cc97c50cea3b3c19f840d2e225ae49ef82d32bba3d1c8bf82692415545e6e596ef2a2e5f4486697711052) (ReplayFast.packedGroup 6 0x496e418925b28d140b641886cf0c0a40b2936d26d105618ec2fe92a2a4db17f43fc937724da372c044846b0e6e58ec9af93a4ac774ddcb1d9285036a347a9bbd3771d3549b620f926d2cae209c02a85fd199a3324b119657104e01540448e1708c258eca034e17811249b4b2b88270bfa1fe470b967b08de1b048145623afa2588c235974309164bd44149593080a06ec8e290e6a5eb4bd410e8d16acf701542fe821d2cf618ec30a54078bfa0874b3d863b0c2959ee942967a9c2f49b436087f90bfa49b429185251c2e40b2936d657104e0d5c936851b280e09fc77d848b247e17f4b2b8827280e0d5c936851b04fe3bec245945d0d963e0291fd7d1254a48faa03d6571b9649b428d882706ae501ca9486cb1e8149b6b2b882706ae49b46e580ad280e54a43658f40a4db595c413926d06ae09fc20f80550bfa1fe488b85fd22825f4491f92a52a5a3cacb278d17105250640c78405208d445e936827f06ae02b488b93dd254a3d54b1f8e9702161cf491756578a1e595ab51c40d0f4e5a8c8264e83967e3fd474190daaf5b39344158a3f20125eb287ad3130c3943c6a8a90f121ea43046f5511b905e090488d5161821e4584062504d90520a347348115209a42940ec57d19d365f428d9d1b305a620ba8d9d1b31b96552441596ed2dfe4f34936882ea79b20bc16996ed279a58ecaa4882b1bea3a6cbe88dcb240a1014b7f8ddd0e4e1ed40da87f51c1209cc19f937b29d24b5ca9e80b726264f4c7a98ceb0c0a3b347198cfb0ce63364ae256ed9d365f449e687272a9220ac0da87f52dda3824848971f26fe54d4417537f9d364dfc6e584051bbe58ec139882f22d25b3c19f82d326f6580496b94e9040e02dc6e88f5325325e4ca549721047a057ca1297d4ae3f3a6cbe88dcb10523c9492097a1104e5c7c936882e9a773a6cbe89143105218ac69d53cda79a0b4c41756efa2d242429e6cdcb20ff117c83f55499b9609cc74d97d1105e0cfc16984612a924f3439396ef24da4c746e5882f24da3a6cbe8872708c20b4c19f8273201a57443c0882922221014a1f920b24fe49446e8531d905a0d5c96b805524ea02dc05a8f531c66571c414821d0c563cac3d3931d28e2403c7538ddb047a3b3468190e52ea55bbe9e6882f05a60cfc6e582732dde20b47838dcb04e620bc19f82d3279a5bbc413882d105e552474d846105a60cfc6e58273036a51c44149111080a5a646cd920b2b263742783c3371e0e3834416882f05a60cfc6e582732d063a6c413882d1b96107c41784612bea3c946cb814f25d2571cb20819502d24daa6cbcf250c5620b474d882f08c25f446e583fd04924fc46cb92e7053a3bfab41c829080a5a0cae3536b82ca4daa77fd5d9240d51c674d97d120721b04a38882f05a60cfc79590172f424f0489a947f0f5a092482d96911dfe3c4cba356ef9d365f44393882f2a9211846e5900d0f0206d4b77882922221014b4c925124163742872d5d91cd14f3641782d3279a372ab20ce9b105e11846e596411e3e366c87256839d3620bc23081b52d324ba46e591111b363d4cac980392d365a0c6e855499b96146c28c95489d3720bc74d851b1a8a372c19f95c910621fd483a963d104e40cc1fe836104924d0c24484850a2614542fb8e8b2f0658fc8188dab1a064f847e9909d1d4204741d683a522de355c4158049043606748285343ac7a209cae49342ac7b143c74d5075a0ea372cae488310fea3a6c28d82732c7a20b428985150bee3a2c9468dab27464d7cbc192a51cf6429c41597b12cce58f43d9882caccf40cc124833f1a06372c1fe82732c7a20b433a90692cce4fc41f783e52bca3e42946ce9b2b9220c42fb8d451b96146c73682d71f0140ceae488310fea3a6c28d8d451b9640cc9469338a0eb3a6c2878826ab933a6c28d8d451b96122caa453439a8a0cfc41885f71b9609cca2482d71f013a6e74d88310bee18a430b4e9b905e372c6a2963d24da3a6cb1e882d1b96351413982d309160cfc9a1926d104e19d43d995c920ea4f342fb9550ab9318a4b1e882d28a61a2cae44d45905e3514856848b1b9542b68569597106142b6acb8dcb215a4f32aa8c6292aa2186ab1ec82f2c7a372c74693b305a6490ab1ec82f1056372c746848b2c7a0da4b6c8d350bee45029d9d3b3105d379e6e5826b0e124ff46f384cf2ef20aecad653b39b9614643148e8d276606d477955359b9658f49369535214e3ba28b4c8270c8245a2b7fc8270a1e5bfa69dc829212249cc2ea86731a755f5616997d49d1b20c47469503104d35766b18d5c9d1b20bc41885f70c521fd439b8d4526be3a3495751559052082402091549e7f4e9441782d71e7e20c42fb8f809e7f20bc16993a4a7ff58749ff55758b7616dc3b95243a48649b4aba5363a98e3fd4a615615880e5852860d0c126c63cfcbf4559f905e39bcacf54b9974a45cca5c57adab1a5eb29baca2b244e20a48c2937517722eec95d91a90dd6469cba44d2b9b9604c41da8d2aa07f20a425e903ea27b49446e850c38f66430a7accf592279430e89e97a11eb1399e12490051ccd438e87190f121863f2c6f54e5da1e2397279fcf3f2341397687190c31cba3f2e8608fcb18623cfc88455939b9620a40a795c72b26422a79fcf3f18195bbe3d394591e55372e6e597d12dde1c9491b56efadde))))) (q (q (q (ReplayFast.packedGroup 6 0x20c2715ce2b10614f569ea8830ab9f573c4184ceb99d620c28d1d1a310615a86b508830aecf5d9c4184d9f8fea20c2801d00310615e86bd08830a48349044185391a72220c27cdcf9b10614c269848830a96b52d44184e7b9cf620c2ae2d5c510615baeb758830aa3f547c41855dbabb620c2b73d6e7106140e681c88309b5736ac4184db59b6a20c2af4d5e91061494e9298830a01b403441852d1a5a220c28f3d1e710613b3e7678830a13f427c4185459a8b220c2a27d44f10614ace9598830a54b4a944185017a02e20c2889d11310614c3e9878830a4ef49dc41851cfa02e20c275fcebf10613ad675a8830a5f31d0c418570b8d8e20c27dcc73f10613ed63e58830a3a3181441855978e4e20c27f2c72d106143d63f0883099ff1d0441854098e8a20c28aac6031061456e671827307fa3f841a38f3f105208248ad915500fe06cca0450fd836250e2735c82b1cd61a2c30290fcac4b20b4413827706ae589283fd07f2802372a937cdcb24de374467f93051c2a43d283fd4012365466e79f8e9aac4b589477e55378fea1efca9b5765836e06d4ba14e01a3f638043704ecd9d9a20c2b16c1b12c593f9e3018fe69c13382479f97651c1206dc8cd882eaecb5d94415907f1fca209a83fd07f1df209cc70480ad2b2e20c42458209105e0d0c16991d108c202247da8fb92e164be27dcc153006a3ee48e75597ab2e20bc70482090112413a83fce0920fe20c46cf820924f647ac7b0527b9c1241fc4188d9f0bee08240db9765105649ec8c4882d104e1904290870d1f0a407c7668405068e01046ed8f4d01064f8c07d91609b3f5d94415927b104e19042908614a4f7382493d832127494d5608d9354a4f741fc41886c104e638243fa927b105a367cb2381b72b3e385ca03559fa4b6567aa03ce090bee08240db940719c658c2babc7252ead41fe83f848b1d6541fe83f82d3105d41febb2882b20fe382479f96b2a0ff209c3868f8520fe1c34bb2882b0d821b5c7f286731d995ace0568209105e5acc1a19768ad6720bc1a196b2acfb59f4b03515d9c1220c4ba186c125a23b348ae8feaaecb382408d97649cef39dc4184e099d365f441398405236620c439387f50d8238240a785192e865c1c8169687105e06dc237833f2d324bf420f91c5083e053c360840525a24ff4766940329d2457488e8dd12952049415082bb21325a3c78f51c5a38a107c13983572d6249d402a821d057259b28e2d40329d2374488e91c5024a5cd49148826ae6b3f5c70a8618a5fb5f448d988310e4e1fd4360968708de20bc74d9743036e4bf4b4c833f205a5c1c28c8e09029e1014139882d25a24ff476697351bb64574672828b007240bcbe891b3105e0cfc2028273106220b4360974325a23b348ae828b00721c9c3fa902d2e0e4ff433a87091cde1ecca36917ea05f482c817882f067e0a2c9fb8ce5241637448e28de11c5940be6e88827024a087476793eaad1f5a3c4134e099d363824be891b3105e40bc8dd946d2e8606dc41887f50d821c9c815846f067e1014139940329d23d1ca6b808122a2373487f96cca05f5f448d9882f1d365d0c0db88310fea1b04393902b08de5a643f0833f0c0a180c28c882b205e382420282731b423554339940329d258048dc92731e8e41da6d0d7d1236620bc74d9743036e20c43fa86c10e4e40ac2379699067e38241398da1262658026d0d1b310625f44ba18ecd1d3620ac30287f50d821c9c81587e108de20bc19f91790c0606dc28c8e09080a09cc6d091b310623a6c704910f04e620bc98a8d531aa214644158de72d9a0d5c378902f2fa21c9c3fa86190c6e457c9398677206a3f6c99792389b43186431b8da12d3235b4a0194e92c02553c9ad4da18df6368474251b3891646ca98ace9b1c1220ac13997d1262a106481785192f7e122c185832107d20f9439288312e8635e46f697072e3220bc3fa81b70c0a424476696ef1bbe4dec6f986191e8618dc8ab8dd5080a4fdc7a6951d2849455e8ab8d850b7e35c2bdfc82b1d36382420c82732fa246cc41897430e4e1fd4360882f036e5c64815833f08de5a646bc90911bda37ccbe891b310625d0c766882b0c0a1b043fa872720561f848bc86030a3240bc30c86371e865efc37e8da110795efe41897d10d821fd4393902b0fc245e441586fb1b423a126b8d15f0ee55096a128dcc9be74c4cb004f438de235b46c24ded9d36382420c97d1105e5d0c0db88310d821fd4393902b08de5a643f0833f1bda18143018519105640bc20e840504e6355433994e92c02538c8dc927320ef4c4ca6b90771e8637cc6b84d799d36382420c97d1105e5d0c0db88310d821fd4393902b08de5a6419f8ded0a321074415840504e653a4b0094e32626535c6f98d792f7e1bc4a34867323725712a34c6050c063b3425c9156addf1464be896ff2ddd5b36413882b1d36382413997d12d9a122c195830b063220c4ba192a5105e06dca34846f2d3258049899228ad9b3a6c704882b04e65f448d988312d9a1b044179469067e11bcb4c9601262648a2bb2c0412eca3cfc1048405029e05ec88e91e9036a5b344185407aeca5f4270bc737225959f620f967cac471f7c4184cc98d8220c273bc6c128d15896b128e76999b375496892f8acaf3a6c7044ee39dc63742babc7a72ead58ee41887f92c95) (ReplayFast.packedGroup 6 0x290478b8ee122d62a3483f882b043a372c75497cd2fa227444e78567228609ccb3e95971d0e3a5c8fc93e720fe5f44acb91f91d52164c30492210c294f9e3b7841b02624f9c83f8dcb04e6032406692a4a7cf4f9c41490952bf9418e74d8a79134a47dc78b91f11e4a28b2693cd2720c5568e13b826b2b4557b6af6969a9a4f349c1d057adaf5a20a2b07d2212c1d558eab197f89ae742ecbe74f2f974a3cbaad4c521221d569e41481152b4d3cbe79795a89def2e445d28ef6a6ef4ddc4178dcb068635cc23594011ec220b412491db022658b46a082772bd135066a092e1261535066a08394a3b720bc6e594011ec220b48ed929125c24c2a7b0d4011ec23cfc6e593a50d8a20bc97c93312e814be697c8f611b9620bc1a6846b0112502488797170df25ecc94854099ec250247b08dcb105e413c97c93a508d6372c79f910f06460c4c37c90032f663f84937504f9ec2372c18e93a4a5f34be47b0cdcb274a20bc5d28f6105a635cc2358dcb179a30348278a2b244e20a45c88b3f1e7e338c7fa8a7921d64b847c08f41036e45548e88a8d2e665d049e194631e2a2d5455b8e8329fe58749e792d52b16461497892a9259e2eb4a6191a9275e45acb029613270a30747d693feac27489cbb18e4d026226e410e96132921446e41782d1223535ce6e594011ae64bb49d24d73a09e50046b9882b1b9620bc9bb8089296a0d348ff8bcd10525a8413b8ab7105a3fd45aa8e83167e29e47038a411fca28ac5c8927b151a5ccc78a94ff279e562c66f80b3015a26e4726958d22d64ebc8d48cbf2986552c9788dfb288e11ac4175447ae2e511c8789741274a09248ed91fb183a0c44b168d092e29511e5c894472a1254349ec94352971337e417846b19be52d441693772802413c4178dcb10525a8413b927d1a3e35cc41593772802413c6e5882f296a47fc7f2927b19be49f44168ff517222cfc5aa8ab71c0e5ccca7f93cf2b162a3453c8a411e2a2e949ba8e831dee2f349788dfb10525a8413b87a72e4e28ac989820f250a186470a9547209e20a4a008cdf1ae620ac9bb8dcb105e52d47f2927d105a5a843d3972700a65894a008cdf1b964a148278829105e02241a693130c3258847da90f52d4237547668d992bb637047f291351e223ff4b48824920c558867f29620ac4b5d04b125547aa8e45cc416835700aa15042a3969d1b6945ce4dc8e4d22d64ebc8d494c3175a45cc1aa83511e7a372cb658243210658547214f3d9e7a0ae4bc84f3d9b964ddc7a38f3d0226476a8b9cbcd26ee372c7f892772be645cc93392cf199635fc87852679b963d1cb165547905a4ddc413954706ae499c7f84d1f9a3e331c9c44d1f905a4ddc0448d1f19ee5072af9c82d057257ca93ed04f2ac620a266fd40120063e02b8bc1b12e2d47fe41496a1221e1bd48018e8723fd4e26044846b27120e4c66f5547905a09a4413835700aa551aa04c521221d52d6a00904f296a20a26b9d04f10521e9c6b952f9a5f2502493e910eae1b47bc232969aa09f3cfc4178dcb0412022482756cb9b960d3412196cb2e1a5d9c41656b5905e090cb5a96f8adab0f741f694e8ae2f5c5c7ba513ba276476a887d2e1221e20b4b6a97d11992466cb23970519fe3a1c0db9303225a56fc4179309068620a413492552cee3d1406196f0adab20bc970910f105a33248cd96472e0a33fcb6a81b726063654b828cff2606591c0db919b25c2443c4168cc3067e50c46628cc3221e20b47348cc92e0a33fc9818dc725c245e481c82692eae4334a3f95ef10561ec441e804d1de20d5c89a8826a86309a44148e091b9650c410496a30f2936566ca8e092dca0d0c6e556e588de33247048dcb2dca50c492d882b20be44c47374d9599925c1467f93031b8e4b848bc96d5207220a431587a728fe57bc3d8883d2eaa36549e05755a07a5d4c3b09754a4ab09acbe89255069a510c7fd510fa21e457479f96632c8e06dc66490971e7e591c8ae9663036e4c1479f964722ba598c7a395d1105247440db8cc92dce3e6c4178d9f017e560a982c827043a4c1284bc82b212e3c2cb18846f2da9443e346915d0e12332437d910f048a19d47438e00a12f457479f96472cc606dc66490971c2a1864989963108de5b5284bcf3f2c8e4574b3181b7260b209c056882f274a5d0418993051ba157463468e092bd1598e6719662a2bb372cbe8915d2ba220a2b73d6e7212e20bc346870919921bec88780891aa64a1406197a11d9a3e6c33797b3261e3a4c18e94969aa745d46a980372855354e41780890d1a1c2466486fb221e031419193a4adcf5744be85663a802598c01e882d2dce59344175663905a372cbe896572ba244427a2cf452cc547062c5877f0e4a47026a8d4011aa2354cb75882b0a3e09cc417833f1e4a20a420287152fc550ae79f882f011250ac8ed4ee3905a09ac7714dc79b8e37246e14d599ab2356c7238830ac033cfcb005547aa8e20b2848d0912fa1430ebe890c3106134ae695882aa55341fc9544f3989163ce44184fe79fce20c2878d07f21e15006a0091b2a4f749ecb254cff99fe5c1a7dccfb91e394d8e9b19230a36746cc6e551758a1e558abb0d76122e95eb651597ac9ec30b849764e0794824ddc53c8e069e7f3cfc74d51eb9d3629e44d290c521d549b69368830aa6f54dc418527b8ff2)) (q (ReplayFast.packedGroup 6 0x1d743b1876527ee3564a508ecd285e449c83f9016a24f5a0489393d31a06482c08d966b19b53eaebe895971d0e4a2c7669026a11f5f4441791431056565c7438dcb211e3eac135841f2b52592419f90cb16aa38a4ae7900d1c2233ac8e495e305460cdcbc7935f0e925162865d143105e372c7d5826b10560cfc20f90cb029e3b44b3f9396a1972adc7d5882f1d3656a47fa8a7923d6432ca6d973320c63c54ada90d323ee450c5208a8d1b9609acb2495812aa64c5cace8f2f21762f349788dfb174a26e48478c1d134a20a451592cf17722eec37382ff20fa4ebca8a8e5d167e431a967c8292fa21e9c74d91751b96536c8a1862b14563eac41795a9174a2e448318f1523ee290453c8a8d04d65924ac09553156e4fe49b18bad1fea47ac86597332b6a434c98b959d1e5e42ec5e692f11bf626e419f850f211e3074acb89a5259e54541fe824908d639749359681220e04743b291032b225e3cb9893471a4542ee74d91eb29b65ccc8318f152b6a47dc8a18a4114f22a344178dcb1f5609acad496492b02554c5c88f6f2a964d8c55b93f8a75f2e4474d94db1e2a418c9d78a79134a450c52090bb2a1a4d8c54691f72e62441459f90b69f5720b428797d1211e565c80687811f5620a48e790c29f57372c202882f067e09cc8a1882b08d6046c7d5912b1da257fa847d1431056372c847882d04e6470c675d1431056372c0a788290c56430c2878ceaa11f450c41594db0262372c20d882f1d3609ac28795a9211e46ec6ae956b239e430c8ba95f52b8e5b840ab815507c65704737931f01024e3c6788e0d1ebe0ea41df946f2ac63b946f4883aadc35b846e555c7ab525f444178dcb228620ac8dd94db2ad657d4ae387a722ea18ac19f826b2c92143c098841b1c4e39b499a95c12bf64bb470d8fd719ba4d5c9ea8fdb225e047499b8e04ab8f372c135882f228620aca6d814f2b8e51b46958e272bf555ae8a18dcb04d620acab588289abb143c9898d5d1c2a18626aed3132fa220bc6e59143105646ec19f95a904d6592428794db0262106c6ae882f1b96450c41591bb04d656a4b24813108363354287931319d6372ca6d91431056423c417833f2b5209ac09881b301020b549c78cf11c1a0efc23983b52dee51bc73a8f6d1a3a07c40e3882920f2430c1218ee299ab5704afd8cd51fae32e4a3691d71a5234b42008e3f017535767138e6d266a5704afd92ed1c363f5c66e946d03624d5c9ea8fdb105204746ae87a7266e40fc6e95649a286372c8078cc1998259228a1c641228606dc95151439b963c94414882f067e450c41684050c82143cad1861926265b3ca7496011e8e59428a1c6410a1e3a1cbe887c12382450ca8f8f772e9613f4acb86751cf6373c74397d10f8247048a1951f1eee3b24acb9091289e19d43b584d12a6e190428784b91aa218642dc94450d6a41ba6e7cebf1b9e46e49305143a2864b64320850f2286155cba584fd2dfe3c944148dcb28da1f0426887150cea20bcad18e6b2dfe1f044178dcb0d7235ecad680391bc6582c6e74e6ba0d239ac2878fe69cd7373c6f190ff82a643fa6f1cddb26f637328a1ce872fa21f048e08ec90cea565c8a18dd30eee16446f196571cd61a6c6d295c51aa2468a735cde30cea3a1c3e097d12b2e3b248a187770b2239ac9e84de39d0e5f443e091c11d92374c6f18dcb1e4a44447a3882f0c82143c30c8829029e4c4cad396511ba156a683f95a89d0f41fc743510fa0fe443a862d07f221d39ae83f8e6b1061403683f900c9cef41fc73b4fe7a0fe3f9aa9bd07f2a6d356683f8d58a18741fc8614f59a0fe3d644184e5da0fe3972871d07f21c545e683f9178a7ab41fc9ea528ba0fe4a2a7c0d07f1f01573e83f95ce9d2f41fc74b4ceba0fe33aab2ed07f2cb9468e83f91a2a37341fc8dc51f9a0fe47e2920d07f24814e4683f93909cf741fc73d55c5a0fe5712ba1d07f2e8533fe83f8cfeaa3f41fca8f4daba0fe36aa929d07f24a558ce83f9632a5a341fc968563ba0fe58ea7dcd07f1f71479e83f91e6a04f41fc8135687a0fe5a1a767d07f1d9d427e83f909ea8b341fca2c544fa0fe513a959d07f256550be83f942ea54b41fc9525417a0fe505a9c6d07f27194d7e83f935ea22741fc889525fa0fe497c4185277a0fe49da976d07f25d9473e83f91ce9d7f41fc75f4eb5a0fe3ad2766d07f1d995c2e83f970a999341fc6644ea9a0fe3aa28e8d07f23a1588e83f9622ab2f41fcacb50f5a0fe43d28aad07f22a9521683f9484ab47568c6e554db8a1e41fca6d5063a0c626ec74d8a79134a431478b8a2d2c1241fc4dd91f515195826b04916a9e2f3c5c74d8a79134a395c8b590a9105629048d28d72ac135824bb14f17a0fe418c4dd8e9b14f226945158e5722d647d45465063a0fe3a6c53c97d11b96269483188271e2e20bc8f889d1139e4ae477797cd0ace450c955907f23e25f34be889d120c6209c4e7856722863c5c6e582731d3629e4acb8e87215245acbb98e4d2cfa28b493992412fd54aae4148a2b255640248b597cf151a56342ca8a3f1e1a20b4b58926d1ba15fae83f8827287e372ca3690c32fd542a683f8a8d1d5254b28f8d07f1e2e3a6c53c89a523e242a4516916b151a18ac95950939b96054c0a89093105d3c3683f97d12b2e3a1c7864f17a0c6209c74d8a79134a) (ReplayFast.packedGroup 6 0x9cc74b9143104e20bc19f94492d8e1f047d59027036e455476692212376372c4179143104e3aa49bd8fab1baa4bec242921f1d2e0cfc13981311c2a1014b5a94e3229a59cca994e15afa220a431590b90b7a5d4a8ddd657237655a4a3696e31051409ebe895971d0e372c1399143104e20bcb63975f0f82470433a8fab204e4a8c87a8e150c6e36ac85383572cae04c42e085bd0b8a3c3483487810e921d4c7768f9f0d6e37dc6ef96f92c1a44f26d5cdcb04e63a5c8a18827105e0cfca2497d12b2e3a1c6d5937b1f56341419a86171e5602dc989882925f61014a36901126a246ec11e96571a0644447b24ea99d5254b2b63d6c71d5218ec95156c7905e372c7d5882d2376450c413835708325b1cb1c8e97067e09ccbe895971d0e4dec7a390132286209c6e58fab2d8e58e474d8f47243e20bc19f8e9704e620b41ab8d0523761064be88cb928da04bc0d8882924ba59cc31583a908e640d481b93eb056a0ce495784852f3e39dc9f9949108de414a809d56920264e340db96729d2f20bc7d58dcb2286209cbe895971d0e4bb416a82d12d0e11bc74b87c1105e481cb2b90ff10525f4492096e29d2f20b4b1c96c708320d5c87f88290c563a5cb1d81b71e8e59cc809925f0a32443a92fcdcb04e620b48a188271f565b1cb1c8e9b1e8e487c1ab8419197204bc92f83a9077e11cc81a903727d63bec24291ef0432414ca485673a286209c1df9672a0a7042c8298d2903ad4fae8a1882701a6033c9f556e3afa2565c743965d1eb143fe7d58dcb21fe51b47375207905e3eac8a18827240e50fcb71812b1cdd5b8e6e5882f05a20b548a18827287e4bec8a652079b9620bc16a82d12b823eac3e086752fa2565c74392ed2d0e450c4138829240a18acb1187770b72481c9fb93932dc64d5ab11c8291d0e5f443e091c10cea43d4b1187490ea636b4a44903c9f573eac41786752fa2505c7439143104e4decacb92730f02494c73d96331d7e3754a22860f0b6e399cba954459f5619d4be88e87105e39ecb19970b1d7e133c9108dcb04e60cfcbaf959724e6186485c944510521c0c20293ecac673eac33a97d1282e3a1cacb92732d0e1d24a2c54179d0e5f44acb8fab0cea49cc73d94172c661d24348939a9f573eac4179143104e20b41ab97d12b2e5e3c4168fab2e8606dc74d8ed1105e11ac1248dcb07fa0cfc1399143104e5f44acb8e870eaa1d943ae92730ce63b346ea9681200a3824849973d2d3256141fb94392daa3742bc7ce772f1e4c92ba1c82f2286209c1ab97d12e864c949768f809f5720bc8a18827105a0d5c6e582732fa2565c7438fab21fe40040db8e9726be409c95280b51eea08f480287552d1540064168e9b1b963eac87f9143104e10142448485105e0cfc139937b049211ac08d8e67200257b41494e679cce372a7dccfb92bf943fe8a1882721fe372a7d5d7d12b2e3a1c414862b24823eac7c386172aea20a431597d124822e445aa9501228626ecb3e8e9b14f22adcbd6936314564acc5469009147e565c743965d240a34ec78a89a51aca358c7d9973123d65e9c7f494ff1ede531c4168ff51ca65d84ace8fbb2a9637ec7d58f870c2e190c31b9105183a3614be88e870eaa4a2a6c2cecd097636148af8b3f179a43dc85b9282aaeb49cc3398ecd2aea5d4a941d28321c53e1e91086131f713eaebe892412b2e3a1c85c851524423eac339875524e559f68a18827105a0d5c6e582732fa2565c743967d1f0e5ac420f80552be63bc493987812b7a382c6e58489090a450c4138055083e20bc74d92a3043a06dc928966d2d525c32705c829217214543aa8faaab7b20bc8a1882706ae372c1398e9b2b7a42e441484051c1250fc7058efb264a39bcb428d13021e4fba85cc62b0c315406be895010efa1dfc7d99143104e20b41ab8dcb04e626ec74d8a792b2e3a1c4d28ab721723a6c53c914313762694be895010efa1dfc7d98ab7201220a478a91a527f251cc9c88a8ca17342e451f8f872d62107caf9941327f242a48a1882700aa372c20f882f13763a6c53c89a50c56186428d95bd1e72087454696711cb659b451550a9945a42a472d50b9956e450c4dd8e9b14f25f44acb89a5217255dc8fc950caa0320b46e58273228626ec4138e9b14f25f44acb8e87134a49cc33b866d0ce659f451f8ab72a0255dca1a938b1bbe3c5473493f926ce51cca4a8fe2aa0319b433b882d1b9609cc8a188272fa2565ca805577956e450c4dd8e9b14f25f444d290b92aee543451691131d5218ecb075501aa023ecc159971926cd3eee7dd8ef6a1ef450c4dd8e9b14f2269487b53ed8f664fb28a1d1431056372c850908f105e11ac12483fd04e60cfc768850f28a6053c0ab83ef2b8220a47379249226618ac97395f11a06348c33b85570a7214d475a97f11e4d514e84797d12b2e3a1c6e5965d0a1e20bc19f827308d609241fe914307d6514c6e5908f07e25f44417833f04e63a6c235824907fa450c41595ff22ea1e9cafa92472c9a4fc4a748e4f2d0204741d095911a3639a2affcdcb211e0fac1f88ed1105e0cfc139914310564284235824907fa20a4888811b2bfe20a46e5908f07d620bc19f827308d609241fe91431056014c6678039236e063cb22831f29dd57feaff8e6f1bb655946818dd1223a59ac82391e6a8a720b4a298fab2c9a))) (q (q (ReplayFast.packedGroup 4 0xc7c7a79258a87f5b1c4159143104e50fc6e5910f07ea0fc41f58489090a20bc19f937b043a5c6cb358fb71b9a39bc11e953320b634dc6e8924505f641549a28df907823b5c416907f1c55443e8878dcb2286209cb63882b105e0cfc1398829080a3824a1f94491cde33041bc9410998320a46e582731c12330441687b32286209cbe895971d0e20bc19f944925da5a1ca27874928b23e02887cdcb2286209c139882f067e443ca2492ed1f0218ac9c6882d23a345548e897d10f663d62887c519221d4e366e59143104e5b1c415882f067e09ccbe895971d0e0d5c20f805526f608746608e09271a39dcbb2846f1992376c168823d1d9a340c66697532be65764a9d4cc999925b1c4159143104e08746e5882f26f6403c1ab8ea7202257048058ecf2f193306b638dcb2286209c807882f04e63302b63d6c72fa2565c7438dcb2cba5d7c7d58cc91c12146473b8cff25a24ff48bc882921ea427c6e3862b0eb23b54baa4fab905e450c413937b1f56372c74397d1204e376cb85928b2cae372c1398e972286209c417833f2d8e376c6ad87c11f5655a4a3696e31051595eb2b8131238250fc97d914ca383595cb638e872fa21f048e086751d2e20bc19f8dcb04e6565c41492050c56588c3bb85c10b8642e468290a720d246346d450279b96) (ReplayFast.packedGroup 3 0x14477e80bd20ad3c068628dcb104e02b478097a906ae4434414937704fe5264b268efd2412014477c8091200a3a1c4178343011211aca2e82d11fe257549768f751bb2044c7dc948524ee58b46e881db2ede41cc123948f1ea20f6c693564d9b964ddc05e964d105d443679f882f26ab4d546e5573f9b960ff4417973f221944ee89d8dcaa21b44346e550c58a324312917c11306da48ba6e5cdcb2286209cb63882b2fa2565c743910f2cba20bc19f827307c250fc414862b0f4e4decbc687b31eb247446ec97bb0afe361cb4093f7047a4e4abc6cdcb2286209cb63882b221e08741fa882f067e09cc416978d06ae)) (q (ReplayFast.packedGroup 2 0x3a1cb2e5603ac0620b48adcdcb26ee456c86290a11e4a20aa850d377214244ea88dd11b1b9543168629376a2ab455495150c5a18a372c4138f01015a0d5c13f82190442415c77e882f0686517416a8efb1fe2121480290fd1aea4fc282bd0c51b96209c056835704fe0fd477d882e9dfb372c4138357015a) (q (ReplayFast.packedGroup 1 0x45548e35377a6ee20bc9bd8dd9222a446c6e68dcb26ee20bc1a180372471376641793771bb248bc79f882f26aa20a4acb8e872c055cfeb9f93769d0f) (ReplayFast.packedGroup 0 0x8ad9377104e5cfc41586410a1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880009010000800040020000000000000200840200004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880009010000800040020000000000000200840200004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880009010000800040020000000000000200840200004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 77, 86, 91, 101, 157, 170, 187, 204, 212, 215, 231, 235, 250] 0x4000880009010000800040020000000000000200840200004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)

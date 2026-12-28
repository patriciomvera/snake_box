import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1696cb29a)) (leaf 0x17a2d452895)) (.fork (leaf 0x1ca1d432825) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c64859)) (.fork (leaf 0x16e27c4b893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x105177) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1161a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239452865)) (.fork (leaf 0x17e2844f88f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1a233464851)) (.fork (leaf 0x15a2744680d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1816fb2a8)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe21a432829) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744d81d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3446788f)) (.fork (leaf 0x20220438861) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744c821) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16224446889) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c456831) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x173ee02a0)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ce1bc33863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b22844c889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19a32c6288d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x123816))) (.fork (.fork (leaf 0x10314b) (leaf 0x1de39c5786f)) (.fork (leaf 0x15229c52889) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023045f8b9)) (.fork (leaf 0x10616f) (leaf 0x11a804))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c53867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c69893)) (.fork (leaf 0x19e2bc4780f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x20238460881)) (.fork (leaf 0x1822c4578ad) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x2b7)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1d61ac3182b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0x17a2744a88d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1922a444809) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1d432835) (leaf 0xc4581300))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16a2744a893) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(start h 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14f8ee)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xee1bc34867) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23646a899)) (.fork (leaf 0x13225c4a889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1021e434839) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c718a7)) (.fork (leaf 0x13e25c4781f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1722d44c839)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1151df)) (.fork (leaf 0x17a2744d81d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de33c6584f)) (.fork (leaf 0x18628c41803) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1141f5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1d439855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x14e29451883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be3646b897)) (.fork (leaf 0x1a625449883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12222408809)) (.fork (leaf 0x1101b1) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a6ed2a4)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ce19c23827) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1762744d88b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021fc3b83f) (leaf 0x124818))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22c454889) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x18e31461883)) (.fork (leaf 0xea1cc31853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1c22844f89d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1aa34c62855)) (.fork (leaf 0x11318f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x5b036)) (.fork (leaf 0x1822c457831) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21b43282d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e639c718a3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c66891)) (.fork (leaf 0x19a2444688b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b232463889)) (.fork (leaf 0xfe1dc39837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd219431845) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16bed029c)) (leaf 0x1ea2d452835)) (.fork (leaf 0x390360680ca18822024) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e3346588b)) (.fork (leaf 0x1021e43b869) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea39452865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e234466851)) (.fork (leaf 0x15e2444788b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1857032aa)) (leaf 0x1822e45a899)) (.fork (leaf 0x1d21a432849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233c4784f)) (.fork (leaf 0x14622c41803) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21d439865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x1822844e821) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a22c448889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11620c05803)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e72a2)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ce1bc33847) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021f43685d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622a452889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x2023045e8b1)) (.fork (leaf 0x1021c43786d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1111d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x87)) (.fork (leaf 0x1822c4578a9) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2bf)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe21b43582d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19623c45883) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ea1d432835) (leaf 0xc658523e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x16a2744c895) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xea1541a815)) (.fork (leaf 0x1e62dc59893) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(start h 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x150870)) (leaf 0x16e2cc53837)) (.fork (leaf 0xee1a433827) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1422644a889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2dc53827) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1be27c4781f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c698c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023e470881)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18c7112ae)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17a2844e88d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c4784f)) (.fork (leaf 0x15224444809) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10f1c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16629c51883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c69897)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17def42a6)) (leaf 0x1822e45b899)) (.fork (leaf 0xd219c32849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a631c61883)) (.fork (leaf 0xe618c29833) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f891) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b235462895)) (.fork (leaf 0x14224447889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x6a054)) (.fork (leaf 0x1822c4568a9) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe21bc3384f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14227c4d897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c234467851)) (.fork (leaf 0x15a2744888d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1de2c4578ab) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d232462889)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1da3ac728cd)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ae2644b893) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x1422741081d)) (.fork (leaf 0x17a2e45a835) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14e86c)) (leaf 0x17a2d44a835)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b633c668cb)) (.fork (leaf 0x108177) (leaf 0x121892))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea394628a5)) (.fork (leaf 0x14227c4781f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c234466851)) (.fork (leaf 0x19a2b44680d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15587a)) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21a432849) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6785f)) (.fork (leaf 0x17a2744d895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3446788f)) (.fork (leaf 0x20220430841) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844e891) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16228448889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b448831) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee62a2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xee1bc33827) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a23346288d)) (.fork (leaf 0x102a03) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x114a27)) (.fork (leaf 0x1722a453889) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x2023045f8a1)) (.fork (leaf 0x108a0f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x85)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2bb)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x13623445883) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1942a835) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xba1540e815)) (.fork (leaf 0x1762dc59833) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16fed829e)) (leaf 0x1722dc53837)) (.fork (leaf 0x1ce1bc34867) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be3746d85b)) (.fork (leaf 0x1722644b889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c638a7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469853)) (.fork (leaf 0x19e27c4788b) (leaf 0x129822))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023fc70881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1578fe)) (leaf 0x1101b9)) (.fork (leaf 0x1d61b43582b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023846f8d1)) (.fork (leaf 0x17a2844e895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x110a1f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa33462845)) (.fork (leaf 0xea1cc32855) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1c629451883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be35c698c7)) (.fork (leaf 0x16625c49883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x15222414809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 7 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x153876)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe21a433865) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1fa3746689d)) (.fork (leaf 0x1762744d81b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021fc3783f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1c631461883)) (.fork (leaf 0xee1cc29833) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1822844f899) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x11718f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x6604c)) (.fork (leaf 0x1622bc48831) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ca38c62865)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x19a2744688b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ee1dc39867) (leaf 0x120810))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0x10e195) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16ced229c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021e43b839) (leaf 0xced96242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde19c2782f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13e26c4781f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x110a1f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1568fc)) (leaf 0x1722d454839)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x13a26c4681d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x19e32c6384f)) (.fork (leaf 0x14624c41803) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1d62bc558a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21d439835) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x10613f) (leaf 0x1d239c54869)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c698c7)) (.fork (leaf 0x12e25449883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x14620c11803)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 53 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x152874)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ce1dc33847) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746689d)) (.fork (leaf 0x13e2744d81b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3346288d)) (.fork (leaf 0x1021fc3b86f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22a452889) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x202304588a1)) (.fork (leaf 0x1021c437851) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14227c4e891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1ba35469855)) (.fork (leaf 0x11018f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x5602c)) (.fork (leaf 0x1622bc54831) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xda1ac3282d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d639c71863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0x13a2444688b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19231c62889)) (.fork (leaf 0xf21dc39837) (leaf 0xc758723e))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x172ede2a0)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ce1a433847) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b22644a889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c678af)) (.fork (leaf 0x1111a7) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1161bf)) (.fork (leaf 0x10116f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de39c638a7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x15e27c4780f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023c470881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2b3)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x15226444809) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21d432835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be35c63897)) (.fork (leaf 0x16a2644a893) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 55 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(start h 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x154878)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1d21a433865) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422744d895) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2022043c871) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1c632c61883)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844e899) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1aa3144a855)) (.fork (leaf 0x1a224447889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b454831) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2b44e83d)) (.fork (leaf 0xde1ac3384f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be2844f897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1c2344668c9)) (.fork (leaf 0x19a2b44888d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d234464889)) (.fork (leaf 0x101177) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x10f1a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646b859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x7a0d416825)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1696cb594)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19e334658c3)) (.fork (leaf 0x106a0b) (leaf 0x121812))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1171a5) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3b472865)) (.fork (leaf 0x1be2844f88f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234466891)) (.fork (leaf 0x19a2744680d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x181efc2a8)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1d21c434865) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be3446784f)) (.fork (leaf 0x20220438841) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a324628c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x1822844e891) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1a224446889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c456891) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1518f2)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ce19c31827) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da344668c5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x123896))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1622a453889) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045f8b1)) (.fork (leaf 0x10716f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c69853)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12a824))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5)) (.fork (leaf 0x1622bc56891) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b9)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x17a2744a81d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x11e23445883) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2c45688d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1aa2744a893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16f6d729e)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xde1a433827) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b23544c859)) (.fork (leaf 0x1422644b889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d63346588b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c71867)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x15e27c4788b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023fc778df)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15787e)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1d61b43584b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x116a2b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e32c4784f)) (.fork (leaf 0x10ea1b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1181f5)) (.fork (leaf 0x1762bc5582b) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1d439835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1101e9)) (.fork (leaf 0x16629451883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c63897)) (.fork (leaf 0x13625c49883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17aeee2a4)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021fc3785f) (leaf 0x124898))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a631461883)) (.fork (leaf 0xee1cc31853) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x11518f) (leaf 0x12b826))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x5d03a)) (.fork (leaf 0x1e22c457891) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1b43282d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da39471865)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c66851)) (.fork (leaf 0x15a2744688b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023e4748b9)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1d232463889)) (.fork (leaf 0xee1cc33837) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16a2b452825) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd219431825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16c6d129c)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x19e3346584b)) (.fork (leaf 0x1021e43b859) (leaf 0xce595242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be27c4d88f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233448851)) (.fork (leaf 0x19e2444788b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x10ea1b)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15687c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1d21a432829) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e32c6388f)) (.fork (leaf 0x18622c41803) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1762bc558a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21d439855) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1d239c64869)) (.fork (leaf 0x1c22844e821) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x340580a012223846010) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12620c09803)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1776e75cc)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xee19c23827) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3446688d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a452889) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045c8b1)) (.fork (leaf 0x1021c437869) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4e899) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ba35469895)) (.fork (leaf 0x10d18f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x4f01e)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x63e)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfa1b435865) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d639c718a3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12789e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ce35c63847)) (.fork (leaf 0xf21dc39867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1d638c6586b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1aa2744c895) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(finish h)⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1508f0)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1ce1dc34867) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1722644a889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d633c6584b)) (.fork (leaf 0xfe1ec3986b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac6786f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1141bf)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023e460881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18ff1862e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d639c728e3)) (.fork (leaf 0x1422744681d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de33c4784f)) (.fork (leaf 0x19224444809) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1181c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63b47586b)) (.fork (leaf 0x1c62cc51883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1ae34c63897)) (.fork (leaf 0x13a2644a893) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e6f52a6)) (leaf 0x1822e45b839)) (.fork (leaf 0xd219c32829) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2022043f871) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2b45588b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a632c61883)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f891) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b235462855)) (.fork (leaf 0x16224447889) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x79072)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21bc2782f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227c4b88f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1e234467851)) (.fork (leaf 0x19a2744888d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b234464889)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xca58d240))) (.fork (.fork (leaf 0x104147) (leaf 0x1da3ac728ad)) (.fork (leaf 0x10e1a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646b899)) (.fork (leaf 0x16e27c4c897) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d452895) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14e8ec)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x10c177) (leaf 0xcd593242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea39462865)) (.fork (leaf 0x1be2844f81f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466891)) (.fork (leaf 0x13e2444788b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x184f022aa)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1d21e434865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ba2744d895) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3446784f)) (.fork (leaf 0x12622c41803) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b45582b) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227448821) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a228448889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10615f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c456831) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x176ee65ca)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ce1dc37867) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2744d88b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0x104a07) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d22a453889) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023045e8b9)) (.fork (leaf 0x10c16f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x102139) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x10f1d3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7)) (.fork (leaf 0x1622bc56831) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2bd)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xe21b435865) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17a2744681d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x13623c45883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622b44682d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1aa25449815) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1706d929e)) (leaf 0x1722dc4b837)) (.fork (leaf 0xee1a433847) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63746d85b)) (.fork (leaf 0x1b22644b889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d633c658c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee39c718a7)) (.fork (leaf 0x17e27c4781f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635469853)) (.fork (leaf 0x13e23c4580f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023fc60881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18bf102ae)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1d61bc35863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x202384688a1)) (.fork (leaf 0x1ba2844e895) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de37c6784f)) (.fork (leaf 0x13224444809) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xea1cc32835) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3b47586b)) (.fork (leaf 0x15629c51883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a62cc49883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x19222424809)) (.fork (leaf 0x16e2d459893) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1538f6)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf21a433865) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17627c4d893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021fc2f83f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19631c61883)) (.fork (leaf 0xf61cc31833) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c22844f899) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ba3646a895)) (.fork (leaf 0x12223c46889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x6704e)) (.fork (leaf 0x1e22c457831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe21bc3582f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3a472865)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234467891)) (.fork (leaf 0x19a2b44688b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc558a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1ee1dc39837) (leaf 0x120890))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2644b893) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14f86e)) (leaf 0x1722dc59837)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235464859)) (.fork (leaf 0x10d197) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021e43a869) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c718c7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ae354698c3)) (.fork (leaf 0x19e27c4888f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1887092ac)) (leaf 0x1f22e45a899)) (.fork (leaf 0x102169) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1141df)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de33c6588f)) (.fork (leaf 0x18624c41803) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10e1f5)) (.fork (leaf 0x1762bc5588b) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1d439865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10e1a1) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x16625449883) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x18620c21803)) (.fork (leaf 0x10e1b1) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1528f4)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ce1dc33827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1762744d893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3746688d)) (.fork (leaf 0x1021fc3b85f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722c454889) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1822844f89d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1aa34c62895)) (.fork (leaf 0x11218f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x5702e)) (.fork (leaf 0x1822c457891) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1b43582d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e2344678cd)) (.fork (leaf 0x15a2444688b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a232463889)) (.fork (leaf 0xfe1dc39867) (leaf 0xc758730c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2cc52835) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1736df2a0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ce1a433827) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722844c889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba334658c5)) (.fork (leaf 0xf61cc3585b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1de39c6786f)) (.fork (leaf 0x1161a7) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x118a2f)) (.fork (leaf 0x10416f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de39c63867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635c698c3)) (.fork (leaf 0x19e27c4780f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc568a9) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b5)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ce394718c3)) (.fork (leaf 0x17a2844e81d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x19226444809) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b45288d) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1d432855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1aa2644a893) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 5 (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1548f8)) (leaf 0x1722dc54839)) (.fork (leaf 0xe21a432849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c6388f)) (.fork (leaf 0x2022043c841) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c634c61883)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844e899) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x14224446889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c456891) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde1ac3382f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239462865)) (.fork (leaf 0x14227c4b81f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e2344668c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x128820))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d236464889)) (.fork (leaf 0x104177) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x10c147) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1131a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xda19416825)) (.fork (leaf 0x1722d452835) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ca1e9cbb712362c4c4ae43cf86c60d7c4f08b5b17750f3627984ba879327c41e443cb86d60db410d4395872a27141e4c9f504650f1e5d7879b18c61e521e2c12b025a08821ddcb491672130a1dbc98f132608721d8c963176d0e565dc89c103be27121aec36106ba086a1b2c36706ca086a1c7d05b20d50b6616c8eb8871b0b6475b438b85b23ad21c4c2d91d650e0e16c8eb085070a0c6e643818506372a1bfc2831b910dce1418dc686e30a0c6e24297852e36fa1b4c2971b790d2e14b8dba86930a5c6dc4345852e36da14fc29f1b410ce614f8d9e86570a7c6ce4329853e366a193c29f1b310c8e0058d9086430b2c69d431f859634e2186c2cb1a6d0c2e1658d3486130a9468c42ab85563422183c2ab1a0d0ae615c8cfa859b0ae467c429b99d60b3414d8cdc860b0b3466c4303974a235a180cba50df10bfe5d286f685fb2e9437a42fb9752183217ccba50be50bde5d485a885eb2ea42d342f39752168a176cb5b05d723a455342e7975e1e6c625879885c31e7c37587708103020410d42dd82422eaa16dcecb11d63b3216ccead00023aba16bc983130e2f1a16aca17075e0e72169c1fb175d0b0658a8b13175e018c5db42a9975a1dc4620876e854f344468980a38be2028c5dc429f9b2a08e46cb42979b6636d40bcc717175e05e2148cda318023692141cdc1047a370a13ec6351765044e6c08d7f17f23552005c00b1af635aa005c2d302260b2c69e82c31a5e0b0468f82ab1a1e0a441418297053e0a9c13e800b20d2419c64f400b801632b213ec27d19750a9e1538cc4853f0a7c6694297852e338a141c28319e50a461548d0082270b2c16182a505560ae46a88d531a7e350469d8d2b1a5a348468d8d0919f6044c14d829119b6337466b8ccb01da3322089cceb19ca044c5d542d385960b0c1528d651ace35541688d4d1a7634b468c8d1117ce344a168cd551a7e2fcc6a042cd859a331c11a8cc8859b0a4466542cb9a6208ec69942c3854a0b0468e42a585860b2c152829b052233b46778ce719b6337466b8ccb01d63322165c2b919f90b0e1558d0a85830b0415c82a919fd0b061558d0c857333d40018cf68557340c11b8d0485530a0c1528cf085070a5c1418ce0852f0a7c14b8cd0853f0a9c14f8cc2854f0a9c154906720ca3272154c00b19550a9e13e8cb8854b0a0c14d8cde85070a5c1418cce852f0a7c14b8cc0853f0a7c152906520c6326a152c00b19510a7e13e8cb685370a0c1488ccc85070a5c1418cbe852f0a5c14d906320c2326214dc00b194d0a5e13e8cb485230a0c65e8291052e417c82e8c94852f002c651429184fa32c2141c2830522418482f8c968523002c6524283996609f65d38cae80172e8c6504009801230fc005426f801230f40054269801230ec005425d801230e40054253801230b40054007801230640054005800a2f5c003423d800a2f54003423b800a2f4c0034003800a2f44003400180022f3c001423980022f34001423780022f2c001423580022f24001423397522e945e14221974e2e8c5e0421d974a2ea45df421b97462e9c5de42139722002a100cb73001507ce5b7800a83df2cac00541eb964e002a0f4c8ff000d079e47e800683cb23ec00341e391f2001a0efc8f7000d077647a800683b723cc00341d991de001a0e2c8ed000d070e45e8002838322ec00141bd916a000a0ddc8b3000506e6456800a836f22ac00541b59152002a0d9c8a5001506c6451800a835b228400541958e66001a0c9c731000d06463978006831f1cb4003418d8e52001a0c5c727000d06263918006830f1b6400141858dae000a0c1c6d500050606368800282ff188c003417d8c42001a0bdc61f000d05be30e800682a3186c003414f8c32001a0a6c617000d052e30980068293184400341478bae000a0a1c5d5000505062e98002827f174400141378b9a000a094c5c9000d046e2e38006822f171400341158b86001a088c5c1000d043e2df8006821b16f4003410b8b76001a07fc5b9000d03be2db800681db159400140eb8ac6000a074c0070ac2001206fc0070abe001206ac0070aba0012069c0070ab60012068c0070ab20012067c0070aae0012066c0030aa20002065c0030a9e0002064c0030a9a0002063c0030a960002062c0030a920002061c0030a8e0002060c535001102fe2998008817b14b400440bb8a22002205cc509001102de2568008816b12ac00440ad89520022055c3cb001102a61848004814f0c1c00240a5860a001204ac303000902461808004811b0b74000408b85a60022044c1950009021e0c68004810b061c0024083830a0012040c14f000101fe0a5800080f7051c000407981aa001203bc0d1000901d6067800480e70334002407181960012037c0c7000901b6062800480d7030c002406981120002030c0850001017603d800480a301e4002404b80ee001201ec073000900ee0388004807301bc002403780da001201ac06b000900ce01e8000806300ec000402f806e0002016c035000100ae0198000805300c40004027805e0002012c02d0001008e002802b000d00860028029000d007e0028027000d00760028025000d006e0028023000d00660028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xfac10d45239302262c11945159772271463d89c68a2727045dc41e993d607a44f0451185160882287cb1d0845143636186c5178d140e55d8ab7156a2ae411986bd09eb1afc5e344cb9fca2af47f344a5977208cc2ef83c9138d127e3d78bc688a7090c5f1824688772c045da44238f222eba1eec23d0876057c10c819680cf019c2d08bb686871b243658bc683f7178c3364083975e2edc24f848309160cfc0fd809501060882012c02517122eca020d02d205e114c59d8bb88053281c5008232804f2afc5628bc6804b00ec01280270052010402142fb94d629a410e42f9921e24ca0ddc3d5126906061a18bb68293382c71041259cae0a3c72c404589722ee2021c125175501060148043175a2ed40208045000600ac013823508462bfc26f84f502921cf40c6417d97661ce443441498a1a2ed45d68bbb07f6137c5d9814917760f442504149975a1ce45d58bb515fe10bc0ef850302fa028c26584a507ba052409b82fb0466183c4618553043a17d437282f882fb2c744748a4502fa10bc0ef8bbb176a19b433581810c5e06ec10e818309362a9c11384d7046613dc260814b06de0fca286cbb707722eaa285c42b177514264e48bb88a0f0f5c20a44f991d22c7421341bb918613e40dd450593d631544f441bb91c606ec4f4450396ca2ed452288e902fa278c2ff83d5120e24d20bec03d02fa19aa280c17b02a219aa212c447178906160c2842489ff1b9c36e44fd8e222a9a27dd01904ba406a27cc14b046507a60a681e889eb00a401d8025004e2ebc09344eb9fca3f9c5658acd0465049e5d582bf024d139e0938baa8053009c012803b0052048226fc8751765137611988cd1391132e2178bad176a17ac2f183ff119a132c119821d0f3e1cdc3b744cb885e2ed42f584ca82432eac5f581208997178c1ff88cd043a1b7c11944b98736309c1cb44b78e7a2bc2059c0b3175512c67a28f5a895f1cf458c8907090912b67d682531f5d121e81c84868957135c25f44a987ae12f224fcbb709060d0a24dc2ed083a2ab2216c42d2085121e2169040886b2adc55a8bc688570f442504421898a304c25d441d976a078c0f3893085db2ed40e281d9126106f65d688750e8a06365d6876d031a1daa08cc435176900f60b7849f046500a602180450056009c0018235175602cc24d8bbb05da00a421584a917122eca014c2ed09362eec5d58119008600f40228029005600940138235040a07fc1398261037a2ebc10281ff180e05e45dd848b090e2edc28f8420837b2c5c0de8b89176506f65d68bb515fe0fec5d988750e8a104c3b6818d037a1072254cbb507f62ecc5d6873d176a2bfc43a84130eda063420e84a5963206f2215cbbb0a3e2eec5da83fb17660f765da8bad15fe21d439c81df0eda06342528a45085e0f7421544a587722eda251c4db044e130224fcbb507ba0794498442b977623a41eb849e883b0ee45db41bd976a241c217893515e20f540c181bd0bb6087220cc7d90db90f3e26d84c085db2eac17683b9176d0bb624d8bbb175604640598043175a2ed402280410056009c11a82ed08322eec28f83cf07c612821e7c02700562ed40218bad0a3e0fec57f8bb300862ed40208045046a06041e7441995fe241c39e8b1915e210645c48bb288332eb45da8aff07f610bc0de841d17650bb65d58a4509362eec08c8043175a2ed4020803d008a00a40158025004e000c11a81ff06760fbc474842705ee16ac2a987cf05da241c1fd8bb308561062250cbbb09e6105224fcbbb13d2278c1b784f70976304c262449b97022eca1eec16f07b9124639c8881091f1e843cc448b975e120c0ff448599262bc223cc76d08c71e843d28bc688c33f9421e8fe688a740b4273902e886f259c6258964886b24fc4a58934885f2ed44998c83126110b681e8269207d10ae5da896f160624d2176cbaf03fe081458d8179180e0bb42908bba883b2eb443a84130cda060c317821c88332eb457f887508261d14335876d031a06e43e542ed94ce0bb20c0ca45175a21d433683b9083206045d687390c5e10743b643fb944e0fea212c1810ed510763be877b083a0872102c205175d107e4b6896f178d0ffe1ff8bb483bf2eb43b58c670ed105f65da817d07aa08cc0ef8930883b240c471895c882b2eec113841e87f728c451b8bb906be0e621eec1df046507a60f48232879f01040228043004e0094015803b05ba0ee45db83bf046a00342128b1d08560f3c28f841517750f3e5db88e9176a2eb41fd8875079e19b4335862f176e2c7420e8bbb11d22eb439c8bb50eda1e7c1ee842d120608740c18aa7044e2d9c210442d97762edc4748bb512ce0f540be83f313c60dbc5b382270975105620a841c8857010c5d68aff1769109e5db895f19062572212c04308262ed21fdc87507f5108e5c08bb2872b0e545dc442197760f7420fc4d7098510761f282ec88332eb43b587770ed107060e0821c868f0d1c5db441787722eda20ac9a10c5e1fac2ec43dd87ae0f741768bba88272eb443a874507f1100625f8bba879f28c451b8bb9079e0e621ffc90307fb231c49943fb944e18cc33643f9975a15fc57f876a87ef2ebc388879087eb08e437287410db90fce4f48c8113cd0fc64f98b5513c50fbe58e8b1f03ff07fc5d743e7908e0f521f2ca6f14e208721eac97112d6) (ReplayFast.packedGroup 6 0x189e73785e79cb6177e72285d99c5e163670f85699c1215966fa8371864e37821a2cd8505990c9e2b3856506e20d146d38d83064d15962b28dd28acf35b42b1cd431aad0a9e66b82a6871f33541534321871e0c842b3905086430c8482c438f871e158c2b3904e8ac70c8482b44fb89f6405c2b4900c89f713ec81045578aae40542b4900a8aaf13ec80f438d871a15bc7d5438d895a3eda1c5c38b0ade3ea21c5c4ad1f690e261c4856f1f490e262568fb086ff0dfc1c482db1dad0e262c28ee486ff1604779437386e60dfc16d8ed486ff161477143738b023bc21a5c34b06e60b6c76943738b0a3b821a5c5811ddd0d261a4834b05b63b421a5c5851dbd0d262c08eec85b30b641a4859d1d390d262c38eaa86530e34194859d1d350ca62c38ea886170e2c185859d1d310c2e2c38ea6860f0e24183859d1d2d0c1e2c38ea4860b0c141bf82b91b560d2a182c5651bad0b36166837306920ca46d442cd8aca3752153c30b0ac60a9c18382cd060a16321e1cbab078629145db449f93e627bc24f83c8882f244448a8907082e0e5a298c4f70a6114be11b80b10a5d054e11c81a502e2054a2a6c8df0a990ebe1d583ae8aab08dc2ef85d88a1f08dc2f385d88a1b2ebc3cf8554877f14341df8baa8a1b28541ce40d9975a1e8c2ab408f846e0364058808e80cf01645d7805b00ce143c5db44ff847213fa281cab5156e143428141fb8c5e07ea27cc4f9176d0b861708bac8c4b0b2444c46238cde313c33a44c38bda08ec4278a110c4912fe5dd84c3185612fa0c2c185175904860908042886f10dc5db449189222eba06bc23b01ad18863ca8bae8c3f130c5dd44bb89762eea262c4c51775187600388ae8c371e5c5d746198f322eba30bc77317590de61bc8bb88c2b0004460461384ba2cba308c26916e9183e00289008a5725745db426f84de14aa306c23b0c49182e4e38bb88c13270c5dc460782f22ea438d42df80020b7a301c9c51771172e00185ca8c03094c52c45fd92762ed22fdc939176917de4b38bb68beb25845db45f38472054a1bdc37b17710df61be8bb88be308dc047403f846a00fa0cbc23d032d07f60fe8bae83af075c5d641d183a22eb203ec00300f907360e68bac83a7074c5d641d583aa2eb22edc2390db90d061a08bb68baf1dbc5d645d58ee22eb22e9c931176917463b58bac8b9f24cc5da45cd926e2ed219fc33f176d172659a8bba823f047c5d5411d823a2eaa25ec4bd177514e611b85d8865721a45d94009801214e2186cbad0e7a2bfc3b742b986560c346c481131b1635ac6b78d59057234fc13e8d40861b0c346b540299ee600a47ba41cf839e2eb2188c3110632086a2e3c0e701ca086a2e2c8730bde19c22e1cbaf02da081c10245c197560afc02c811c8b7f38143d38e0687b70f6c10d412382462eaa2b5c235121216642b545bd975e0f1c29f87a3046516362c68ce8861b0c346b94041808240ca2ddc04120610a9e1538d148ac7158c69245b99772234c51989c08b6f1e4c5d745a9926a2ed21d7cbb9075e2ed446989c88b4f403c58b90108b4b058404482468ab708dc1b0855a8b47395c41a8e588b433dcc4fb8f748b3f1ed410f8233000a08822cece9305923a422cdce651cce395c72c8e4b182e390a2cbcf2112e63c8a2cac39717e20e822a9c3d50aa608ca101c203175d164e4f989ef178d163e4c88995079b0f345dd4421874a0ecc1d04385890606742324323922615dc499431f8e821d2410e42c997662eac1648891175d0c262108bba85a32ebc38a84228597059c22942c3976a043c08d8930854b0e144fb8bb8853f1d643ad821c852f08d42b542918eaa1d3410e4283976a241c57c893a82133c841ad8f2280170a442c78283052e0aac6d8829f063e0c2400582a505860b2c6c88d9305a204246a08d810c7a344a084cd191a5a0c8c69f8d7f1a4204245d543239a7634a469c8d4f1ac235ac6bb43098612352419181131ab90c7e1918113063e35846bc800b1b25163e2b28dda852337bc6f6858f1bba0a446ef458f855636b41b48381067315946ec42ab8672163c1868d7905560c7c6b1458f9b1e0c346b98d6a861b0aac6af8d5d05a20ae614d8d4485570a6c1848d4a85370c342c7859305560ae42c6829a8b270a9c68b458f8ac6349a2c6cbab19ca019467345879d3e001c75045859db2001476d45819dce2ed42c08ee7062e3ba22c0cbb712163ba22b7cbab1f420efc7d14569a00a10ec8034041808240bc26c902c808301045dd4567a09609bc8264321a0a6002482a431f8612353c1908563058634aa184c31f0ace0a9c18445678ac634a22b2cdcf17661d746e842a39cae0a8c72c45639a4202cc69145619afe36042afc6c70d8208ca2aecf1b1e5e3cc47908f231e2a3094785455b8136023a2acc23b0441155e2bc87728aab1c2c3cb4553919a24ea2a8ca2f14522f1a2a7c5e9101915365658ab088873f942218fe68a9705e4059881d04f51526483854795f22bc22a2c97317690fde1fb821c8a8714f4424841e8a8326fc5dc453f975e108c0c487948a7b212c42783d4812708dc29e8093011d14f6035806f048513062608bba8a77298c532821c8a6f1db45d6453580b60cfa299c223044a086a298c8e913d514be112808e8a5b245c48c821c8a5303745d5406580ce01945d7452787da))) (q (q (ReplayFast.packedGroup 6 0xe3a3a0c7410e8e2ee23e4cf970f2a3e523e3c2b905551b4e3698bb88f8711f423247c18b7e377a3dfcbad008e11b43dec163039d1bde5db89710ded14fe5db83b10a7e0f523ddcad915aa2ac20edc1db155d1ee60f281d913c51c5e38b8bae8f5f016c3d3c047007d1e96626866e8a272ee434685ef0a251e866278508809f0094027803e88ff11fc232476b95f21daa3cdc8e915651e665da8b010b5107762d481dd0b9d1e5e0f281d913c91e5651b8bb4822b046c08a866a83b7076c5534733976a0f5439947318e6217f23c9c35104410b865d6879f0dd60b8462286168f23119c5e247238f3e08ca0a6c9e10e4627ac0a682328f1f3f7c33e86ff0f0f3fbc7f884611faa3f623c2c0a10ec51e0e7ec8fea842b381410a8e06859b395c41f8e58853716fc6f9858482270a6c08982cc8eff3bfc78a477d9c0a1ef470347799c0a083c7034777975a088434a804903a11dce37987208e031c045db46f3976e25c4379449f893e18045e347719b4a059c6d1476f975e1c2c55781930c311db67e48fd8861b059c0b18bad0afa1e8c186476b95fe10ec3af8bac8e6f1cdc5d7476986720c8239acbaf05a21c5439a47679c0a1ed470347659c5a38d23b1c16304811bd64b886f48ec3395c4218e588ebf058c205475d8a1205bc2894755918e18523a6c315061e086a2facbb70bea31f41d844af95fe12ba3a5cf4b1ea51d2670287ad1c0d1d1e75d82e91d791d0675d868d1d791cee4698a8a8dbf1b7c2ed47378e2a2c54168873582161862396c82d0e591cce1198553119a1cc662285fa85072ed446982828e5f176c10e447788ee119c232472d90662f1a395cf6b1efd1ca67bf8f8c8e4f0ee45d5472580be1a72391cbb711ba27ac0f285f68e432edc1ea823311ba17da38ec3ab07311c6e2e881110ba91bce3798bb68e33317429b4717962a0b42387cfcd0e0b3f747f7470387721652380c8e9162617da152c2a504411bfe31b856f085a16ec19c848706411bee41882328df30e7460f83988de71bcc63e86f68deb2ed42be86f48def2edc2c88b1907611bd657f85cd8b5231dc2e646f3976e164458c85f48dd3179429c46e3976a0f5411988cf05051b762f689ca8bc3178429c46db8afa16a409485368db315c414b46d7976a2be446986d58b9e04542fe44dd97720e541e485ed09b91b4e1e48233119a182a368c4db09791b3e23683848d9b2ee44698b470a251aee5da857f160e173a35cc47508c91ade518857f0bde21ec33646b5977208cc1e485ed0c151ace08d81150cdd16e65dc8b470b710a0607080e3043509fe13f8c0505011ac6118822f0d2107465d681d117fe075a357cbaf163a0b42356c575052d1aae3a7874b04391aa60d0821a8d4f1d0c39f821c8d4b15dc14b46a3843614cc350417382ae05cc2f946a182ae06642f9469f8e7e13fa2a9c55317690f6e55c8abb04650f661ec83da8d3b011c071819b007d128e2518bba8d3712ec34cc231045e086a34bcbbb09ae08ac25e417182e217ca34ac20704160882349c0a106f11a4618d831d04351a3e47186148d1b23545da468b9e923d4a344c98117691a1e7e38fd687133ef47cc83888d0b3ddc7c446839e9e3d8a31acf271e7918b677d8f108b0f3bec78b45818b0e1602315ce5d1ce118a672e8e768c4f159472345e79c62391a2efce311c990dc61b88e20864f0c9c6fe45d99bc637f22cec3271bed16166f18df687070e0c31a8f7887070d243168f6486930d243158f5086930c1c3148f3e860f0b6c2ce8f2885b70b6c2c28f1285b70b6c183834907063b0a16dc2db1df90c1e2ec83070c4e3a222ecc58d0bce39ca2c6c5690bbe397a2b4c5650bb239222b2c5650b1a38ca2b2c3710ad2388a1b8c3450aca38321a2c32706e237e2193c345064e37922cfc7ad0432167a20cc74b14c208e438886e908311a0644f87028b6b227c2da45b394a616ca33fcb250dfd16c659285b08b5b2db44d4456796da1c722b1cb8d15a514965c685ac89f72e2c5a7444f97161f3a167cb8b0df506be16781ae86d31494227429b85360da2166c29b1ade0b342b38d86868b0a6c1a285631ae1010627d80408c7313ec31c46378c6e18e233ecfe31fe919ee7f08ff48cf33f8c7f946699fc23fca333cfc31fa519967e18fd08cc73e441c646619ede3e1232fcf711f0519767b78f828cb73d147ae46599e8e3d6a32bcf1d1e65195678f8f328ca73c7c79a465186fe3c1a16cce7d05b1193e73f82d88c93395473446479ca639a2322ce551cd519067148e3c8c7f38ac71f400b801638621c0c00b1c2d0da66b7834485370da414d8d4686d3350c6ad4321a08a0c8219cd04520910aae1558e00860b0aac6ff400b8556002c70142b9860a379a155c63f06720e041b482b9055636ba31fc3051bd518ee1828de88643411c190442da07610b2020d02b008118e681480408b7740942dd44fba00613ea31bd00109f5155e7ff85568adf3ff42ab438d9f3e0e321c5cf9d071512b67cd84ad0ade3e9a256c4ad1f6518d67b0862d9e9a18ae79d86299e4a1676787858585b63be21bfcec906fd0dce763837286973b141a545819d820d2216dc3830b02161475f82db1d9d16162c28edc8b03160477542d99d1e0b62194ce8d06510c2e745830a8b0f3a1c18343838c4e0e0c2c38e850b3a3a522c3c5871d45) (ReplayFast.packedGroup 6 0x23e4165481d903a2ee2219c47d086522be1e488af0bfe0fca47ec24704860ac4051866c903b20741ca48b1977227c445848fb87b6238455848f9851a0a1c5e248f7815e210a2aac5f90aa9148e79085231e4523d65db848d00c60cfa479c887176523c638985da91df2e045d948ed8d8a15ec33548e38d7a1b0c27547ff9d060ac474042ab8ffe0aac46e8dfa85570aac70948dd9c0a381c6f98c0f1be1235e7f288111fcd125624a8b13176d235631886ac8e3b0d7c38e48c5822e08ca045c2410116090a461c0a1055a0904608823e9183068c06d45078a0e2eea400cbaf033a0b4a106cbb700c60ee419f4209841a08245e240d78bc614e203ac9e11912278a038c07100ea200406b48bf9eae3fbc45ecf6b1fba3dfc44888209177377c2ec8bad1c1e38443bc8df10b0922e63fb8bb4916f0ee43a684b8915b2eb42bc88ac8f3f2eb43cf86ed0ba901960328baa916b1c5458a8aa691670b0416948b191a21bfa457c3c9046623844f548ad82161fca441c14f110522ae7f585568c93395c14e8e588c8b19243228e571cb2393c7218c16829f19bc0a7866c915314845dd466789d22cdc3b0438f9e423c8c4c48bb4871b0e3c333434b871a199a185c30b06950c161828e128fff0aac70a46678ffe199a1bfc7ff1f9d0dce1b9874106fe3c2244ac3731e0921f61b98f0287173e3c1c54495962a12545d742b1856221f45d64829819220a23d7ca311129185606586148d272ee4272869281b7036c3d7475592061d520b9c19902e50c8e1918bb4914f13a45a548a589d22d32423c059108d204622588108fef1fdc5dc47ed8fda2eba2e6c5cd17691cfe3ec86e50e7e176a26cc52109b22cc4260430385d20c0a2ecc63b0bb1228e5d580af0245228657f81dc913f0b7c10d48999776149c25e48958bde225244bc57b0bf522564698b471395224e11f816317591ca63948fcc91233e341c5452d8a5a2eda446ca6d14ce12f202fc05f007d22265da8aff0afe173a441c1dd046521a65338bba90b7076c1194615818e263c473861490ab238439b823290a70f7c1f0821a8adb15b414b485187720e8a427c8d30d7521365d5812317ba010a332c38f0cc9212e77b8efe908f036c0cd87a686ab0d541ac8bc4908b0d141b881490ef237c21c3c3870b422ee2421cbab02462f7c273480180d601bc12244ad9ef609fe4008f8b0959085e01080190a2202bc13f41399c0a085c703407782722eaa03ac07500f20912038c07100ee0912420c671188219ca391c7a30e4520fe3f087df043920f60c98232870f3dcc1c38f74907736046bf8139175520ce03888328e531ffc7b5872907150d6679083591e45185629d88cb0c290d567918f2106aa20de5db8597176915167908c251e450d662a28359176d1a163428388906b3c8c48e8bb4906701dc12143d3976e23a41e942eb96260baa414c3b70dd10c5e18b8bb712162ed2413c24100e6091a412ce4b1cc11fa65d6857f0fd11c3e3ff870e8f233fbc2b7455d8aba1f92288c2890a2116de5d7870b163a16dc635861a8e132ebc3cf87090c311d865dd84f3044e12fa2b9c46b0f21110e2b98296859b0b343b08232884b3f947f3844308491fe672b87f91cb12046224822115962042411cf7f1fde3e347ee838b10431ffc7e6481f820a040c120481d8bd608ca40dc11d17de047a245c0b313c1020e5588c63155501765d78083176e2ebc02b848303020174245481980aa048240bc8730bde19b2409c15b048120460018232901f239c30a46d582ae1ae615682408107018c04142b5856a09020b2cbad02ca074a036c2dd00da0472233c3ab06c61be20f2c5fd0daa0794119421f88ce1ae210cce051c0e086410f8220810f09040438244826304bc0988bc489532eec26a84a8901701dc038823e86bb0d7438e437989b60de23e4c27d06551e865168a35178d1e3e5dc8b390a251bfe5dc87a10c11169e2d3878e85731dc46f98baf175a377c3bc82b91bf6383a331c5a70dfd0e3e3e4866287130e3c3e48388895b1f24256463b8ee218ea2c0c7410b010d2e3a0834a86e71d041b946518e821942182c7710609200e3b882b8864f0a9c3b8832685571dc41554349854e1d043b883491ec50b6e3b88741054e0b6a313c771054e189a2b4c771054e15a2183c2a70ee21d041838f3c8b3b0a9c3b8859c8b1b0a9c3b8858d1ce10dc63b882a706e10d163b882a70689044e3b882a7022515963b882a70aca3932320c00b0c8118fe005863e8c6f169c31b40418b4e010231cc5a70c71155e2d385568adf169c2b74667871e199a332c38f0cc90e2e3e4838a871b1f247c9838c90030e3c7df47ff871e3f02346c62f0c620872174c68d05d22ee23fec1251cc91fc65d680d90af21e8c3f847f990a22134119475591ca1d523fbc60918ee180a3facbab01ba048a3f9cbad0c2e1fc662f85368fdb07f460582048fd717fc4f247e990f617423f3c2a70ee20d140a483710b7e37ca124c09d051609223c2c4e50f091f967868f310fc73c5477a8efe8faf3cb477a862c8fab240c484821c83d707ac0f78aae8fa30e8437c830f05011f3e2908bbb17022eca3e5c90715e11f1e1e18a3d09710e062728bbb06be089c254400b8ee20e043e58df10e8e1f1c00547cb860a002a3a3c7791bb90e3e7dc8a6d1f750a9e5da82a70b06)) (q (ReplayFast.packedGroup 6 0x42c2fa452d976e23a45d68afb14b60aa450f88ad0af21c6c29b86e7025214b250fcbbb04660f6c4588a1f156128963a28bb2852f020c5d68a2508a2115c22d845d08b211fc3688bbb092a2ecc5768a37175a2bec30a8a5b052e1bb251bc4d7080a059c2098bb4946b296c376c51507920aa65d68abb0dda069c0c482a8944b1d145d94297975a22b42bc871b052e1fcc3738117043a178c33b4a21975a1e8c2bc8536943f13dc274861e94372b2c3074a019be228045d74671821e19c2347c6310d1a0edc3474a1991d226ea50bc60501ad285652d8711034e29e44a54a0f85620caa500c59d1401270e31989c293df1e54512839a934f27bc1e48593086a261c4d3468f91961a3a366c5ef0d9928165c08bb2940708ac4fd4a0182921f041c147d79e1a3c0478a87d693ff0e043dac8b110391eb63d687b504650a7672b829d1cb127f62c5856d853e15b410e49fb82ae17ca4fccb6505d527de4f6867301de044431049ed81fe045c31046d197760d7c36849e18b9a15ec2a949db847608ca4d9c3c91395269e3d9861292f703fc335484595862b245e3440f881e0872208c41108191ffe56582328107020c5d947718b76121a3abcbbb099213b430f47418992133c5e2465989d22d1c20240839702020a2d3c9b3134d0d8e1b187570cb10e263ab85a6870726cc4bd8844854f0d8c4bd89b30ffe0e243a082a70ee20e0c7c442d986c61d5c16c47e7936625ec3f346638eae198a31ac3630c69196e1b1865a89630d8c258432792f60c9a1a4c36312f626cc3ff83488c4f25ec4d986268ad325ec4d985688b3b25ec2ce458d92f626cc2c6437192f626cc1b8434592f60d12089c97b022505264d981488acb26cc4bd85648c8326cc320400b9366002c7148e3e885b1d5c21644878eae121a4e9c3631e81273e4d98e26939b26cc71249c986c63d0a4e3ca310b0619b2366ca310d99103e17d8713154d020e0418bbb06de115c22c84d70989032e1ea85f48107103c0658082881f103c5db49c584720f2a2a1c8e915610f9e2a183e7083d13165dd84c5182a12f24dccb6700e9103e5dd845708a2116424a84a10a0e058c26b82bb16ce103c52d88e91371270e5d583b9072d20be09983b901ba0482041c45d08b2115c22d84510f862eec15d8a5b01050e861cc8bf507410e163858195034d0e063858abb034d020e22d845708a211641c28baf1776117424a850702c60e0426b822705762d9c20784bd157a069c04181790e221c2c47085f30d1a0f2c11a821d0bc620bc15888750f7e073c5da8a3111a6160c252811b0ce520be5da8a3111a612942bd81fb01b62eaa065c45108ae2eec065861505751bee41786fa938302bc08f49bf82b217ca065c0cb019a25945da49bb96ca22d24dccabd15610aee0b184d7080904d615d8135114505ae0b585f2860f171c1cb42db93660d8c4bd82db0c6a1514183429985322f124dbc6290615151678585451e191d5e81a8b67206d0d8e79b83631e6e265479c436397720d8c79c463f9366389c31f459b9ca2166a393cb81177519d63388c430ce90a8613e87270971046e5da82c3023632142fd429d85420a74110419f8eae067c5d7417182b205c24dacbb9119a25da4d9ce1b045238723fece431c9e1ff24d8cbbb09aa0d7c25e44a99776147c1af84a88d133c843448f2292c703145db85990a5912ee5dd8963097525765da8a3112b924ee7f58f671fb23dec49d49af90423f7225bcaff096d1aa60d186a8935b18ac2c049ab8d061a124d4c5990761237e46f83b083b307640f38082934f25ec2df8bad043220ec42242939cae0a4c72c49a19c5a049471a8824933f135c123424982c609224cec3d709ae1d7a124c2ad04910e7e1cf8c230739266e1dc80dd073526661dc80dd073d14b629685f4932f0dbc1cb498d82b6054a4c0cbb709060c4c19f497d944e1e541d042858a220a124afc95f12f734fc13e8d4083c738dc7258916838b07140f1808292f321f478c4977977228c42f7854092eb13541eb84a9182a13124b3c13102411d7e236875e828f0eac06e839c8287051c0a189e492cb243c489821c9187058c4614963985e13024b0c7d90fb608724afc1131ad525762ba85fa92ab028c050860892a3321c578494f962a296c578491f923e2484336494b8eb2176a0d3caad19022aba0d2c1a5034e0f2a4a3c3b3074e0e6a4a2c1a303420f2a49fcbbb07c61d8249ec30b1cc239d249dc27f1f9122fe38a8ab286530564202430b8ffe0c2a16cc7ff0c8a394416c8e650ca239e432b8329096221f432e8f190cca3cbc3348f43117e198a2c0c7ff0b0124e63ff83288c9f1ffc327467d8ffe0b6216dc7ff05b50c1e3ff83068b4f3f541bf8fdd0b4e19f47e486631f8a132c7f7493781ce016401f493589ee0baa268c4d104dd1d965da843b08da07742bf8bac8e1f28c42bf866c8b932eec59c89910b91196677f8f1b0aba194c7a186591eae19747b586651efe19a4448870f0cc5157678d855c82cb1b940b241e59cca166c2d1876482df05bc4dc89b703c924ce21d8a7314da1012498c4f709e62aa2497cb650c0a01d248dcbaf0e161ea430c47c59c0a1f147034917824a398241ec71b107a175248acaa7191a2aa2486cfe51fce2b3446b490b9e423c8c08487929207185c62285d49203034c06f86d291ff) (ReplayFast.packedGroup 6 0x2c064ee8b00963708c442947698f9e1da258bc36d0796214c0b84b118792164c43786c30cdd28fe47c8a3e961f17e43744b0b9cc226da09ac13517552b0e7f284f59fce2b247f384eb11c62b0c27a4a7994f2078a2adc0b10ab52c161ef85c687133db41c44b039ebe0b62580c9df15612bde1e483db0bd6272a1c4cf7f11220d2c1c4827f1ef63d7c7b341d587920f6c0ea8232950f1f4c543436589aa0d942624af38bf632142e94aef89ae226e42984bc8b6316c444d4a479efe291a1fac76f07e92a264b8859112d111e623c890094eb3c047ab8f591e92274c45b8a7515112b965a0861095bb3f9c2758a8f0fd52b5e0c98aa88ec7135c3b1432f865e0cc408e47058cd21c1256ac96508a20872569c85309891ebe1c083c90f5d2b3e21d88530575239e5dd84d5098a239c2024abd93ea182a55cc1490bbd287e7b38f7f143d2ace31381250c55239e0ac836491a30d7c7a448b596ca239c53488b483ab2384468860e83a707545ec81d285730ae44e64aab91762732552cf2d13a529e653c8e60954735ac0894aa19b0204f46bf4a9f881a2ffc2034a9d87be0a0254dc7f905b10ade23984cf075a0adc1374a9987c2214c3a6869c952f3bd41b14a9589d63f143864a93919a25ac2fd4a898fae165c7954a8790e62a16636832a9507035c10e4a8197022eea53fcb39177529f611e890a94f3168c721495195f2296c4a84a5594aa16022accfe51fce13ac22584490ab1253e57c894e82e306640b84a77857e047253acf0b1e2929ce1bf8fdc85ef019417b4a7190a626c252ac3f70c5510262048c2f0805169e6aa8ddf14aa052400285a68ce319c43364a6f959a2042532cddf175a2ebc6f9877914a1298e78a8a5294bf058c23984e1080929760928e6094b339e449c46a383361a8a4cfc163133d295e70789cc94ab35546ef8bad02920e0c3a485608b3f167c7034a539e56274a528c5850291293e115822d04351bb651886ec949b31b45784a4b95f2296c6368af094931bbc7f34a1f91223dec50f4a4791221c32522cf2f0cba27243328f5710b719a47b5885a947f090c5fe8244946b39b416c4a2b829238da50fc27f071127fe407836287ef05242f3438f9e423c8c1c78985178d0a465d7829107ed27867b389759e56274c7a943519e420d4479148cb8fae274a45cc7350ea922c67028e07043208ec3d6485b9046198a42acf670959203e73a830a8f6b052471b8e4a8497144412544ab94da299c25547558ede216a386c66910421c1638286628ddf112422582208ddb0f544f046e18af616a22a4ca5b18da2c4c2a4468f976e0f24390823307aa31f4466860e8ccf29a43aa445991a62be422c464b857a0b7230ac8e9126a13dc51f46098dc21c1c4a54171845e05c21f3c53d07cd15e63868acd155103065d5812110360304098453b968a14b65a08bc681b703741dc80db09bf0f2c1cb447f866e0b7a0b7caf9168e16e41d785e512ca05ba23ccc5109b911761d6826e88b713b4266861e88b31bbc54544578c5a18d2228c8c7101d0fd65b28baf10aa22d2154c9f50fed0a5e40d8baa852b0f1409041df897222e20e2cbbb06be25d20b5ce57052a396206cc71107e9020e0b58bbb01060dbc0e2408382d62eec11380d9176618c4317845108ae116c22e845903be2ebc23f82fb09062edc13e816b1776020c5d6874509be1254368847915f614b415480cf0bd627d427486ed0c3e0a5c4f742a98c6218bc17d8bad0e8a2bec29688b10552033c2f589f5103a182432588cb1456174223cc45108ae2eec26b840502ce104c5da4297878614c20efc16b1776089c0ef845902d6115c2288479052e199a23cc16b08b203645d9845703be13a43688083175a137c22884950a762eb43a28afb143e2cf45a185eb0af22df423c453b880a059c2098bb483bf05ac5dd822708b203640b58bb30c5e020c5d687450c62137c22b84510da2077c23e8297176e2bec29d8a350fe21ed4576864b148a1a3a0efc45908ae05ac5d986d11776020c2288a4701b218c431782fb01062eb43a284df092a2bec4ff8aed0c96185451581de948f135c202816708262ed2522c6e703bd28ae373868c93ff1fc44ff4479975a28ac325847882d72e045d9415582aa05aa521cb81176528fe0c58ab0947702bc11045f382b617ca51bcbad0afe2bfc0c64a35975a1cf457d879e81b303645c08bb2944b02cc03a40d981062eb406c8875176515362a6823281b32eec06c8226942f234c2a047eb93ea1faa208c7e1142d0a5e5dd84d70822187a06cc45908ae2eec06c836f09ae131206cc45908ae128406c41c59776116422b84d7098903660418bad052e2ebc39e845908ae1b445dd8451092a03645188bb481b328942f185eb143e141c26b84f7097a1014206816702b603641e5823505f6185c1e481c5046528960418bad052e2ebc39e845908ae1b445dd8451092a15e426b840502ce0fe45da4a1f975a1cf457d879f0fe2296c11988e1143d07164708acb038a076430748ad93ca20f65aa8bc68c2f1c2c56681a68af32eb439e8afb0fe228d214bc579052e28c45da457989062edc228845708b6117422c847f11d21b445dd8083175a12542f185eb144a14b428384d709ee12f4202840d06da0dac0b3815b043608d417d8935156215340c58233107a15e456e86170252)))) (q (q (ReplayFast.packedGroup 6 0x53c05182330482090c0028a0f0a220b2402a45b581362ed424a8bb30276293421d8a4b08a22e045dd8bb714622eb415d822707be0f845d585c709ea087411a857510a60f2c2da455b8ab622da02ac055027a0b72314cbbb146217bc40b85c50af624b41e4860b13960d7c26a8b41098a0d0c1ef8bab0772171c0908331097116d633680b1014617c227ac23701ae02cc596409b976a12545d9813b149a10ec525845117022eec3e78b7d18da2de45c38bb71bbe200c15589cf12be22ec4e68e3b146218fc5d682b110e621bc42b8e2d1cda058c26b82bb1c6a100c1ef83e10136089c12080a309ea15ec4fb867317c22eac36383b90b6913d65db8bbb09ae089c2d28bad02c6209c485899f092a063c0628d6b0cfd026e5dd8a4b07c20f7c26b8fc508a23e1c8118f0d176e28c47ea85a11fee04941138241104e16947af80a31216140c10e82350aea086c339809b0ada3d2477a84f505b116d62e381208a070f84518823701ae214c05985f91756039c1dc88b70b822ebc4fb8b2e82772ecc5c38f871702408c5da87cf1e1a2edc6ef8803055618fc4e78d5512be22ec4e68e3b0c8a16845d684951fee0c5c48789130a0604ec1148961107e39b442c8e2d1c861ff433e8e79024a268449c8e7506e60c2c44a8f190ca61f944e4865b1ebe19742da8317175a08dc2f18525138e066c49b8baa8b6b087411c8187034e16d45db8f571e922eac1dc86fc8b6b0e247b58f7f11220d2c5d58d6b07721bf47a48f5313a61f5c2c0862b0bce0e0c6c08d7f0d821b1c3d7413b976e12545d98bb50a0611ec2498be11226243c18b8b8117761f3c5c38bad0b6a087411c8629031e04ec24a8bb3176a244c4878b81170e2de45be87cf0a0616d410e818f0c522edc5f08bad177628c4158886f10ae39b4113816309ae267c41382410512242c0518bab1ad60ee433f857b0ce61b1c09080e50d1504ee1138bab07720afc37e813b0af6188c363811f02420184345413b97560afc1dc8bbb044e135c0b18a3107921d5405185eb0482090c11982af05160a2400288f904421a541a9813b023e01f40908061004a14923d7cfd507b62a5231ac62d0c6a3d523aac91f0c151bf65dd86d1160a12e2345c0e70a49063e38381a7031e252a33fcf0d1bbe200c155863f139e35544af88bb139a38ec3228e2d1c6a166c3278e7912720dcc32b828f1ebe04942d08bad1fee19fc5b28b1f0e2622bc4ee882a8cff390c4d08e750616225478c87e51392196c32e867f0b0218ac2f38a6507061c446c08d7f0ac21b2c01381a68cff3e1c78687d713a63d641c48f550c6a3bd431646299226243c10e823917022eec3e78a3110e617bc40b8609123e15ec1e489b30c1613a41af84c507be2cca2dacbb717c22eb411b80d701662eac1dc82bf023a039c292cbbb044e2c5c577450989ae12f2281c913121e2e1c7c38b8120462eec3e78b7d18da2de47868ddf10060aac31f89cf12be22ec4e68e3b0c8a3f542d08ff7175e140c1148961107e39b442c885f1c5a390c3fe867d1cf2049471a89a1127239d41b9830b112a3c6432987e51392196c284812512be377c6f88585175e28c42d081fb106a3bd477f8f151e56274c7ac865f07123d5431a862d0b0218ac2f385a71ad5142610e82910e22069c30c810b03262cec7e28f5f0a1217ac27582330eaa1a245b384bb06be3bd459f4509967601944d98b3705ea16d45a94503975e244c4878317170e3e1c5c0902317761f3c5bc8f0d176e377c40182ab139e257c45d89cd1c763f542d0863f175a3fdc3d78e2d024a089c71a85031bbe200c155863f139e257c45d89cd1c7619145d68bb717022de45be87cf175e1ebc7168e350b36193c5dd81251be216146428c6d170e3c3451885a11fee08dc20885e301ae390c05985f9175635ac4d085a71cf6179c49c862906e60c2c44a8f190ca61f944e4865b0a12178c5d78a31070214945d78381177628c44378857134e27dc28a81d504660d7c25184f703b114960fd857b123a0752284cf5f0cba14245dd8125175e3e1c5db88571cda27dc3158b310b020f7c1f087d70b8e274c45b8a750d1514260fd857b165a2cc2281c21d04721c440d3894b02ce063c2928b8117762df45bc8a3111a628542818ab515ee15ec311867316220ac4051850909b60902292cfc505fa135c37e867f1ebe14945a88b45175e08743888c6d10ae0a4430c806502160bd25a2cbab07722cdc4d980a30bd6090c14582891cda235c408890b080e0f7c77a85c705b212e47a44b3f9e920b6259dc50307b617ac33a49b3946219b448f857b13652cde0f988a6966b3d4c1c447af9226243c5dd8a3110e617bc40b891f0af62cd42bd87af0bde21cc5dd8a31046e178458780b3165a2cc259ac21d047218241e4860b06be135426283df16672eac2e3841696632eec0b184d7044e101c4d88b2f8c2e1b4a596cbab07720f7c1f088531657171c02d811d151f0b2454242ef85de0b7a0a1cfe709d62a3c4fa8142965317d43808065078604722b6c68d01fe15b2593c09b0a5d2c9638989f896470f0c3804b2196ca103c30286e88d171a2c1c44b1b963612ea4f4cbc7147227a22a5c1a715622d9c2a54b1f96ca2c7a1c4d023071106660cd8199043516362c68580949330ac4cd49c194923f9203bcbab00ee270258fc411081d) (q (ReplayFast.packedGroup 6 0x28c42d0867506c627d40ee43638a923d7c81184d71f8a3f547fb835509d618541b188d1098114b626b82290cda053c0518243051629bc0d381870c522eaa281cb81177513d645b823106be22dc37c80b106ee17c224ec49500ca2f8414844998bde28c436983950d7a1afc296444d925a2484526436981460a1e33589010abd067e4d089fe817729bc0d340b98172299c5dd8a6d017612545d68bb3176a01545c38f870a92199c47489071bbe200c15589cf12be22ec4e68e3b1faa168431f8163024a135c1138a5f12662a7c25f8c6d0f9e22341b6836b011615d42c182fb01ae02cc2fc8bab0dda2b3449881790e162ebc0b886a30a4a171c2e08391126d022e2a48a6714da26c47a48ef514d63f144838a3103f6173404582fb1e16252446a40b997662e045da849500aa2ecc05d8bad1776241c5268af515fa10ec2a488e91462058c26b82270576100c5be80b9031e067c2bd892d12560f2450d82330bd6077433a419f96fa31b40b188e9102e2c44311866d029e028c1208243141e0a2c16481b310221eec2a5819e8173152426b8907149a199c4748a31175618a42bd85751256087406b84f50bf21c044ef80b883bb1af41b4419f96aa27a205dcbad17662ed402a8b871f0e15247e28ddf10060aac31f89cf12be22ec4e68e3b0c8a3f542d08ff7056221cc43c886f1c5a38d42cd864f033e29b45338a5f1776408c26b822705762a7c25f899f015a3bd405d80bd04b20a1c3288bc51ebe390c12989a11cf624e443e8b7d0f9e26c47368f491cea0c2c09d8362833f2ecc5c08bb5092a01544838bb3149a2bd421d8549175a21cc0b1886f10f20ac43338a311776135c11382bb0482028c226857b0aea160c49681cf039a067c6048baf16fa1f3c42b859303ba182c10e835f09461c4449a444d976621cc5da80550a922eec26b82b1175a058c24a82270482028c4138907149a10ec2018af510de21e44748a310ce611340c78b7d0f9e2c441b4881106aa1eec362883c889b2ecc4398bb500aa15245dd84d705622eb40b18495044e09040518a310ce6241c526843b08060aec4378879170e199c6368b7d0f9e215c22689710ada03fc28185f4889b28c43398bbb0a920f841ef866711d2241c0ee821d046a23542b58bab10a60f2c0328baf0b8e02c425d812709ee1b0405c43698d7e052c45643558a922eec26b88e9120e02e43698b6706be128a0eec549120e293421d8403170e23a406b85030bf202e45aa89df083e1c0205cca4d15622a9c21d818b0a9a100a02acbb3176a377c40182ab0c7e273c4af88bb139a38ec3228a311faa16845d68ff71e1a2e045c387cf1776408c7c3805514da296c5358a6915ce3f140ee82291cda21642da89b10cfa02e47a48e430ffa058c26b8a5f024a10544d08e79080e3bd427b8f5f1cea24e4328808b061621f42bd857506c6050c10e41dd8b4a015452d8fc515ce29a45358a6d17662e1c7c38b8120462eec5da87cf1e1a2edc6ef88030556273c4af88bb139a38ec5188fd50b4218fc5d684951fee058c26b82bb14be04941138415080e13140568ef50da2116c05e8f491ebe022c2bd8575043a178c06b80b30bf235ac27586d3047a2b340ee8171175e37c424c8585093a169c1b48e37089a0d4473682d883bb2eac1dc836b16560f2a045cff7102e07ec311866d029e38b42b680a309d638d404540b980aa296c7e28ad915ce29a45358a6d17662e1c7c38b8117762ed43e78f0d176e377c40182ab139e257c45d89cd1c7628c47ea85a10c7e2eb424a8ff716ca104417d82350aea205c311866d029e38b42b680a309d6058c26b8a5f1c6a101c77a85cf03ba26f411982cd1e9215e4475808b045a08ac1e5874d113d022e81184bf011602f405c8f5f06aa28d22d2c05514b63f145368bb3170e3e1c5c0902317761f3c5be8b791e1a2edc6ef8803055618fc4e7895f1176273471d8fd50b422eb47fb82b110e621bc7168e6d02c6135c15d8a5f1c6a101c0568ef5024a089c20a86d1133e209c2d280bd1e923d7c47c890b04a60b6409dc8451fcd01565d98b871f0e2e045dd8bb50f9e3c345db8ddf10060aac31f89cf1aaa257c45d89cd1c7619142d08bad092a3fdc09d8a4b149a114421d8055045239b433e85b51c5a058c26b82bb1c6a100c1ef83e10b3639e449c83730d161f7c0c38e43034e04944d08acb159a3d7c73a8561175635ac18583830b8e22542f3855b1e3218ac7a486530fca160425889c90fae19fa345cbb317022eec24a8bb50276292c526843b175a114402a85b505760f841ef895f117627347168e3510b239b41148fc5170e3e1c81187cf1e1a2edc6ef88030556273c71d8a311faa168431f8ff71ebe04945d585c70ab63d24314857b0aea24b4495821d1dea3c8c2f182d90c1627d4275467f8cba3d5c4e98b348c530f7c1f085c703f619b410e80a3046a214c1e5852e8b6b28c440b857512c1026e2e3855a80ab2ed424a8bb30276293457a843b14963f145c38f871702408c5dd87cf16fa31b45bc8f0d176e377c40182ab139e257c45d89cd1c763f5431f8bad1fee026c2da8239031e18a4716816309ae0aec1138e3507be3d7c5d583b90b8e156c02a857b0c461b1c090805b0662137a02acf49024a28c42d083c900aa24b44958ef51e46182c2f584eb146901565d586230cda) (ReplayFast.packedGroup 6 0xed4380836317890ece5d58f0b0b2e0d547a484b1071e01942fa897112d6249c49186b4871f2eac1aa8f49057e03747c3812100da04b47af89c10cba199433486631fde3f7441088911efe3dac7ab89c91e5e3c6477a887c86c7001c20f435586be051a134cf871e16408c2cb88951e323cbc4e4865b04d10cde0c38593083e2d544f542699e1615247e285971faa3fdc77a8eff1e2a3cac4e98f590cbe19943348637085a1da424385bb0ade3fbc7ee882111223dfc7af8f6a81832ecc045805506660cec19e8b870f9e2eac06e899b01fa0482045cbb300aa2eb45db808b14da299c5dd80c1170e1f3c26b817104d2131400683ca865f2eac098864b178903060458a671776296c5368bb700aa2eb406082ad14be0aec05687cf044e10544cf845b017a095412688f90766050e5d581310fe903065d98baf0ea237c40458a6720462eec52d8fc51e1a2edc5da80551faa377c40182ab139e18fc5d684951fee2e1c5bc8b7d0f9e2b9c7c3814317662ed40458a67177601543ed80c082870bec15a8f5f175635ac06e83b9022602e477a88bb0b0a3d244e68e3b02862ebc2d089f513e627c41e484eb0ff21d240a48e37030e0e3c73682d882870cbc0a14331975604b440c432f900e20143fb4187975e220448d4143975628c40c38142865b2b1c308408b9766022c05d4325845a025c12042df97560ee406e836d0462023c37c859501e20cc409042b58b121b62134cbe1153205c43a6869d162e086c23f859483bb025c047419f96ca0fd205dcb811775022e24a8bb3176a01545db8bad011608a45c38c6d0f9e21640cf8229176e2eb411b87db175602ec21d8af9057630bc0b18853103e0c544cd419f833e12545d98bb500aa2eb407180e103ba038c18b896504720a041e58595066e0f7c16f41dd94962b3c526419f97560ee40cf8a310bde1f644b2814315a9067e156819f092a321405d419f9496293421d816309ae0aec120881f07c2025c3a6899a828715d446a80db8cee0194099812081770ab452683171336040c26b81630481022e24a8bb3176a01545db8bad170e2de46368b7d0f9e03040ee8239031e02ec06680c517662ed43e78b87092a01545d6887310ae1274113808b04722fc407180e105020f2c3a687d1066e0f7c16f408b97560ee40a18a4b149a10ec0b184d70116207c18a839a817702ec11c8bf101c6038414083cb0e9a1f4419b83df05bd02ee05c8bab077202ec1dc8317082e266c06d83cb01fa00b409040bb949a2bd40c382691462240405d86770af6067a134c227055a058c26b8241103e025c3a6839a83bb259456a8a4b149a08d446a843b00ca077406e8baa83bb2eac1dc812101fa1be41b688530575067e49686b4830f028c2f78227055a1d8a0a1c3b9062e266c07e812081831f3c5be8b79170e2e045db85a11bbe200c15589cf0c7e3fdc20880d71c8602cc5d58d6b01ba0ee40898ef51176273471d87fd0c8a193c3288143176e2eac06e80b91e923bd41dc8f871e1a21cc43789a11cda39ec73a8939061621f477f8f190aba3c5432989c909623d5c32f83891ea6274c7958f2106b20e3c192832d04d20e6c1d680c08287050c07e839b151e0cba0a1ca8f108502ee24c86c50d862f1c2c98b410fed02e61af83ab0df1022e439816309ae0aec429822d012e0ad202acbb51766377c40182ab139e18fc5d684951462257c45d89cd1c76191402a827d0c5e18cc3188c5917560bec56a82390eb22e043e78865177639b40c7867d0116241c59287cb0ffa39e449c8373017215ec321892d12560f24305835f09ea1c042fa83c300ca089c4748bbb175612ec27b89350e2227945d780b314ed02e60c78f870eb21f2c57a843b164a390c2a48fc511d22e048118bbb0f9e2df45bc8fd50b423fdc0b184d7044e100c7af80b9014617bc2f5824313420a2c73a88d714de0c2c3dd889516ce13041af8f49152d02e64748907146219ac05c89710d8a1b0c07f8593178e25a45aa8ac91602279205cc8e914620f240ee835481172edc24a862f0c620bec56a8865031e2e045dd86330f9e08e45d5827d1462089c2ad808b0af6190c1e4844d0c15022e13e862f0c6618c462c82fb15aa12544328e6d17021f3c5dd82271756063c5db82390ab63d7c26b816307723e1c518808b1e922eec1138bab176e0ee47868803055618fc4e78e3b0c8a19f46b58a311aaa16847fb805b02420a1c05185ef0c7a090c71688331b020a2471a83831216166c2ef8a5d1cf239d449c830b06e6225432b8f1909621f9432e89c91eae0e247a989d31e563c5477a8efe81170f2c4e183310e9a04841b4852e80ab2ecc2818ddf10060aac31f89cf12be22ec4e68e3b0c8a2ecc5da80550cce02e42da8e2d1c6a166c3278bad024a15240b18229170e3e1c7e28fd50b423fdc26b8859017629b45338933097e297c54f90231dea13dc3288f5f18da1f3c73689b1011639e47a4857b0aea24e441f82fb10fa390c0a1819e81772ecc5c08bb3176a015433380b90b6a152426b8bad02c612544838a4d0876100c15d88591bbe200c155863f139e257c45d89cd1c7619147168e350b36193c1148a3116fa1f3c7368e7912720dcc296857b0aea20fc77a8e4310fa268473a830b06c6028c2f585e304860874145818701750d8e4838a4d15ea2bf45c38f8711d2))) (q (q (ReplayFast.packedGroup 6 0x18b2201c3d109ae1d821face2d0ad226b409243b398a2182a151c62f08210a6672b8e5905460a621c7c59f1c090dce70287ad1c0d0d9611983c90c190d8e31880c313f90cf653587d90c110cee3278372867319f41b943378c9e1942192c67d0ca10c2e2168338860b272432d430193923d6217fc9c91ead0bf618289ce85570aac4e742f59cf624e2179ce1113990b7e5388bba85ab1bb45da42b784fa270a07dc75b01f50a865438bb2851b116c5dd42698c660a820fcc0c312c5078e074890083c313cc49a41d1818620a20b8c3e102e1073e28b82b6835f2a145d9411b8d9a2ee2087c10f023505963ef8a610e261a7a080c167060103de03282f48183059c17f40bf80ca0bca05dc16705f9015606480c505f501365d9804d0c620152056c049025a082c029807c80ab12545d98bb5009a09f405d8055175a03042a48c6d0f9e0adc07b82ad044e058c26b899f015a0c941208bab01e6040431782fb0f9610ec15d81cf10a600b409080bf02c903de5d9804d1cda12545da8b87017603042a480550f9e2e04811886310ca31b433389070b2e09f42d08ddf10060aac4e7863f1ad6044c45d89cd1c76191433e80f71e1606bc5d9862f009906be17d808b0f962c9430487fd1cf224e41b98657035e0f0c380897112d6249c49183c90d6a14c41af84a2835f0bec3e5843b17563f144838fd51fee0ecc5d782910e2201940d385db0242059c096812b0dde10220d5cab30b0103de199833b067a0e6c07e812081832ecc0268863176a2e1c3e78bb704fa02ec02a80c1176618bc02640c18116033411c849d17560b7c1dc874d024203f41cd40bd875616e2045c2fb15a901365d98bb5017601545d6808b0a920134156816309ae2e043e782b7015a0c94113899f051a030411a88531756105405e8255049a06ac47c40c197662ed43e7808b0a92125405d804d044e2eb40b18055055a267c05682b7018203dc05f8165175503de5c08b870f9e02ec7af8bad09ae230c7a481251f0e3c2c6ef8803055618fc4e78e2d1c72191433385970b423fdc0d78e6d107e19f47218e4f1cca39e449c83730cae12c432e8d6b022622ec77a89cd10fa268478c8e751e5e0c2c4e48eff1eae3c5407b41af8a922eb40b182ad0176135c5c08b870f9e089c120809711863d248118f0b1bbe200c155863f139e38b471c86451f8a199c48385971faa16847fb8bab1ad6044c45d89cd1c6a166c3278ef50ca2195c25881af0a4a39b402c8e7912720e3a0d7ce2d1ad6044c45d89cd1c6a2e043e780bb1ebe028c7a48125170e3e1c8118c6d16f2377c40182ab139e38e45d681631f8a3f5431f8ff7175e1bcc0d78f0b0b42143c2fc84eb1cda0b620d7c2fb043a29340c7871108760f242ed81a708121fdc17e8ac9114e1a045a941ab82620ed43fa4165876a23e207dcbaf0b3202d64438716815b02b405a840881ef25d41c440c1809a2ecc04580bb175a01545c3833306761f3c19e84d702c60ab41138241175603744cd80f10241013604588e9176a241c5d980551bbe200c15589cf0c7e2eb424a80c11e162e1c5bc8c6d16fa1f3c7c38d6b022622ec4e68e3b009a08d407b816507861c04295859914ca38dc07d416597662ed402a808b018201347ea8b8117762e1c3e7849516f22df45d583551e9231b407b823501ba3e1c78590230a923f1448385a1175a3fdc58b8e6d05aa3bd40b281ab12e225ac3fc8f491bbe200c15589cf1ad6044c45d89cd1c76165c31f892b124615ac35a8a6501aa38dc2758b028357293453684d70989059677a80c31bbe200c15589cf1ad6044c45d89cd1c762eac78589070b2e168431f8ff70bea258c032858b01d6299409085fb1c6e3d7c09688cd0ab22a6a07dcf5f17022eec58b8e6d01f629b426b84c481f725c44b587f91702408c5dd85491f8a241c2cb8fd50b423fdc526843b124e248c77a816501aa185427584bb05b208c411780fb1e9105965dd83c90d6a14c458d88e681f7214c1b240f781862eac5c08bbb11d2241c5d786f312c616642b5896b12de109c494892507860d5435a81870b6e107c2c9819103262d54572404d9bbe200c155863f139e12545d98bb5011603046b581131176273471d864500aa1f3c5c38f0b1702408c5dd85491f8a199c47489070b2e3f542d08ff712c22c843fe864f009a39b473c893906e6195c0b28f0b0b2e377c40182ab0c7e273c6b581131176273471d8645092a199c474896116421ff43278b811cda39e449c83730cae2eac15f8e4301ba241c2d08b0f105202cc594897109d609a41858e7503c629940f681e103f2049c07d80f703a1059617d821d149a18241d983c30e0225c41ea892712460f242f6860b0a620d7c251404d892a2ed404586671766258402a80c116f22df45d580dd175a2e045dd85490f9e0adc6368907175e1bcc0268baf176a022c3338bb312c212540608b7916fa31b44748907161e05941e187010ee625bc19b4165892a2ecc5da808b120e03045bc8c6d16fa199c4b08b0f1052059403280b300aa2eac40d82c910e62a120b2cbaf11d214fc2fa842711020f5420f89df13a22d0429e832c809b0bec10e8a4d0c121c4421d85db034e0bac0b38b55081202d42258acb0892111c24b8233078a129c11d81af0dde0d8c5d680490472013401b81ab02c90d8e09083c3017e) (ReplayFast.packedGroup 6 0x2ee22b2c3b9078623a4213437186e215923b0c3710ec114b62968bac821304245db418383062eb227bc4f717750a861508bb28f5f2bbc5dd4459968e11621b1c0c706c50c7e066831e873f28f41cf477381861eba3a7c3d714da2c5425b46ab8d562eaa397c72f176915ae3a7856a879f0f3c5dd453d8a7a2ee2154c2a9177115b62b68bb888a32e1c5d94367931e114204cc36701311c9618b87728ddb0b243764225862a1c920eec22503b90c6618c88c08807100c5dd42a393260a8a1dfc795077d0a961528f7285370a6c55547f1803a0064108401f8046007c1084081811a00cc040447f88fe2ed23f5c23d00511fa659e8b43178d13f650084fc8fcb2eec52786d08faf0f5c36745b187b21b3a0decbad15fe15fc0de45198c4a16c405f431f975a0c7c57f85188fa30ea41d28208873f0f0c294839e8f7f24ac1ea8927029d0a967ba838705491ef606f80d3162a23ea3ddc19d175908365db831309060832371cbad0a331b943f4426f97560ee4031806c8487146413740cb976e2c64065409f813e090a370cbb507aa241c37086e28f5f244c14f88d48f5b089c47c8246839b2eb4156816309c230240e6465b8cb61eae60481fc8f5329b41eb8b130f951e4e5b285ff00e91dde5d688750e721fc204cc099011d1dce475894d067d1da631e8bb28ea71d4c5d944fd9be22ebc5d68ddd0b7e29421a4ca6b162a13f2153c3490d0a0a9c2d08f4a8ecb2c7448a47618aca203a245c48b09cd1aae15f864e869b0d3447c445b80ca14aa0d5c8b10355100618886aa82bb1c442694071855a1444038815d08a50dee2008bba83cb38d43fe8e5103c901e658e845a80e701e4039837a8eb70c5c48884b880d328cc5da406180c201a41cb475985d216922b2c95f0c7637ec52b8e370aca29e40a442198ade08623aac5c7164d0b865d6873905c11cd62bf8b070ee9157e1d5855e8a731f6c29c47319776135c1e884bc8e5f25c444b458d9c86163209dc13b1fc91c5e5d580b114ed074e0e98bac812f025c35c470f877a0ed41044707946207ea299c3d90a651bfe1e180b317560374099884c8b6f3bd42db446b8bd611aa10cc6390ee218f41854215976e0d046108346842338147038219175a16fc5d7821504211bb6059811c8dbf21cc272809f056221d444944e189c22eb236ecbad055a1efa226c8e9137105264af863b1bf6295c2c28149089a38b42b48125136d1b6e2be87f2880313cc200446b946215fc335427b930a09ea22ec63f00e10ace23585190566117235cc1630d71070e2bf853683072ed4518857f0306231c0e141838c5e21d4353868d030617420e1c1c30b9d027628f809c888b056c229435b86b61e4a045c3b7011510fe21f8445026102560c08095067d196e164865a8db321245e346cd896219721a9c51106a623e2355c8c104350e6614083988bab21c437885d48a5b1b6c5da410994a614b41a88109053a26b2351c4f10782002234fc7230f39175e3d185d684c7098c5c08bba8cfb2ce426e4263970e098a285c179122913de527850884c72e041eb8bab0c7a2b6c131836b034a2ba457184f704c60c4c31e81a517560ee403180dd1336048407a89370cfa0f2a27bc4f70c7a142a27bc69f09060c4c09e887506de18bc31886cf176a15fc56a8185154e13dc20a469f8d3e171c33e469f90ea0c4c31e8aed0906119456d874517560ee44f786cf0eca2ed4387857f146e17ac31188c50a6d1a2e5da8a31109e2ed233fcb650fd5098e31e84d7098904f647588e9041901c62888071044101de5d58077027909461288263048d19f6111898c8a67086c299898c885f28c42bf842e828b14440a288f884cf099c12c845284230844110427f84fe27847bd408781f2021a1f9c3c307e50ece26e83c90765198e3988bb48cb705e43c482d282ef0afc0bb4173845605ca13dc989178d0276189870280e30274038417789e605dc13d46519c6a2094407429b8bb2295c14d82f28113058422980890815193e5d5812b11ed18fe144863e8c971c1c36f430787720c1a321cbb50afe2bfc4b285ce8c7f0584229405580aa078231ec52117022eea315cbab0256228a17ace6105e9126643e84988c532be44838a4c899b18c4266413d827a0882308c01b0c21185664489768c23006400e87768c133cbc18245fb935a168c1fa45db810601322ddc5971ded16e646982ba8b6f2edc785859708ad0a8634682a08b4f242c11d85228b4b2ed45188575085d167e5da890705a9162e2c5881c8a8f25942a3458b919a1bfa270c2ad0f791176270845c8b13279c63e89e4805f00bc01881208b0313a459c84c48adb2d1c154456b8b322352154c5ed05510e2e7bd838a8abf0374428455d912a3c62118ca7d0a45023e118808e86430c845d7454d93ea1b722a5cbb707aa1c842c885f489a71aac397448789a6121a29fcb5b09ee0f3a29ec5eb1579140e5d787150e6a18642818232868736041a18d7e8a5f053c119452d9e023bd420843218d5608742cc888705a10c2e185832088b71c5422d450f8e162aa2281c7a90f562f1a266ca310aea205a253c5ed0bfe183224ec1130b09126678c84979e5e0bfa1e7c35f079d121e266813088ff3bd4208445b96ca23a448a444d9c5a38d42ef8a5c888f3db47bf442d8bea03bc2e644118b0e294c55285971e1a)) (q (ReplayFast.packedGroup 6 0x13cc558426f96261f3c5c084bb16ce13cc2a1405d97562edc5d7826f00b9276e55c893d02491a4e1d5869293a7295c3a381128e772c1c39d45d580c6108a0bec87502f90d5e2ea8bac869b0d341ab851086a7296448f434d869a0d4a29ac95f0ff90c465db83110a6a086a1f1c4f3044e0f8a4e7cbb50afe289c2d4432f874e0cba4e6ce43024a392c17a41138226295c17988dd0939272e4d28dfb05e624744e4cddf0939270e5dc811b91a62d1c30a811a9237190448d49b38bbe257c32287fd13650c9e4d2832685ff3cc417f43019e620c02182cf310609225679783008ca7225432949bd912a3c6a43ec87d0ca526e643e8f1a901f398c40742fd85fa38e24c6c2fd1c75002e17e800a85570aac71c495f855638ea2efc2ab00150e0e1c185de8bcf0e0c2f34935870638da2ecc95f0bb118ee4af863a8227044c2ec416f875605ba375cb071371189e06a86ea86e30dc431343cd879a2eea0aec0cd02b92426516898c83fb2c540fe41c183822ee23aac755176906860d0893491a323445d546558caa2eea1fec3fd176921e658a887890630ee45d544f989f22eda084c10917690d8e06283628aab264c2aa436181ca0d823b9c5ff10610be617c8bb4802f003c00b4367921e0d9a063c0c70ee50c7e064831e8ad724242b549b98de20f6c4698b4715151dd61dd84dc8dd71c8c3758774936f17bc402420f841e1dd248dc645123526ce52c83389237246c19c49a79c86049432349a5822618ea4d1ce43024a22ea4d0cb670775263e17e8e2d001638e432247bb84c61eea2c6c039044115a62b4858c8b6f16dc5da48a1975a2ed431681bd114208ca4c6c96d0d7e18021b0c361164d204651888109207240c5d649898626266a4c2cbab077225324bdc9f5029616224b4cbb7083e2f1c58685f692c703bc4bd41fd858212545d781fd181221e232dcbaf059205e432d489382e21d32403c46d0d52119231fc2270c7d1b561e1892e8d9f1b3c403414d91460532245c2dd0786122a1e0c2c70782224a2fdc22b0da916362fd858c810f0f140788086929b2eac0318716802b00540068a4f012d252e5798bb48a2f145c1d4839c86530c543a6885306510c865d78b1d06410f6635483d8881329bc2044939815210120e0cb47142d04fe09f81c09147228c29548318bda20c44fa860c821f2ed42bd810f0cd518b62bf814e885b2edc5da8971085901465b38588807300e40288120898f268c5dd43e389b6147c1f184c68913294c55285450c5900261e0848900111e3e5dc89910f1d0a6e551829a8eab28c439744e386361d54348424389c60abc1d48242926b0fb44fd47a58f4a19ca2e8cbad018e030c58385770ba124ce1b78991097924c65da8a3111411eae3d582d292530fb41f585c6922b11b448a492186262eec368835f07da0fac183491f8ca63bd443e434f869e0d32083c12d0092041a48ecbaf1be216fc45f491b83ca296217ccaf911920be230dc1930316186a48bc7950df10f3634c83cc922b0f5c2dc480182f21c4440044fd89fa179a488c5710b511fae5da857f10ea1a2c383896487d31fac152417387d205ca1ccc3ab0731195626b83d10c3d194e32986550a8a3c6244bc90711d20d9c44b49018546022a47dc3b901ba137a132c25f04ca04722c2c95f0b09196632c860a91ef0ba430548e795262ed232cc2e90cb1137e3a6822509bd152e5db89070a951c865db89070e41234603183b9052d231643e86571e3212c452248c1922e203a149c72f12e215ec1494703862e241c4888703176d22fe6fd8a5691432ed42bf88a091072ed44888bad176a2bfc44148bb9c9e39920e1caff038522ce5db8f0b0b2e298a441cbb5144e15fc51b852d11051ede7028e070f621edc5e3469f8e721a7a094c1290f392146189885084231f1410846778bde19da0a4cdf3175e2eb46ef8148915f2c5445f486f90e621ba456c2e90bb5229e5c08bba914704342fb477784661bec2ff882a8a5f2eb43bb88750afe14ba44fc381175d225e5b282a3081d214618b88509127124c00446278c4e04944db4879892a22ca0a4c7790291023658a838080630234018821a87fb28c41fe486f8bd219d22f9c52d04650bbe5b38b5b0c3d09462f9815b04a10b8e17182ee90af26444ca850881b31f6453580d89027135c409485194962ed234dcb6716b61a6c5dd484f843a1f542b5484d86b60852149cc790b5105ae0b58292904f3d4c1188a52802f056c00b8a4f09ae209a423cb6716b612ea3fccbaf04661c8c086861a885f10bc5da42938ff2000c14982208a1f2b3428744a78df60f24253823280bb01745db436794d20d9a422cb6511d22aa2101cbaf04062f84102477d844e114a108c77d13b60842421c02900060a9241ec31d108d20d61f683ca87b3086c1ec89be905324ac33545c3975e066c15f80590b850dee5dd84d507a20dea412c35f177113e62cc84f88fcf147c18987e69037238c09d45d1975a1a9c2e8481996ce141a408c623029e23122dcc2e90b71201e1318bac8fcf0d7c2af4785855a1e12027c04f043513f64af84fc813f139404f43838fce0e0c5d645098a122eea402c57f10ea19da17ec2fd1c0a0aac4018ddf1bba303470347cd975e2eb410787cc8fe72eec5dc835f134905be0b78bb882bb03140ae458b977228c42c543b38766) (ReplayFast.packedGroup 6 0x13631e8b8116fa2e1c3a88887162a1c5404b83b9018a1e740db819108462d9445a8bbb154e076c55781eb11d60a3c37d8233040205fc0a8817b0f42089c026885d04fa1a342808985010e08e42bf83cf0e9a2ee419f899711ee176a026c67510820ac44cf8bac808b29b417d82a313622ee201fc63d17022e1c38a8b15110e2eec3a880cf01a61cdc022804d17560ee40888751110e2c5438a863d17022e1c5da8bab012e0ee40228bbb009a02e45dc811f0e6e03b45b280ef00e62a9c475820d01260c5c381872507360db4249847b03ee07b41d6832f05ba03d401f826510a61d5a088c69f175a05c44c284de81272c5425b8bad130a05c447d407395ce2b642e6404d81ba2eaa022c077176a2e1c5c08bbb0c7a05a4022891714622092022c63d17022e1c0768077011205a40888bb50af61d444438b150e2a047c06780c516ca22d45dd894b05d2053c5538aaf11d601cc03280ff008a2ed42bd885107f620c425c83471772262c469894a808b2eac094862f10ba1a34269866b0472059c3fd8093009a0112094cbb50af61d444438b150e2a047c4a582e9019e1e9433786730562028c26b830d048208ac1168093116e01345dc40738c7a2e045be8b87176a01dc04480c50e2a1d444438b150f3a06dc06780d30d3e2d9408f857b029e2abc100894b05d204445bc80730252214402240738e2a033c0698b15110e1a7c5d687510f3a1ecc08b863d17022df45c38bb500ee022406281b70af6047c4a582e90222000c06888b517762de4100812917720c0c1af84d509721d6c46c88db0b521e642b1868115b20ca456882370dde134c03980bb0dbe1fec33541698ea2221c39b827d02fa2eac5d680e501ce14920a7cae715b216a2094c7b3022e1d444438b150e2a047c39b80d116ca22d4151849f081e08744ea82391756176c4c2874d0279047e086812882230ee45d5409392960ba426b8317061e0c543a687990796293c0498408809b1d4444387371302033c1cb833f132e0f2c0fb81ed009a00fc57f88751442072c0368408818b2d9438a8b15110e1d4441580b30c0a17fc5d582fb0772025c45c82bf023a09f407280e702fa14945d6408981122e045dd80c5046a1d444438b150e2a2eac04b80dd07720db431e8bbb10a6021c20a40c59756022411a8b8717022eec31e83b90b2a0c3c5278751110e2c5438a80970c7a022406e83b9170212ec043409780ca1752044cbb512262eac1dc8751116a031434686ad00ca08d403b8b65110e2e045dd863d01120db41b5835f0796293c5dc84cd09ae214c0ad861f012e1f24158824704b1025e5c0863d1776135c30f808681132e1c5da89130ea21ab403285750e2a2c544438b81177618f41138089029e0ac443a887309ae2eb4260899f04b1022611a87ae810f09c413c811c80ef2d9438a8b15116a2ed44438b8717022eec3a8863d04521f4c3f087df10ca216441f8965046a025c45a883f0fc22ed43ef89650ea223545da87510fc21f7c4b288b5107e219415a8b150e2a2d940438b8717022eec1af8bb90b423d247af88b5107e08d41e5836f176a1d443f087df12ca219415a87d310b239b411480ed1e1a2d9438a8b151faa221c7c390230c7a29b452d8ae915b22b747e28ff709ae056c30f88d500ca03ac5d585cd0772022477a8e2d0c8235ac4d282ab0c8a0c940328bb50f02272c0f28a5910fa25e4258865d0cca1c1441088911efe3dac24b868906a2099c13882791022188c08f823d00ed022630c85370d4205a40fa81f1022219fc3ff8a9f05d228c42e7408783b60b3455388eb170e2e045dd835f177216847a48f5f046a0db43e98e2d10b239b411480ed1faa221c811863d00ca03ac5d58d6b077226941558195139618640cf876f1c6a08ec40880dd02420ee47168641162a2ed47c3812d036a008c044898909ae021a044c94f15e210ec26b8853011106d67868bb50b4e0d0477a8bb515f22b6c7e28ff703690d06578884d0b99025e04b86ad0aea01943d7814f97560ee4072891709ae053c44688b90e2d025e11a8bb512ca2eec26b84bd0f5e1d3c04b8bac836b156416c419597560194475835f177208d41e5836d162a2ed410684b715e22eb421d88530d4216e40b481f503e22574088cbab077223ac09e8341072601b41ad40ed916a2ed45c08b7916fa18f450c8a6b15b203b43f0884e81db2ed450c8a6d13fe2ee44748b150e2a2114483888717761d44500836f0cfe03b44748b650e2a1814497882b13ca250c4ac81950b9a1e7408883c881db0bec2cc879d03260f5446e85cd145203b42b881af046606d40134a01943229b45dd84d7098927fe5dd835f09aa1312478c21d053e23c22f4c6c10bd219aa349c69317710b865d6887105c127f63ca839a83772ed431681ba93bb3c042c349a993ba2eda15dc46d0575242e2f383f710760e3a3a9cbb7163a26a2142ca3b050906a60d48753175d05f60be8bb28a47148c5da4837921620da4fdc60913c20c121aec0e106b927de179891d1bbd27be2df849d07ed272e6f889ca93d308441fb49e7892e0bfc4f0c5451e29277e5d583b906610b9e16482e6922328ac3e089348b07160c5da48dd976a0f5448885528fff2aa428787fe8bb329b41e88b2485e7176452b82f311ba16123d5c7ab175d18d631a8f6693bb28f40a6454396ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2eec2f780770f1a21cc0b8814706da0dac1b783cb033208d40cf839307222ee4518886301fe17bc03286ed05ee074406b85b305f6063c44e8b7d07921b4c3128151035a18320d8cb1311d20b240328b65112e2eac07584cd01ba011409982dd09ce0f0c512419f80ca1a744e389371755051e1168bba817f218c02e8bb517022eec05f8a6d0f520f7c1f08b87028e2e0405f805d176a2eec3d48a6d00ee0f841ef8873033606645dd835f0592019434c84bb04de07840c5810a828f1e3403b8bb500ba2eec1af82c910e601945d585c70232089c4838bbb06be12ec13784f109da07840c58179040a1f441ce83c30e1e1c040e787be82332eac2e38247060d042e4838bab0b8e0264058811d130a1efc59140bf97022eec1af84d5098901b62ac89c111460f0c03640b79e96125a057ca530601024e51c890880ef01dc5d6805d176a21cc0de874515fe042c04980af06be2ed426a805d175a2bfc3a287a914861312057cb811775024e5dc8a3101262eec0de8873175a1d1457f810b177228c45bc85ef0afe14dc0d8831f120e0b2403280af06de1b4c26e83b31682231c3468045016e28c443a85290c5902de4bd86c104260b7420f83c30e0102be5d68aff0e8a1ea40de887302162ee451880930792241c2bf81cb0b9a154c08c80451282052c4f18b670611024e5dc8991016d01de03b8b81177501de02e895312922ed45d680770626098c5dc835f015e2ed402e89531292024a057cbad0afe2bfc2d4879507422eaa049cbad15fe273a03bc95312b62eb42bf874515fe12143d4807712a625242e6407797720d7c26a84c480c30c4c367405d970e218c6368b7d0c7a2e045dd8bb7176a1e341648bab077201841898aed15b601dc0ce805d01ca039c2d84077976e0c4c5d583b90f1a21cc5d680770216098c06e8bb906be25f44504061976e2e1c5d583b91cda3e1c4318b7916fa18f45c090231e1a2ed47af878d1be6002c6b589a51bf6274c4c68645059201947fb806101ba03946aa80af0ef2024c030814681272ee47a48a310b4203fc08d86b70b8a02fc7e28ddf03662b0c2d5849d0a32113c51581b50b3608e419e8a590e9a0f2419d891f033e024c2588fd51afe19743b086650aba04a442d41b5899a24020a3cbab17022eec1af863d01ce03940fe40af81ba039c07288630c7a2e045dd8bb5175a1adc5dc84d510a60d7c2624061976e2e1c5d583b910c631b45be863d17022eec5da878d0592019437682dd023a01dc0308246812721fc5dc8a31036a1adc2e282330f9a1b2c4da81ed015d018603083fb072e12e41cd899706d62ee407e85e1033213340be4077859201945db8bab07720b744398bad0afe2bfc08585370362146413d8317028e07d418f8bad176e1adc5d583b901ba06f42098baf017e01dc2d587d3012501de5d68875037a28c43a28aff00c624c429682330bd62014099807705b9051e5dc835f028e094a13dc4b907362ee407e86b684a7245c4504247930a224a06bc08b076e035a0cfc19f11e907f65dd84d515a505f65dc85ef10e6022c11c833d07960a1c2c1893682db2eac24a81fd012a06040b6817c848b02cc22642419dfe3f740f5872884771574094417f9dfe07aa0b5cfd51e923f147af8979092e3dac7bf817f1122294c4108f150e0a3bfc7f28fe7127a1124565816a845b135c262421987860ee4380410b821603bc29b40f9945603e2106ca2b1571080611e883683ef20ec41b41f5975a1bc420941f197022eea0f6c97f15ea2c2455f861283d726f44f34045946201120efcaa10b39072e5da83ff0dc61a3207fc0ff01de0112088cff70b2e15244ac8fc51e1619944bc8669092e04420dac6c110dd067e21484310f5505765c09022815f222c43f853a80971b940ae403b975602bc09584e6806f00dc0258120806b00d401d8120832b2eb410d86a90db906466f88baf13961674488417f97723d242d08f53143d05f6036858c82f7390c0928a5482d3147c0e241518d82052c1f98120829f238c27586c5027504a63f182fe823f049432841119ed6208c10c40f99c9603de092893c81eb059c48140ed9c5a276a062cbad160e1e7c39186db046503065db88e5114502ee0508378816f19f45dc4093859e0302044cbad126217ca03bc2c9035d013677f89b8808b21cc33b403f976a2e1c5c08b7916fa18f40768077011200fc0268093011218f45c08bbb044e0112049cbbb110e2c545b28715176a03140ed86fb044e0e14119817b107205440bf8aaf04020a3c55388eb00ca22d43a88bab01ee0ee42d584fb059e024c57c8aff175a02ec4cf88f10c5e283a049c111062e1c941a380b704f6024c55a843504a603e43d0860113aa14541af84b904d2128c26d83a10f9214bc27883a90562058c3d6409397762cdc04980dd01e9024e5dd811f019218bc06086750126104a08fc21d09a608e405d86fd10ea11ac5dc411187722a9c4758aaf176a2bc44c08921042a18645dc827b03d6154424f85fd13aa234c59b87f681f30ee406e83551336265c3ca851481eb265c0ef40938562267a039c4d5098901365d5863d17022e1c06287150ea2221c58a842316ca2eec1dc8097009a03740398a6d010e1052039caa703b623ac0908265051e1bec1068093062e266c26b80f101f20912026cb81177618f40268045044d) (q (ReplayFast.packedGroup 6 0x9dc3d5412790d621fc416861c81e717944c987f681d70c4c2af40c1844e00042798b810ca901b63c983d480bb00042798b8107a21052000c63d00ba18bc318800100da2eec3ee83e517762d6c2e4406d80ca0174319827d176a00040758bb711d2165c78585a11ebe2eac15f8d6b134a3e1c0ae862f0c6228c42f78fd510e62c4c483889705f60d9c045829f067a03046ef811301e6033c0018963114601b41e18e6d06aa3bd436b82d51e923f1456d81b081e718c4317808b067a0c7c0758bb717560afc5c080f3033a0f5c0b4846d024e0ba4041846510020c7435880550311049e1e48a31024e0d7c1b783b2824f16044bb40f39ad6377c0758bb7162618cc13e8631112e18bc045833d063e0bec5bc89071ebe2eac15f8b8102ba28c42f788731fee18a45268fc516fa2bd4736817d01be135c0798127078628e416e811d0d8202cc26186d906c9049e21d8b7d07922de45db8907146217bc4398701121224ac0938bb711d21af40a583f112d1049e3358047039903ce5db890716262eac15f8b17098a0f7c4298699016217c40938b2901e61b04414417d976e165c7858113134a26cc32b895f0ffa29643bc8907162616847c38a3104661a3c56283431dea239c4bc864d0c12355432e83450cca03e40ff8eff02fa3daa0c4cb17097505f678a80ae81830c7c439857f15fe1cfc3728a4d041e0302075c27d17560afc1dc82dd04fa18cc4c28bab077218bc3188a31011608e418f84f511f61d3415b899706d606640be405d83da18f40cf8bb5000201744398065031e06240f981af0fba1f643ed808b046a03ac5d58b17008a037409984bb0242072c09341f3976a0004439805d06ce16d40d741ed97022eea0e5c3c3048906260c48bb50002067c483887316f228c42f78065175a1adc2bf8aff0e8a201429b8b7d037223a45d580dd0266048409383c301661c041f8841e83132ed4000887300ba01940c481af0fb21f6c04580eb023201120cfc001176a2edc02e887300ca0d9c0c481af12c203ac0228118831301740008bb510e60d9c2da81ae823320bc5d54111957203da085ca27122d000631e8000820312247a940cd863a20f449b80e70b060fec33640779bf6274a000c0010c5e1f6c02e8873035d0006393800100ee2ee45da835f0a920f5c26a8b81098901de393800100ee2edc5c38bb9176a0d7c1ef83e103ea046203bcbb900ee2edc0f6407784521f744d840018002219400087dd17761f4c1148bb906be12ec27684f10fb22ed42548965108e26c45368b8710e603340808b1305d606d452681790f16181c38f85b317560afc1f083df06be01940858853033208d410287d100ed04061148bb90fba2eec1af89b107c20f7c5db8118819b00045da87ef0825030603281790f161fb2019c18915ad00060198bb900020d7c26a83d717021312019cb811775000610c81ed176a084c4838b130b2e2ee45c381cb1fee0174439835f09aa06bc13e863102ba2e046b582fb098a293457f8e6d1bbe044c00083df0bb20cf40198847044d00ce0668d6b134a2eac15f82fb1e162c4c4748fc51f0e3d7c7a58bb91faa0194553834902f203041e187c7033e3bd401985c3040a210c105806d03590306451814d05ee1fcc2d685ae80032ee41af8001108e089a000c87300ba2ed40d7868d000235ac4d28b13120e293457f8ddf0226257c7368afd0bbe2eac15f815d04fa3c2c47485970ef23fdc7e28f871ebe3d2c7ea8065154e06d4558878b1be61274515859b14b2040400180c100da0f0c0cf81251dea170c42182d882033d2c5da85971e1621cc02e81af1ad626946ef811312be1de43c58df3093a28ac2cd85df0c8a0cec32b84b1170205743188f5f1faa00a417b865d0b5616bc27d82cf0ace040430388150222153c0f988a4822300a45898f871ebe1c842758ef5022108665c08bba84272edc0f641ff9faa00a42758a4683db07b45dc8b87039605c41af81ff061e04620ffcbb900ba21cc13481ae83db2e045dd41cb976a01744398b81177613541af8bad0e8a2bfc26283df07c21ea45db81cb062a02fa0e5c269035d03e672180f8836b23a45898ab103160baa0a9c15902a506ce1128b1683633fdc0d6c53513662964462419f82e21c5c10d418f845206ba0a8c50b0fd9051e08d85a305e9046e51589cc81ff0c4c28f87d680bb217c02e40bf9756171c4c2821a80bb18f402e407797560bdc2e3810d04320e7202ec861028e02fc5da8bb9023601dc0b88a3101fe05440ce805d07ae241c2f7887306ce063c1b6836b06de2c5c3488807033e020c34682e9067a1cbc1d9418f977205c41eb846d033a1e341648065098a160426484cf02d6020c23281ff06361a445d580650e1e171c38b416b977228c417486150a2505461eb878f0575051e5c08bba81ff03fc5c0840281ff017405f8bb9170e3e1c5da8ff702363f142d085ef1e9201dc3bc85971ebe35ac3c68df3134a37ec4e9887317022eec81188630362390c29a80ff02e229b43d483df15fe377c736849d14b226cc5158e4b01ee194c258865d0cca051c1b683cb0332067c3a68ef51e1605aa0a3cbb917022eec8118f870b42165c3c68065028e3bd40b58f0b06660c5432d869903c212ea0a3c1710b2e2eac7c38bb90b420c1c7858ef502d503fe05f8bb9176a017458988631702) (ReplayFast.packedGroup 6 0xaac1e081e504be3bd419b8f0b0cae38d44e689790c123f547218e4b024a241c3798f871fee16846f88f5f1cda077a1adcb1916ca23a417d88af07e21f2a0efcfc50cba199477a8f0b176e24f477f80eb1e2a0d540c4835b03be1562203cbaf143203ec17d42898a1e1292088cd6b13b604446c08d7f10761b041c741978512065a145c3c90b15027e145809e87e72ed44698b07085d0fc621e876a87d304947218e2d1aaa05ec4d687490bce242c06f856085eb3f2c17a411181ee04443e0815282d716640b543e387c623bc5dc816887cb1b2c01343e3976e2ed45d785971dea3d2c7858e2d078238d431d82ab03ca097c73683250cae12c452c824517662e045d98e6d177213945dd822706be0dec014cbbb044e04945db8bb5120e3fdc7a58bb9170e18f47c384a3111a3d7c5b386f3143206d41498e4300520e247258f53127a03aa1e0c63b13ed0e7e4c687fc872326b41c842cf912226bc32f84ad0cca3f2433d8fd91fe20b3a193cff7064d0e46291845686b73f140c4872b0ab222443f8801b06660fdc529835a870b3fbc7a9893b06810e0e39e894e869b0d34179437f9fee15ba1bcc4d5113509ee7b9838704f50d062ab834086c73f247f78fd911560d021aecbb5120e1bd21a0c24306810d6e4d6863509590d5644a835504310d5e30489fb06ab165c42542a79dea3d7c78585e7054e26b43f885b707d226aa199cfc506650d4649183b2869f2eac06e89de808b2e1c02240f5953e03d4203434d8e8e22fa020cfc51ece0b1c4488041135e3f2433d84ad04963dd41858a07068f08a44868790859f092c167434184520c2a19fc1130e8e07ba13dc17f1dfe0a4c78a86650cd2092c18582290ade3fbc4d788910e5609ec7ba8f67140e209a199cfc900810cbe258824503131974395866503110c9e1258fef059f0c2c2b7822880db2edc03685f680833f1416787870ade08a41858041061b19ec16c84611fa90c0e7e482ce86033c2c5db86570b7621f217fc6871fd90bde1bf867885eb0dfc7ef42d9904219e2167c8211fbd0b1e7b68f8085273dac330427b9ed63e02138c5df0c8d09a6320864684bf177c322400b80161912125d0230c6d090e81186388453408c3b841d1895e22a201dc64f0075070e17d88f080971f64025401380260d720d9c0e90c4d06b63ed81d083430a4c5da40bb81762ee20cfc34f069905ae318827a82d305a45dd415381820e0a08cc46f0485035e11581a0819b24641b140c185e624d201dc62b00760f0c22d40ad83862eb2022c04517022eea047cb130f9501160228bb480a7014c2454045975603740a982bf06ce01141dc806305ba04642f78a3101fa023c12381b31331023e5d6831f04d1017611384d70495011629080d71cda023c5db88e91626241c0a98b81175635ac77a8045177605a45dc8a310bde03fc5db89070a3e03041eb846d033a21cc58983670bea25c44b582cf08ca020c174816b0b020dbc58b86b5019a0cf4346404580ba03047fb8f49018e17d4295897112e602b42ac819f06ce2584589874515fe15fc3e58a6b05f61a3402281d0833f100c7858bb70b2e26946ef8113204616847c38fc51faa225c7af81ac808b1bfc02240d7976e23a4589890702a60d9c5d68521063e17bc51880c10d1a2014063852b0dfe258406b40f184e2097c25f405d976e0d7c1d580f100ba0f4c1d04153833e054c5c087cf17720d7c11280b901c207f20cfcb810f9e2ee41af83ab033e038407181fc833f1c741ce83c300ba0f4a0a9c7cf17720d7c0a980b9176a2eb457f8b8118da1f3c5dc8bb70f5201ca0a9cb810f9e038407181fc811f2e1c5da808f033e054c5c0854913862edc1af82250f9e02e407081fc83df0c9c52b416d96262eac15f83b900c605b20e0ca49133106de258865e82fb066c49b4153970e067c290822902a62df45da8a5b175a2bec0cf874510e21bc438d822717022d1c1ab83670ba2234c375873b12c227d42f681ef156e20340db85510a9a070423380e302f908a60cf8521033e2ee41af83ab02a61be407080e3148607f20a9c08f176e15245da40f1878628f41aa40eb976a3bd4114408f811e147c0cf408f9756067c1eb80eb011e03c45da82c700ba023c41e815316260f2c2b28b870b2903c63678bb6811f0b1c41e82bf01ba0c4c5db805d02a61a441e580b1011e0f4c1e1839f01e2048a163cbad176a2c1c07588d304c610bc5db40eb97720b640008bb5033e0eac1af80eb176e0b1c1cf88e9162614aa16cc19f17720d7c1f142c7862e24141d0400989de0b1c0044153845e054a167cbbb0a3e0f5c18e86b1162e14220e8c62f03a10b361878315017d0ad628e84f10781053e40d86bf029d01ce5dd835f00e50a3e3198745110509ee3a1844284d31a3440242538016269a122cef5176a2edc7858597093108b64f489ac84533bfc459420f841e2eda02fc58300bd086644a89e10601084e6c086c71afd083e1ea88df046508167858bb70aba06c20ffcbb707622ac4553818b0f7d013e3a6804e83eb39641478e5683e7008c010883683db033c06885228397037c07485228037006400d883681e72ee41e480f28363125c2dd817e833f2e045dd418f9dea11fc2c38300821b17e42ee853881df043407785d283132244811870c82fb0b7c07080b882bb04c4245414b84e2))) (q (q (ReplayFast.packedGroup 6 0x4f631d8e2d06120c9478682ab1176296448f89790962062424b840f106e392c41d8129867e38d2044cbb506c60d9c5188bb310ea15fc0fd8c6d176e025c0de82990d1a08e41668bb515fe2ecc43a857f06c60d9c6368a3103f606f414c868d030a060c13e8097176e2eac0358bbb1cda355431d8e2d055635ac6ee811303ca2964056833304c63fdc2d08b871f0e2df45bc83091dea0c9429083b900c6265c7af81f7092a2b8458a813d012a24c40448df30422158433f8153025107de7a48d550c7638b41848ef5064a0aac6b5811303ca296448f84b11e1a25e471a8bb7012e2ecc1318ff70b422ed457f857f10ea01ac7ea8fc5058e069c2b0834502a6103c0c48fe5029e112c224846b04221c8c4ed8df303ee0a9a14ccbb5015a28c457f857f0c5a204414c808886c72ee4199c06b17762ecc5c38bb717561484199830f062a1f9452783e101350cce5dd835f170e14841dc84b901ca039c0fe4299883a2b845738965030a069a09cce2d022638d41a2815313b624f409c8298803f192400f823d1c5a044c71a8d5513b624f42c283451c9637cc2b082db1c861c5458a88e116ca2aa211fc1131c6a392c49e81f480df3f144e082a5031101ae5c08bb28087202c021806f00d608fa0cbc44b032d025e04b863d17650c26155825e85b736046bf85610d920f92167c0650b7909de2088a5303ee0e1c1fa4219959a169a0fbcef51dfe3c540fb41eb9ece010422382ce82230e941d1409783d6025c08881c483bf3f547e2821905260624332804083b30ee42e384b882232e045d94097940a10a45d98b871e9218ec71682ab078207947368a59123638d45d781110b7e37c40ec8ddd0b0a276c32984b103be2eac1dc8f8717663f546b58a05177207ac7e281250a0e3d7c2d0865d0cca3bd477f817f0e5622444d7867b04261c544438bb50afe21d439c8bab162a2bfc0de80ad012e0b1c408827d010d084e77a85851faa3f147168e4302f611fc1098f53003607b47b38559095a0d8a109cfd51f8a161c1098fd51f8a35542c38a531ea63d9c2568fc91fb21e1c1a08feb05fe3f9c3428acd15960ccc341421394a63f941c241d983d604445d98a0517760f5c4ce82bb05d22ebc5dd83d7162a21d439c8bb9044e141c42b8b67176a28c42bf8aff0a7a07ec2e985cf0c862bac388861703b104460f58a0503be2eb40888bbb133a11b41eb83130f86251420d8308822304445c38bb282233d246aa863b1c5a0aac1e081e51cda296448d8baf1c6a37c46ef8585175a044432984b1140a07ac0ef8bab17661d446b58bb91f8a3e1c1dc8b151dea3bfc0bf85a10cbe199410988870e2a025c5d58bbb07ae135c1138507098a09dc043836b06da039c1ec4213977216845da8a311dea3f545028bbb03d60f5c5d682bb05d237c46aa8ddf0b0a3d247e28e2d175e390c1f48125044e11fc7af88571ea61cac29e8f67112212b44d78fc90cf63f643c383411fd60bfc275868504261d9c16d41f788fe294c0fb856883b307643fc42019dfe0802142caa10ac2001414242019e1a3c541004387847a072c2b04231886208c20f5c1eb176501067ea8f73070e16843a5804083d707ac1f181df080600fc5d7443181aa15820f5cbab07c6077c0f58431176507ae0f58bb288632eec113807307720d841f0874d170e1bf20f5cbb503d615fc5d785bf177228c42d083e30c7638b415583c103ca097c71a89cd0676390c7258ff71be221d45c381fb1f0e3d7c2158e6d02533c347a484291faa04947e28e2d1aaa24f432984b10aba04a4153818911963f947f3817b15962b342b0859d1ad510ae57f873d0ad60bec04741eb97662e1c7c38e6d07c63d7c6f88ddf0b0a2eb45dc85a11e922ebc2148fd50c7638b415583c103ca097c71a89cd0676390c72581251fee3f1449e8653096219740f5818907123f947f38f5315961124458817b1e0211fa0f5ce2d078238d47218e4b024a24f46f88ddf0b0a2eb47a48baf0c760aac0f289cd03d63c041f48d6a885310ac5dd440f892e04a40f9801b053a24f21f8c2c9012d08067168d5514a604240e584fd0ac220ec10043e397022eca16dc2db0d050d566c08d7f10761b04118434780ca0a42199c56105b50b1e5da887514621c1c466849b14d6190a153cfc517723d2411d8f5305263d9c33282c711220ccc4d784ad0cf63dcc7ba83870496284c1a3830a83bf2ecc03cc63d176e077c47782a7175e100c03c42a791de100c5db8bb50b2e18ec71682ab0782079412f8ef5066e3c2c32b8e35139a25e43048e431c9623bc09283e30b4237c40ef83f31bbe16145d68baf0a920fc46b580eb06aa39b432f83e90b6e3d541538b871f0d0a9e7ea84cb0b42111c7af8f6707160d2c3348bb5175e35ac5db8b1d07e6377c51885971be235542568a7315f2241c1418a5b1fde10b44b58381068215847f58fd91f960a9c0e28f4888132eec1228f49044e1b421f8c1251cda24f21adcf530cbe0e220efcbaf0ea20f8c47781df176a2ebc5db89070de60a265da8907163228c42b58bbb0a3e0f5c1138507094205a442b8b670cce23a41a4821d0d1a178c0f1835b133a2454144435b975a21d445041df91de2eec26b83e3176e2ebc58c8bb50ad6077c151889707a20d6a0efc63d176a2ebc4778bb707c62e1c2018d6b1756165c6aa863b1c5a) (ReplayFast.packedGroup 6 0x2ee41af80970da200f40568549176e042c3ca80e50742020418b803110a20e0c03f849505822ebc16982be815b007c5da8bb3175a104c37387eb1772025c254403d812e2ecc00f8bad176a104c37387eb17720f3c5b3874510ea02b40de8b070afe19bc336862d022e0f6c11988a1007a233c176891312ca04fc30781370f2d04e604f8340819b17ac2a0409f9faa132c3c1409797022eca044c28b177101b65da8417122e1aea035caff011d013e1e183b90299001e21280070275007e00f840317022eca014c51f07ae131200fc7cf0c7638b41848ef5175607dc5dd8097030a39b419282ab176a01b40358b13120e2ecc0278a6d149a2bfc6ef82f303ca296443e83df07c2171c00f8ff70b422e1c7c38f5f0112390c113813d1dfe26f44fd809f06be0db42598f490332085c014409f803e16847af8d550c7638b41848ef5175607dc5dd8097030a39b419282ab176a01b40358b13120e2ecc0278a6d149a2bfc6ef82f303ca296443e80891c8604f477f89bd13f6197411382bf170e3e1c47483e10ef23fdc26b8d6b0982211c0f0854309e206d40bc8197050a0d140bd8411031e0e240e38f551e9207242db408980d62ed40fb8bb3003e2eec0c28b13009e0f841ef8a3102c6135c44b82350c6215d41e58a4f11fa130412c406f88e2101420580a908820882027c7cf1ebe01b404b806b176a2eac0fb8bb3003e2e1c7c385a111d228c431d8e2d06123bd45dd81851cda0c940b18b131fee135c155804f06be0dbc1b6836b1e92066403788e9176a28c44838b1316ca225c33f8575019a239c11985790ed61d6454f406f9c86268c15f8415044e05c458b8a5916ce171c11a805910fa122c2588833005204f46ef857f10ea2bfc0fd82fb0e8a1f2a027c1f71776135c26240299faa3bd45da8fc51dfe05fc0c481c71382013c459401f8f9e007c7a58d550c7638b41848ef5175607dc5dd8097030a39b419282ab176a01b40358b13120e2ecc0dd8a6d149a2bfc6ef82f303ca296443e84b11c6a2bf45dc835f07be02244748ff709ae35ac5be84a3044e09bc0f0824716ce062c12282db040600a40a4401f9e96355431d8e2d06123bd45d581f71776025c0c28e6d064a0aac5da806d00d62c4c4838bb3037629b45268aff1bbe0bcc0f28a5910fa12c457e8bb906be0f7c04483e1037e058c7fb8d6b1faa2e1c5be8f8707420c1c25c8f5f074a09141de81c701d6007c1138139013e2a8403741bb83ee2ee4039418580d62ed4036890703ee2ecc5dd8bad037a15fc43a874515fe023c29087a914d629a434681bb14622ee4039406d812e07dc0c28bbb0a3e0f5c036831b063a13dc58b406d9f8a025c0358bb503ee07140c28bbb133a147c1eb846d120e16e43aa8bab17662e1c7c3859701fe3c2c31d8e2d06123bd473683250cae0aac51888891bbe0bcc0f28a5912f2182420485a10cbe199440c82bb16261de46b58fd5040e3d247af872b112226bc33d806d1c860494144813d1be63bfc109406d91d22ed444b8579018e25744a0806c840f0d7c1ba83a0830b2ed40e28a3103ee2eec28f806b17662eb42bf8875120e06f457f81bb07fe1a340c280550a0d07160fb8bbb0a3e2ee40e24111876a0442101cf5f01d6071c7c38a1d1351065e0b18207032d07de5c08bb282133c3477a813d1dfe3c546b58e2d1aaa04240fb883b0bcd07de7168d5505e638d47258ef5176a2edc0a98a530bce072c118406b80d6100c5c08bb283d72eb443a828e838f3f1414986651faa071a0e4c16306be156c0df83610136039c429874d05ca10141d0842108e20ddc51f41c79ea607aa020cfc50cca3d4c0208388837f0abc23983a909a1060e5da890f07f9054e786880f0efe042209ece2d1ad608fa044cbbb01ca039c52787ae80d701ac5dd852117562edc04b8089175a04f41878315149e060c123413d80d62eec2908097176e2eac5d98e6d170e022409e85a1175a03fc7fb8ddf1f0e3bd45da83b902a601ac5dd8521012e2eac0448bad01ca039c2924153872e12e41b6836b1ebe06640a98e43057e089c29285c104ae24dc13a899f037e00fc101418381ca0e4c3d741538c7638b41848325055635ac08981e514b2247c7a484b11e1a25e471a806b1c96103c11f8eff1e2a3f547868bb71f8a06241538fe51fce294c2258218827b2edc04b806b17762ee409e830f062a1f941f082cc827b01ac5dd8bb906be2edc5d583b90972039407381fc81132ecc04b8bb700d62eec5da88750afe2bfc1b18a31011204f418b85cf05d2054c13e824682a701ac5dd8bb7061e0c54527857f17560ee426b809700c619b4051876303920ca40728716827b02241998bb506c60d9c5188bb310ea15fc0fd8c6d170e01ac5dd8521176e2eac1dc809700c604f4318827d0d1a219415b82fb132e08e41b6836b0c960f2c0cc8937038e089c09083690ec504f6044816306663d245db809717660d8c1318ff7176a28c42d08aff0afe21d45c38f8716fa2de45d5806b177639b477a85210772135c6b58fd51f8a3554316866f029e04f443a8bb5146215fc33680a303f62e1c5dd852117560ee404b89650472054c07280e70a49054e1cb836d06d60f2c0cc8937038e1d8c113413d926217343598233047a07d409e80e501ce149209ec39706da3d7c09e82270a4a170447e82571c85)) (q (ReplayFast.packedGroup 6 0x7c4e18f5f00fe3d245c38f8716fa2de47fb8ef51aaa18ec5d78df107822c540258711073e26cc6ef81a714b2161416d887d00f212c4725865d11823bfc0bf811100823f94055841080db205c338810f176a2de45be8d6b0c762ee435b8ddf05e6257c12f8a310b8a053c7ea807f1e922e1c7c38b811fee148477a80f5176a2de45be8d6b1aaa18ec5dc86b71bbe0bcc4af825f146217140a78873099a0d9c4b08fd500fe3d245c38f8717023fdc2908ef50ef204545dc807f0ef2355431d8bb50d6e377c179895f04be2df45bc8a310b8a053c7ea89c31f8a16842668f49170e3e1c5c08ff70a423bd4480803f164a37cc78685851456166c19b8e6d1ad6296443e8979096201b40c4876106aa125a08ac535066e39b40d78a5910fa12c408880f90b0a0d146f9856105b61e2458a88e1155903d65d78df1007e16141cf8e4300f20cdc7258e6d14b2230407a410f976e241c0478b1311d21efc49685f707620ecc4eb8001076e0d245d740f590fa12c408840ab88922b2c0d5405f97560ee413e8bb91462253412382bf00c60adc4cb82dd06d60f2c143819900bd027e5d98b81080501fe5da8bad0afe21cc51884cd03f6027a004cbb5003e270c5dc8a310bde2eac5d98b7d16f231b45c388730a420f4409b836f0252033c2bd810f022a23b4335828705d2231c3618117054201fc11c8af50796167c2d48bb715c2016c4f683d1176a28c45d5852104ba2bd42cf85a9176e0c5c57083b9091a00241cd81810c260b74055843d057a1d0407a413797662e04290873080ff2ee42c9807e82532ee42f78a31072a13cc1dd40e797720f2451885ef0da608cc073893282330f445db89070f522c4c47481fe82233bd45da8bb91e92270c2d0817f1f8a0622085cbb907a213cc2c7877482131a9c10e87d511a903fe1448bb681db2ed42548bb91462007c2f783d7176e13cc2c783bb03c620744b88591163217d2073c4e9136903965db88e91772133451885ef10e62c4c19e83670bea109c1db808b12c21a340fd86e9124a274430540cd867a2402056cbb7000212a45dc8a310bde0f5c4398b130bea0f5440c88570a7a25ec492866a813f2ed45d6857f063e2bfc0c1821c812f1af429d407f8a76180a03ccd55078206445158d811afe20ec360838e80ab2aec22c401f8a422ecc00f84f317021952018cbb913ea033200fc031176601fc03c8779176e2c4c00f8bb50b2e3c2c57c84cb1faa3bd431d8e2d06120aac0928055176e23a45da854914b614fc1758b81079e1b4427884ed012e1524368845f16262e1c5d5878b0aca046204bc097175501565dc8f4911a616841f98b870b4a377c7c3889705e6390c4d18e351c960cdc4e68657048a12c432f8b81013e2ed44838bb914621b5c57c88d30b4a296c04682d5079214f42f5836f076e1504388805509b1027e6f9858507ee2c2c0758f53088e22441a586691f0e1de42658fd51cda3d7c0bd8f670b6e12b43418a730d0a3fbc7e5813880ff01fc5dc85a1176a3d240728ef51aaa18ec7168309055602b44d18337024a390c00f8bb30062027c7fb85491e1a04243bc8e6d14b221f44bc84b102163bd431d8e2d06120aac4d183371cda296443e84b1003e2ed42a48f0d12f23fdc2d08e4314b62e1c0468f8701da377c7868d6b01ce197c07f8388821737cc1a68e351c9624f42078eff0cbe3c545c38f8707123d4c0a98a5307ee0d542ce8d6a8213007c5d98bb5013e15247868ff700fe2ee42d08f4901ca3bd431d8e2d06120aac05689a3066e390c1e08b871c6a3e1c4e6887d12f212c47368d6b1c5a0f0471a8e4b1e1a049449e840f04020d6a07fc1091ea503b63a88b15176a28c452d8af90afe21d43f586e70e2213fc39a849b10ca2042073ce2d1aaa125c20781cb1c961584094409f806203fc0568e6d176a01fc5dc8a31003e234c0728a5b17663bd45d78b87011a3e1c7af80e7013e35aa073cbaf162a2ed45dc83671462234c57c89070ad62df414181a10dc225bc4b68949079214f42f589930a820a4444087e8813f007c2658fd5177216847a48d550c7638b415589a314b2049472183c11c6a392c49e817f0e560c2419b887d09621974448834b0cd2296c5d7808d1e1a08047a98f67095a29cc7f78341013e3f2c34284d7103200a434187bd06de158429e84fd072101fe5d580ed01ca1b445d9801f057e0d8403f8b8701cd01fe428874d010201fc43c40ed81ca007c5d98baf170e2c544288bab01cf0d7c1dc83610972039c1bc40e597022eca056cbab0c7638b41848ef50062044473683250ef235ac085801f17662ed415581371fee152401f8f0d1be60d3471a81e514b221f45c38f87015a007c0188bb30216044401f8063079e03944288495029502b65dc8f490b4212c409e8ddf0b0a03b40bf80ad0cbe3d4c1c440e582160d7c5d98b87077212e407280e70f5d04f60b287ea826f00c407f811082331b4449484b882232ecc01f8bae82172e045d940ad9dea3bfc78a8bb51c5a355413b4097833a0fac1f6811906be0d8427185c7057e149c088805904120fbc0a8406d9dea2ed40bf827b031100f624a8483113d00c62908097176a2eb42bf801f176607ac20986e70fd62ee41af86d1006209f43468bab11920be403683fb176e117c2a440319756007c5da8bb303d62eb420986e70fd6) (ReplayFast.packedGroup 6 0x2eba066c0cd0eda03b20c9c0cd01db03b40c940d381a6033c5d5812b0c9e048416482ce832f0e2c7af8f66832708a40c8c7690615040677a8100831f2ebc58a8235068e1e9a0c5cbb70a6213e41db416d9f8a194c366816c83132d945db88e9163214ac21b87b90b32079c30282fb115d06165da8bb70d1e08cc3998a2f004d060e10e89c5077d06065d58233041e0014032829482971d240a5417d975a37744f741479c86051c07b416d8cca04467e2823b022101064ac804082cb2564357415397721d9c3db8b4109b9053e5d6857d0f461c640a74151893a04a20a7c14f175904c6037813080ab296c02a414f8afa175a0a6c01f175d052e3b3847906e505265d78885091d051e4e58df1175e2eb46ee85bf093a1ed208ccf0b0aba046200dc1f30396006c116413f89963f1209ec2fd001504e64c6800a826f01dc4c64129841a03da00dc1f300360a72009c89114e6004a091cf8711220d2c08dc2f701620c2c11480c114e6100c7ea41199e162edc04f80ab0b761dfa08bc06b176d04064ee8100812f168404b411597720e541e4865882231dfc395889101fe26bc256830d1ece02c44ba830b003608a42ac80c0821f1edc508837281ff3f1407ac303061a02c418582290182039c2308fd50ed9004e1a5801281db3fac07240138cf60c9a006c00d002501de4e589a500ed03ae7f8824281cf3fc41bf40e59fe2155a066cfef048503067f7837e817f3f2c7ec40b19fee092a056c609052502ae304865c813f0c1432e409b8c12197a04bc3050cbd01fe515859a80f3294c7aa406d907e070a014c029177500f623e803c80c32d6c40c405f86760c02025ca5912360c02020c957084500c61db868d15050006000822717662e045dd402f976e2c4c48383d51651007e2bf887b15fe1cf40d9400180022eec5c08bb28013125c0bf81f3039622c407c400197662e1c004801f17662ed4017803100020b842908b8115d22b8c4d889c30942185c4ce4001976600c42908b8109422ed45d9801f0a4200c45c089b11772133401780091ebe3d247fb874905c23e1c06880d509d607d477a8fd500020cf41b380cd1be20f043468d6b1c86094c1cf86b7066e377c2c280790236392c43e84b1022239b449e4031801200bc3a48f8701a2035427581f51766148400f8ef5176a355431d8a6d07ae0f441ef83e11fee3f545c08c6d16f22df43858b150702069c7e28ac1158e3d7c1a18041162a1c2c0d38ac116fa2de4563834303260cf46368b811faa3fdc3a48bb505c23e1c0fa85211dea355431d803f1c8609c4025803117720d7c5d582cd060d012e6f883c10c3618641cf80651ad60b2419b81910b3a39b45d589cd01f20ee42e3887d1dfe04744de89fb016222dc0884041976e286403581b51ad6390c6ef884703de09c41a2835f0a6a046c5dc8f49066e21f42d0832e805f002400f8bb3176a2ebc017800190e614840de8b81067a26c45dc85ef099a03341b3808b0d1a2eac11b81ad02e214244e380b306d60f2c0bb81990062000449b831701c900be00f8bb3175e00242908bb514da0f4400080410a422ecc00f8009175e0f7c1f0833d176a06f40188bb9005e2eaa020cbb7036a241c423835f01c900c643985ef06ce1a345d580bf059a271c0be402f83b20b32004cbb317022ed400f8bb300120f5c439852109522ee42f78a3100be2edc036805f00822ed400484a9177228c400f85ef176600bc439886310ce012c5d98bb5003e002403080308097012c07f406d8ce219d4073850906de13744d0897a80c3017c02080090a422bb4076405f976a2ecc00f800909522ee451885ef07ae21cc29083130806017c2908bb300120f5c2548bb900c22ed400f80410ea20c4c51885ef10e6218c15b836f06da0dac0258bb9176a28c41d982e90106201c03f405f8d6e19c45d6850906de0db41b583b3115a201a025c57b12c619ac08b83c680832ebc5da85211766002400f8429006314841eb84a91772018457680ac805f002400f8bb317022ed425489c28013007c5d988730a423bd45da8d550c763fdc5c08b8718da2de45be8f8700120d7c4d884bb06f63d7c53683df07c22d9c278802f00122ecc5c0852113620f841ef8b8701362eaa017cbb71e16165c483854900d6023c58988e904de07846ef82db05e6257c12f8bab1ad6171c1a280c10b360cdc32b803117562edc474887300020afc1d884270aca24ac49383d50f8e17a4017812301620b7a018cbaf1be200c45db88e9175e0d245898bb5120e165c7858b811dea18bc3188e6d14b225e430484071c86022c7258f4b118206c41014031937604643df8e430ef61c047258e07078628e40a38371073a145c4bc8eff01d60d5c1d2800703bd00265d9801f10e614845da8bb90bde28c4266836712c2002453582fb14da1a342aa867101cd002604f8bb31ebe2ed400f8bb9099a28c42f78c6d10e601b45dc8bb51766148404f8367003e01fc51885ef16fa31b45c388730d1a08e4004800100be2edc483808f16262bd42fa892b124625b41ea866b012e00c2004c04117662eac431886504fa148400f8bb900fe2ed42668a310bde2e1c439800916ca24045928713176e00fc1dc8baf048e0afc031816d132e0b740ed82870af61dda020ce43176635ac7368bb9176a2e04290809f06ce1a343178fd50b42)))) (q (q (ReplayFast.packedGroup 6 0x8047ea4127808a35ac4e580731e9239b46f8839f14b2091208ec7150e5a2d94093849110562eb40598605023a101c127826d07b900e600881ab176a01145d78d6b139626945d98bb70a923f144748f5f120e01cc5dc85a11f0e2c647a48e6d0b2e3c2c0658427016a00dc2f689b30e5600d432b88910d9a0e3416c80b1018226bc1008fd4806f01146b589cb00e63d247368bb31be202d41cf8a59048900d65db8a39078600045da8045175e2eac06e8bb300222df448386f300e62ee45bc875116323f947f384eb0ab204ec565812d006a00dc01c807d1102212403285f50c42108c0dc8a9106ca2bc44ec80f3924e0d42005c0451be2002c09b8d6a81bf3f5410b4089914e2eca008cbab027e00a40398045175e00445da8bb7120e1bcc1088055808a2ebc5d98219176a104c4048088803f127400f8dde802304fc0228bb7176600445d7823d176a241c0398bb916f21d4458c800101ba01545be818707ae013c2fa870100ca0f0c09080a9078901460228df1176a05344e4404f976a25bc4b6822d083e14ec2c981a080232ed40228baf176e04fc48386f3176601cc5bc8b19000203744748b7d02ba00444b7896d045a00a45dc85ed01be2ed41b38bb316f201145d78751000203744a2836d06d6084411f8b410a7611b4440804f00ca188423187b10372074c1b281590bf21a440c7821a809f0f5c274821106d6251400081a307961a644df824705de09ac139804f052d00465da8bb7120e01cc5dc8045175e1bcc1e48b19000217d438081f900ca068c00883cb042220d411c822f047e022c12385f900a100464748bb9008a2ebc5da800100220c6c22f869b03fe16041a480f3011505760228baf176e01cc5dc8bb506ce241c47486f307922c6400080cb0a9608cc1ea81d507ae11b403285990786233450d81a30302057c2058adb09d2154c0798182827f2a045d940b7976601145d788870a0501ce5d98073114d02b605580ad0b4202da04cc4511f0d01ce5d98bb5008a2ebc3a88bb7120e06ac1af800107562eac3b4807307421ea43a7843b013207f4040802b09c1047e5d68045175e2ed40e88b19120e12dc536807281c701145d78bb50a3e0742070ce43023d01760008bb90ed204fc02e80e1170e2eca070c0b906be03840718853036a07da02ecbb7177204fc26a876900ba2eb45d9835f0e8a2ed457f87a903bd04fe4538bb2820f169c421827e81d7000421d81cc80bb1da402e40a1917a081a02ec0eb177213541af81df00020f841ef82810756028415680a702c601740838baa81d7229c5d940a79772028426d835f0756029a05acbaf0ea202d2072c9f316b2162205fc0bf032603ac09f82ff01c90166000851f09ae0acc1eb8061044e06c40ec836d042206941b58533046213c4071831d08ee2eac47482bf00b205720edcfc51dea1dfc1148975019e070c2ac80cc801b147c000800d0a3e00041af84db001e076a0a5c14b1771040600080450201061628f818482df2ed40b7800083232ed451889b681eb05c407a40bd976a02f400040eb81d60642058c0b10321097651189fc82a7054c5da4259953200020b9c04502e5095e26e8bb481e703cc5da424b895621a2123c3bb14fd06f60de800083470c740d1417d858a05f2121c7e70001053e0a78bb480ab01545da4147808a051a00fc01f176908fe1548bb4846f15b45da4231844e05c4146422d87ce2ed2115c3e102e21a5a10cc2e11769073e0e7800083670dbc26340f1932a00a2033c4d70e2a2eac10c8c2b11d2286453681cb01e2096413c81b3079608d403382fb0daa0472020cbaf11e60102114cfc5176a3bd42cb877f12ea070c066835d09d5088e0f2891b06a5086600080dd1755085e4d782078cd202c40608191840e0642109c22b079508461b784c6841f37cc5d78045131d08266f98baf008a38b417e420782e208a20d8c1710361080e0b88402837705c40dd40cd82e20332014c1710051064e0b8819282db05c40b6411182e20442009c171002503ae0b880ea816305c4058412382e2048a07fc17101fd08060b8842881e305c4078407382e201ca0fec17103f905a60b8816883ff05c41e641fb82e21f920fbc17109ed07d60b884ba83df05c429241eb82e2100a0f3c1710da1078e0b884ba83c305c449f41df82e213120eec1710a0d076e0b8889883b305c425f41cb82e210520e4c1710c3d06c60d88bba838f200c15581e5053507164ba81c282e32e045d94101844a0ab411384d708ba00540b88b1710a604020e1cf5f0b4221520dfcbad009207320b9c01502e6086a053c0a706f900461e18a3d0b29003e0078011063a0e620dec36d03b906ee5d5828d12cd06ce11184448347068c07187a6821f11b40b189390ebd02ee0d980bb141a1eda080c21b0e9a0b8a05dc1b3021d029e05380ba803738b44ba801b020106161eb83130d9e2eca0a4cbaf0f4603bc1e340418e120f245d788e90e2a19fc2828149008228e45208184809707940254045808a00020a8c113175e37c42df8150836b2ee41728692836728245058372802b135c00a40a9933a02a415d4045808a2eca0d8c3d70a1100a626b8028819b26bc06641ab970e2eca0a9c74902a506865aa832c81a70cc47f3855913822a34069419d8476151424b409f8fc6027a0bec51b09021a8a076cdf102fa) (q (ReplayFast.packedGroup 6 0x296443e805d0b423d7c7e2800107860cc46b58f0b139625e407080ad0efe1994057872b112226bc33d80b101ce1db40e1897500f23d2400885b6800700945b3805d11d21d4403a80b311d22d9c1a48003003200fc58a805d00020d3c1e9818b00ca0f24273870b00660b9a012c1d90f52214c040874f0876009427040118f0a03b44d6400791d201742d08f5f00222eb40138039007e07ac7ea82271f0e39b400c8df104a600045da8ef5120e0c94024803f1cda009c00c8df104a63bd41928bb5120e23a45be805d0b423d7c01c8011175a073c6ef81eb1faa3e1c00080dd1f8a2c540e083b9074e01a41d58f49000e00644e58d6a800f0e7c52c887d0d9a19943b48b79132e019c02b80d1019e2a240bf8a390e5622444d7820711ae001c162803a80cf00fc73680191be2009c1cf8a591e92094c77a8325176a01742d08f5f03d63f547c38001132e015c329817f0d9a1cac3328891135e081c2ac834e8093002c37b87851ad63d244e587690091015e0138125127a01745be80191c8603847168b791ad637c424e87b50176052c04981528023009c01c803f03d63f541138f871cda000406e8fc50ea200646f8805d0b7e2ed40e8806b120e1c745368a6b14d23d247af88570b4235ac4d289cb073e26cc52c8ef506ba21f436686650092266c1dc80d300d2081c4d788910e5605fc07080f91c5a0044399842b00a71a340864049803237c4013839f14b23c2c005816d1c5a038201cc5491769006601f84d717662ed4000803f008a18fc3b480390032007402b8015055a058c0f78695009208940cd81d700a62eda02bc03f008a000431f8039175a014c5db834e80a72bfc3b4803f044e01743a8800111d21ea40e5885716ce00745d582bf01ba0f14029405180021e140f38067175a29b408b40398ed200fc02282270002015c48380511e921e1401c81e680a3015c2a48fc500a200844e081f300ba1da40138045170e16847af8e6d1f0e08047ea8e2d1c860494134807d00ae15247e28051004227043b4803f004e01145c3805d0b423d7c7368f8704023f547168e43024a09a40808ddd038e296419d807301c2194c3668665040e26bc448872b1dea05fa03ecf0b1ad63bd44d283250556195c4d186cd14b2199412280a080e737740898d6a80af014401089c103e601743b4803f004e01141138b870b423d7c73682011faa00047168e43024a09a458a8bb71e1a04046ee88030556268c52c833b123e019c7a480571f8a21445d5806301ba0ee415a81c1128e02541d6847b11fe00fc5db81010825019e0f380b907c22a7202bce6d10060aac4d18a591f0e1b343328207135e224439584971dea25e2028c03f008a089c3a8800108ba01c428882b105960fe2027c99f0202067c5d6801d00ae06fc105804908e2051403e403f914e2eca013c02703e22eca013c027176e2ecc3b48201007d00e63a78bac806f179405e4027806e011401340378ed22ecc05a8065110e1d4439b80fb000201745d580dd11d22d9438a8b15176a0d9c013800b02ca0ee44978265010e0bec19081f50f360cf40d981e8804f089c02e8027175a2ecc44387510002135c0b181eb04ce019c1258a18806b2eb400087a910a6011c0754027804e241c5da4027976605ac58a8bb30ea2009c5788a6b14da1da4443871500ba000417d8b6511d20edc3028bab125e19fc4f280dd078627c434f8065010e072a013cad90e2a27e40f5400b8ed2002a00fcbb5044e042a008c0451be22ebc6b5801e80172ecc5da807317722de40228baf0ea22edc4838b191cda23a45be8d6b1396009c06a80e90e920cf40c3804f00a21c043a98a3901160edc00580f9016e1814072400b976600445db8bb50a923f140d58f8700e63d247af8bb90b42002c7368045175e35ac4e580270e9237c409b805100fe296402f86cd0cca165c78582050e56224407f81c312ea3bd43bf4027976e23a40398bb900720f0c5da8045175e241c21b80c100e62ee45da8045175e2edc00889070de60f246b589cb134a2ecc2a48fc511d23d7c2d0808903563e1c7a48e6d0b2e3c2c5b384f306923f540c58035176e02240398bb9008a2ebc5da89070de60f2427988e916ce0d240c58a39078600045d580dd06ce2ecc5be8b79163201942cc896101160edc4f286ed0bf205043478233035e21ac0134035819602d401b89b30e56195c44886cd071a26bc10385ed0069030637983c9176602243a88203044e072c06087a9042203ca060cbb711d201cc5dc8045175e2ed442381e30692062a01cc1ab00022ed40228baf175603740398bb9176e241c37983c917660d9c5be88e91ebe16847c38b79163200e403285990242258409980c111221cac09384a70ee625ac46681890c1e060451c8abf004e2ecc0228baf110200045d5812102662df458c811c818300045da8045175e2eac06e803900ca04840958bb3176e04b44e0813300e62ee41b3859912c22df448386f316f22c6409d8bb300222edc5da8549138201146b589cb134a06ac7e28f5f00e62ee42d08f871e9239b42cb8f0b0ee626cc32b86cd0cca0b6405880c1135e08047ea413b8e421a3c119818114722afc0138881023a2ecc5da8073177200440228bb7035635ac4e589a50a923f147af85a11f0e3d2473685971e1626cc32b86cd0cca0b6405880c1135e) (ReplayFast.packedGroup 6 0x3447e280510cca3d2477a8110802b006400488a71cda000c1078209175e01140618017107e268c52c83391c86089c02e85a11ebe2e1c7c387691c5a37cc0008bab1ad60d3c06e82bf0772018c15a807701721aac16e8ef501c23d2443e817f002a1cac448834b003e132c2a481231e1a070c3bf897500360d640f9849d090e01c46ee401f9f8a08044e080de803300244538e6d000608245d780450186005c41f89a314b2089c02e89930b423d7c5c38f8718da1da4716820f1be600045db8f0b00be15240358fc514da080402881cb1faa3d245b3844d0d9a16245d58d6b078619944fa80dd057e01dc31580e1121a08ec050401780ba002406180c9006100560bf81b6802738b415180e08023073c008851d008a089c5d682ad009d00263b488a7170e000c5d78d6b1756000414f8015077200cc4538003175e011426b8b871cda08247168df31ad601dc0f28a5912362eac000829f002a3bd443e80dd01723d2403183b91f0e01741b6836b1ebe168436680251e1a25e4009829f004a3c344538b8700022eac06e8d6b002a02e47a4805d0b4239b40018209175e01147168df300ee079452c891b1dea21f47af86cd1f0e005c0b3816302b637741e5849d046a01b410080091faa006200bc29f114e2e1c1b5836d09ae2eac6b58015002e229c0018baf008a35ac5d58001053e005426b8063077212d42298026802f00ac10e823510a6293c0ec4013975a377c00f8779055a058c11288fb02e609640cc849d099604a400b8a4f1faa280c0ce877f08a602143958837002500ce11585950599004e0e28012805700041b682390e9a266c1138003175e011426b881f0001009e5d582bf04aa0a5a012c05d170e229c2d08f5f06d60db40018baf09ae00045d580dd1ad6005405c8f491dea018c1dc8e6d1f0e241c2a488e9003e2bfc035835d05f608d42bb8a4f0b9a25244a186a510ba00943d48b670391009602e81b300062ebc00089eb07920634008401f84122ebc0228e2d1be635ac03b81e514b2246c43e86cd1f8a199426b8001175a377c0f58779055a058c0cc849d1faa010c308820d01ee27040154015914e2e1c736800304122ebc0228e2d1be601dc0f28a591f0e01740008bb71e16012c2a485971f8a00544538003175e01145db854909ae3f142cb82091c5a2e1c736804b03ca29647c38aff00d61ea417d823503be3c2c77a897909ae39b4716805d00020d7c1e582131ebe3d240ad81c90b4202ac12286650e56224407a81c312ea1dfc0708266802b2eb46ef8779002a127477a8035041a03dc4bc877f015e025c332801f06be3d7c7a485a112ea1cac0e1819701fd007e26b81de801301742d08f5f00062ebc0228e2d1cda08246f98001176e00446ee88030f8a22fc11186cd03ca296448d80d11e1a08047ea84d70c7e3e1c070823b0e5622441a58ef500ba1684786823b0e5622445db877f0012041c2658171023500660018209175e011471681e514b2083c192805d0b423d7c72180e104761dfc0b6872b0036132c0e180128023011400a822503dd001e0018baf008a00045d6801503de08940238bb701d6023a001cbab000e296c5d9875100062edc01f8b1500ba00040088bb5035610644a78547062e264c01b81c080232ed4001803f000e2ecc3a88bb7162a00044a8894f062e0704113800109ae207c0b381630825001e5d98003176e009c00c8df104a600fc72180010ed22e1c7c38f5f176a3bd406e8e6d01720c947a480071c5a04940f584d705fa22ec7ea863f14b2002407089cb1ad500267e2805d0b42247c36686651e1a25e45db877f033a05b439580d11122041c07f400780063c345d98b87176e00043b48ef5000e1dfc01f80dd01723d2401380191be2094c736832500ba16847af8f871f8a35ac4e5839f14b2247c4bc819d013e1cac332889101fe070c4ba81ed02da08047ea40079ad61da401f8bb3170e00040018bb701ba02e47a48ef5004e00646f882531cda0c945da805d0b420ee47af8f871f8a1d447868b151396051c1cf8a59123e25e451886cd0cca004438880d9067a001c6ef83311382127407c80090ece1cac00f8024802301745d98b8700062edc0008769176a009c00c89cb007e39b451885ef10e6037405c836707721d446f8868d0022264c3ed81ad021a052c19580b301f20b243fa849d026606446ef40259122037a008cbb300062edc0008bb500ba0d9c3468a310772037404580c70aea036a003c12b0c9e0fc40904003976600fc5c380010006002c003830f062a1a6419a83b900722ed402e80dd0ea2135c0de80110e9a07640ad84f109da0d3c0908025175a047c071835d10ae0152012c1cf025604c2001c039170e001c5da859700ba16847af8f87007e39b47e28751004e00646f882531c8600047168125044e135c0de81eb05fa22ec7ea8ef514b20c9443e8003002207646b589cb01c201340568665004a3bd401f82271f0e01740e8835d00a215640194025975a0ab44cf8255004900ce7a4802b8482081a012c03f044e135c0ec84ed09e200041568163039e267c124806f11f209341da814280230c5c00087a910a602043a7843b00561382001c027007200fc0f58fd5170e001c5da81bd09ae089c2cb83171f0e39b400080dd0ea2006409680031dea37c412983251c5a0bf472181251176))) (q (q (ReplayFast.packedGroup 5 0x200c48e81391dea0c941cf8a5910fa1b34332801500262ebc2df800704863d240008451013a0dac108851f1dea2eb400a8313176a0ee406e825d0382003c6ee8803123a2ebc2df8f5f17661d446f88f87000a008c73681071ad6127407c877f1e1a15fc43a810501fa040c090805b15fe0f2c34c83ff144208e4409823300a60422003c00711221cac0bf80f9093a35aa003c0111f8a007401089c105b200042288bab013a0dac1dc83d7019a3f5417884f3087210cc0ec825b04c21a640034015814e0002009c01300ca0c4c5d583b9012a0054041401380ca2eb400883d70a3e00041898bb508a200244a9894917722eac06e83b90382251c12e83ad0cc60ba40be8121087e04bc20682310ae5004628f800100222edc1898bb5005208441af836d06d62ee44698bab01ba0ee412e801313ea08dc3ae851509d2028c00b800f175e00445db83130052147c000835f0422004c0028bb517722eac1dc80dd04ba234c3ae84e901aa033c2528af9175a296c58a8323011607843888a7b034d005e2fd84008027000428f8011176e0c4c014836d06d62eac007835f177203742288947038208440028013003611d4240823300020eb428f8bb507720c4c06e825d11a62ebc5d9875115f203bc00b8401047205bc00c401b800a003c5d7801100522ed41af8bb91756147c5db83b90626000406e825d002608cc22881c1075a251c1088bb3012a019402d83cb106a08e457c8751002e2514232816f08d205f400cc2ad02ae135c3d64017976a234c1618baf175a0314391857d029221dc43685cb111e260c16b89870fd227cc1d74013801e00445db831317560ee4014836b06da004c5d940158122029410a4013976e2ebc3a88a5b162a023401e82f1012a0c4403281750a1a035c5d6401180122ee40078baf0a3e00045da88d30022004c0f5800f08a200445d78bab11d2147c000809d06320f2c06b817900c21d92009c00b044e23a458e81eb120e1bcc52d838107920f5c0e584d70d7203c42a18a7b12a900460048bb907e62eb2007c0590002029c0c28bb6801300245d9800317690026228851f06be00041d5800f17560e8418d83d703f5001e5d5805b052d000e02e8367002a229c0018a5b18da1da4003400380062ebc0228001002a3bd40f58fd5114e135c0048e6d041238b415c81e514b2246c5d68b871f0e31b43b4805d0022001c4618f0b1ebe2b7c56c8ae71e921684216801302d9005600488a71cda2e1c7c38c6d0ed2000c5d780451c5a08246f9805d00023d7c2d08227002a02cc30285f913462eac6b58a5901ba0afc0bb807711a23f54070804b176e3c2c01781190a92) (ReplayFast.packedGroup 4 0x844009800704ae314422a8114802f00545d68005176a00440068baf000e06a457f814e800b004c00280010efa14441a74015800e25140144013800e01ec0028001005205841b583cb050200b45d583b905290036189800717661eec5dc8227001900465c38bb2800f0f5c0b48bb90b423d7c003800b1e9239b47168bb700b237c417e8baf176a35ac4e581e514b209143958f0b027a3bd419285970cae1b3458e812517662e1c48387511f0e1bcc448834b005208440088aff0082390c070877f12ea070c00786850d0616dc4d680ed0d1610bc17482ba802300a4000800700162eb41568227175606f428f836b09ae07741288194801f0bd40f58fd50cf602fa003c3130a3e2ecc0008bab01ba2e1c4a3809d03820eb410f851f04622eac0be83b900020374113834f000a2f140dd813500b608840aa83ca800b135c0f08fd5003a008400889c11f8a11447c38023054a07cc7368005001638b40078df105fa0f5c0548bad1bba200c48e81e514b23c2c6b581510aba012c5db80091e92081404d86650cd22ee47af872b1122076a002c4d700220f5c08780150026003c5d78bb30ea200144438b1505a100160078bad002a004c5d78bb30ea2001458a850c800b00447e284511f0e3d7c00e8023054a2eac1218f491cda003c6f88bad1bba)) (q (ReplayFast.packedGroup 2 0x2ed45d78d6b1396079452c82450e563c2c2cb8ef5027a0c9432b86cd163a001c0d488910696241c3798029042225145d68ddd0b7e0544020849d0efe05ec4ba85b703861a0c342800e8003135c002802906be2ee40088313000201a40e08baa800b005c00a8011001a2ebc5d9800504320f5c014835f1772) (ReplayFast.packedGroup 1 0x1766229c0008bb300062ed2000c09900022edc0048bb90b423d7c0058f491cda38b402c8df105fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000880008000000000000060000000000000200840100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000880008000000000000060000000000000200840100004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000880008000000000000060000000000000200840100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 86, 91, 101, 157, 158, 215, 231, 235, 251] 0x8000880008000000000000060000000000000200840100004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

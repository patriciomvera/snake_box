import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3384f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1131a7) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a224447889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xda19426845)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c470881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239464869)) (.fork (leaf 0x17a2844e895) (leaf 0x139842))) (.fork (.fork (leaf 0xda19422825) (leaf 0xb5d64234)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622bc568ab)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c698c7)) (.fork (leaf 0x11e23445883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4e821) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xc658523e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c434831) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b45582b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45b839) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea35469895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1622b454831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x13b846))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x11d88a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62744d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744680d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2d452835) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c4778e9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xcdd94242)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16625449883) (leaf 0x133836))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd219c32863)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61cc3583b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x5b036)) (.fork (leaf 0x1622bc56831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb9d6c236)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc2a835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13683c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da394668c5)) (.fork (leaf 0x1f62ec5583b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19a2444688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14e29451883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xc9d8c240)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61cc31853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762bc5588b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18624c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d459893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc2d7e23c)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c23646b859)) (.fork (leaf 0x13e23c4580f) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xd1d9c244)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3382f) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a453889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23746d89d)) (.fork (leaf 0x16228448889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7)) (.fork (leaf 0x1622bc568a9) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb7d68236)) (leaf 0x37c3f8600bf1742d85703e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439835) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2ec5583b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19623c45883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x104169) (leaf 0xc7d8830e)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(prev h 6 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61d439853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc4c839) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba35462855)) (.fork (leaf 0x12622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b448831) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc0d7a2f2)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc33837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4d893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e27c4888f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x122814)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2644a893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x72064)) (.fork (leaf 0x1822c457891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63ac7186b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xbcd722e2)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d432855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15a2744888d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d416825)) (.fork (leaf 0x1722d452835) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16629c51883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xcbd9031e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d62ec558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45a839) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4e899) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc4581300)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43b869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744d895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11a804)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2dc53897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63d479873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x123816)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a23346584d)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63dc79873)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb6d66234)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2b45282d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639471863)) (.fork (leaf 0x1b22644b889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3646b8c7)) (.fork (leaf 0x15623445883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xc758723e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc54839) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235462855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c456831) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbfd782ee)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233c48851)) (.fork (leaf 0xf21dc39867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ca31452865)) (.fork (leaf 0x1b62744d88b) (leaf 0x13783e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1822f45689d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xced96242)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3346288d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e634c59873)) (.fork (leaf 0x1d22e454889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23746689d)) (.fork (leaf 0x16626c49883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69853)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x6a054)) (.fork (leaf 0x1e22c4578a9) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125643274))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xbbd702de)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d432835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2c4578a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ca38c62865)) (.fork (leaf 0x13e2744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1be35c678c7)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19a2744688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1422741081d)) (.fork (leaf 0x1722d452895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23bc678af)) (.fork (leaf 0x16629451883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xcad8e240)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16e27c4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f22e45a899) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1322240c809)) (.fork (leaf 0x1762d4598a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xc357f2fc)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2dc59837) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x140850))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xd259d338)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1722a452889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf61cc2d853)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5602c)) (.fork (leaf 0x1622bc56891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ba2f44e895) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb8d6a236)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc32835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1722844c889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762cc5583b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be35c698c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844e891) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x120810)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61dc39863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2644b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea35462855)) (.fork (leaf 0x18622c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11e80c)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb0d5a2b2)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x131832))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd0d9a244)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c436851) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2b45588b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x102a03) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x79072)) (.fork (leaf 0x1822c4568a9) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d638c5586b)) (.fork (leaf 0x14227c4d897) (leaf 0x126e46274))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xbdd742e6)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2fc588af) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1da39452865)) (.fork (leaf 0x13e2744d81b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44888d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x15a29416825)) (.fork (leaf 0x1722d44a835) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121892)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 3 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec598ab) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19226444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xda1341680d)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844f89d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11f80e)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43a869) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xb4d62234)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23646a899)) (.fork (leaf 0x14224447889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x20230440841)) (.fork (leaf 0x17e2dc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16e2bc53827) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xd45a1246)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba344668cb)) (.fork (leaf 0xe21bc3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x15229c52889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f636c6585b)) (.fork (leaf 0x14224446889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba15422815) (leaf 0xea1942a845)) (.fork (leaf 0x16e29c4b837) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1ec3985b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb214424809) (leaf 0x20238460881)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2844e895) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xb6565234)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21d439855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2c45682d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2ec5583b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x13623445883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1822844f899) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xc6d8623e)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1d439853) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762b4558a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c456891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be2844f88f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xbf57723a)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e234467891)) (.fork (leaf 0x1ea1d432835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1622bc4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea39452865)) (.fork (leaf 0x1762744d88b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822f45a89d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2744680d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde19c17827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xce595242)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1d22c454889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x16625c49883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x6704e)) (.fork (leaf 0x1822c4578a9) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xba56d236)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d439835) (leaf 0x128820))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da39471865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee35c63897)) (.fork (leaf 0x15a2744688b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23bc758af)) (.fork (leaf 0x15629451883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xca58d240)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61cc29833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722d454839) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xc357f23c)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x110a1f)) (.fork (leaf 0x15e29c4782f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d81b) (leaf 0x138840))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb255d2b8)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2b452825) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xd1d9c336)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a32c6284d)) (.fork (leaf 0x1de1bc35867) (leaf 0x124898))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a228448889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x87)) (.fork (leaf 0x1822c4578ad) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ba2744a88d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb8569236)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b22644a889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b897)) (.fork (leaf 0x15626c45883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422744c821) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xc8589310)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 6 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61d439833) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d62b45588b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2744a815) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f22e45b839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3746a855)) (.fork (leaf 0x14622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c456831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xc157b2f4)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc39867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc758db)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1f63cc758e3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc59837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4688b1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x122894)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c436869) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2644a893) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc5a839) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x73066)) (.fork (leaf 0x1622bc48831) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d638c6586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xbd5732e4)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d432835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5382f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1da39462865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2744888d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda19416825)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac678af)) (.fork (leaf 0x1662ac51883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x121812)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1de33c6384f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d62ec5588b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15226444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4e891) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xc4d82302)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xb4561234)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0x12223c46889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10316d) (leaf 0x123896)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 1 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1722a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ba2844e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11b806)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1d439855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2ec5983b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15623c45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc59893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1822844f891) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xc758730c)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 6 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de344678c7)) (.fork (leaf 0x1e61d439863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45b899) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043c861) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c456891) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc05792f0)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc39837) (leaf 0x129822))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1378be))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1da3ac728e3)) (.fork (leaf 0x17a2d45689d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc598a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xcf597242)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3346284d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc5a899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6b056)) (.fork (leaf 0x1622bc54831) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643484))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xbc5712e0)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d42a835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622bc5388f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13e2744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822f45d89d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15629c51883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xcb58f240)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722d44c839) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15224444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x15222414809)) (.fork (leaf 0x1762d459893) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xc3d802fe)) (leaf 0x3883906a0c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422744d895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xb355f2bc)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0x15e27c4780f) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xd2d9e33a)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 5 5 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20238440861)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5702e)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63bc758cb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb956b236)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ea1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e63ac71863)) (.fork (leaf 0x1b22844c889) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f62ec5983b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae34c63897)) (.fork (leaf 0x15a2444688b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2cc52895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x14227448821) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x120890)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61dc39853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x110619430))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822e45a899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1aa3144a855)) (.fork (leaf 0x14624c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13c848))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11e88c)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c234466851)) (.fork (leaf 0xee1cc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb155b2b4)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e27c4788b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2e45b837) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xd159b244)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c436831) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45b899) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x104a07) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f63ac658ab)) (.fork (leaf 0x17e2844f897) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11d80a)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c64851)) (.fork (leaf 0xea1942a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2c45782f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea394628a5)) (.fork (leaf 0x1762744d893) (leaf 0x118629450))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xea1941a825)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x114a27)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xcd593242)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 8 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12781e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b45282d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13225c4a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1922a444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc598a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11f88e)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae35469853)) (.fork (leaf 0x1021e434839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e470881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744a88d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb5563234)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16224447889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xba15426845)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xd4da2246)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8821bbca8d0c922d043234375948a29245544363952e23745b188d686c306d4110435f952621145ab884286bb1ec4518896886370c6c54a435b95260b2c58282c685970b2c54943598be62a621abca8d0eba18a41a943558f4a206a1a9ca8d09be2714324434f9526088419987bf10950d3606284090261063e46a818f11b50d0e06283a4867f08bc2f286250bb90cce42b885104410cbe1b2832988de10d218bc8e5062d0c9617982f504210c6e18288b7062f23a4110431595f21b8a184c87910fa085a0e5c1cf15ca072a183c84915250c1654a88b3034222da176c2ed05d20842181c2d105ae086217fcf591ed109e613c8d8c85fb09e46c542fb84f2362217cc2791b0d0bc613c8d848483090464f42e784823272172c24119350b861208c9885bf090464b425184a2324216ec251191d0b3e1288c8c8577094464542b184a2322212ac25518e50ab612a8c708557095463742a984aa31b2153c25518d50a860058c62852b0984609428984c23042143c261181d0a161308c0c850709245f8425784ae2f82140c25717bd096e12d8bd284c7096c5e842459786098c1228bb484ff098c5d84039951200e213eca370a521b8a13dc5c70b922aa213ccd810002360a13bc86d10e22aa213ac94b129a085a138ca8d0c9e2c74326426f97d22fac02ec52b00ba2a5212ec53d152d0956633822f18d109466428c870193032454d424798ea2b7463b42439942328c07e4241992608cc64a423d98aa314c56a8c2a811b023461f400b8016313c61f823f0016097c1308c4f047a300c6098c23001609841248c4f047a314461b8c391856307c608826f180108fe5688c16847b30fc5fc8ac717f5002e138824104c2305412f8c0704ba2fdc12b8be704aa08fc121824704a208f40058f671eca2dda005c00b170908f611e8b9284a309445ce4247848e2eaa121c243177508fe11f8bca84ab09545ec424184c2097c124825704b6309c6148c171826300c6028bfb17e62f845e98275048a09045d98bb5175e2e8c0658ba084eb2f0c2d38bbe84e3098412f8249187630f461582651846304c602826f97e22fa45608bea84cb30ac5658c1684c7098c5cf82231741098e1208ba284c330241188c0a84bf092412e8bf48493097c1308249048a09045e28bc7177e2ecc5da8baf1746031c5d0426184b62f5212fc25717c5097612e825b04aa2f5a12ec25717c9096e5e68003179d095e5ed822717b9095611f8249179108fe121823f1771090e12382431751091e12882471735094612882551eca3d8c5ba425580162e0a128c23d1721092611f8245176d08fe121823f174d090e12382431731091e12382491ec63d845b9424980162e02123c23d171d091611f8241174908fe121823f172d090e12182451ec23d7c5b8424580162dfa121c23d1719090611f8b950482090c7ae8f5b16d9090e0058b7a848308f45c4423f847e09047af8f5d16dd09060058b7c847f2e2c11eca89170d002e5428b788013002458d800a8477002458c800a8473002458b800a846f002458a800a846b0024587800a800f002457e800a800b001455c80068467001455b80068463001455a8006800700145598006800300045588002845f00045578002844f0004556800284470004555800284432a2c5438aa484332a245428aa2842f2a1c5458aa084232a145448a9e841f002c54180088413002c540800883fb002c53f800883f7002c53d800883e7295400541ef94a6002a0f6c9e90015078e4f3800a8393279400541bd93c2002a0dbc93b001506d63ee800683671f6c00341b18fb2001a0d1c7d7000d06863ea800683331f4c00341978fa2001a0c7c7cf000d062e3e6800683131f2c00341858f2e000a0c1c78f0015060630a800682fb184c003417b8c1e001a0b9c60d000d05c6305800682af182400341558c0a001a0a9c603000d053e2ed80028257175c00141298baa000a093c5d3000504962e880028237154400341198a9e001a08bc54d000d04262a58006820f152400341038a8e001a080c545000d03ce2a1800681e3150400340e78a7e001a071c51500050376288800281b7143400340d98a16001a06bc507000d0356282800681a7140400340d189fa001a067c4fb000d033626580028197130c00140c78982000a059c007097e0012057c007097a0012056c00709760012055c00709720012053c007096e0012052c007096a0012051c0030966000204fc003095e000204cc003095a000204bc0030956000204ac00309520002049c009094e002a048c4810011023e20f8008810b0d340044081850e001203fc285000901f6141800480f70a04002406f84fe0012036c27d000901ae13d800480d309e4002406784ea0012032c2490001018e123800080c30914000405f8486000202cc0db0009015606b800480a703440024051819a0012027c0cb0009013604c800080970254000404980de0012023c06d000901160358004808701a4002404180ce001201fc065000900ee0318004805f0184002402d80be0012015c04d0009009e0238004804b0114002402380860012010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x2a72206c40d00120d1c24484a4887b164c5958598823f0d0411d83eb090a128208eca8d023a2b6408f4439953a10f45868438825704ac546418f831e2a5a038c23100e1174e21e8a9c886b10d454e43a5874a2a6a2e8c65115190c2e1858a948b9f00043ce4237846e27b22e5c96b153108e611c8a5c8b93210c54945c7847612822a9c2310aa516a646e8a968b4f235c54b45a591be2a5a2d0c8b51529092e000824a8b3f22dc54a450f8006143a2cec2351279166e4268a928b1b211c549457d845e026a186c30d15290c3e1878a9486270c4c54a4351846a0d42188c311152915e61198616874f0e9c54d43af875e2a6a1d6c3ad15350eae1d58a9a8247048c546412182422a322bbc22f0bb90b161628a928aeb25b454c457192de2a622b5c64d151915463238a8c8a9f193c546454d8c922a322a5c9711531152611d8a74859b0b3454942c385862a4a2a3c8db152d151646a8a968a87286c54e4541943e2a7229fc00914f114f650b8a9c8a57259c54c451794422a72285ca1d153910de50c8a9c855710dc54e4287844e145a12dc009094908fe546868f13961932039c2ab00e6317462985c118a901ce2858287187e08fc1438c3f0a1601cc12d8c3118320a1425c826f0502098c265827f175a2aec5d7423f985630bc11f825a80e701cc60b45279c92107c725451b81ee02fc0984515817204fc09d451399ae1a4466c435d86ba2a62288c9af16b2269a265c4cb17810a1e1438c4689831304796450d89823caa285c287189109be1378bec897312e45fe45098f6222ea283cdf505b237da282cd270e3634a2281ce4911d6392a280c005043113fe6b382251ac913f669a8d371a4e34a468d8afb1a2513ee6fa88591bed13de564833489c303141d644d1864a1102266c9bf09610f1e47388e315510ea643d887f06530ca454e4359866e0d1419a434b81de082c10242e3881e03941ee42c98fe6135c40d42a18c4a18ac10b428986920d2c141c53b0b5509961e38a9c84c30c744758a9484bf0b2454942558c7218ec10b425187522a6a124c2230999091e31a862f042d02c60588359151909063f289bd104502366fa82e31bed002e12384d10482094412b8c8304aa0a24141800b0492097c1308c6318a63194132808d182e31542bb8bea811b2fc4602808d182e31542ce8bfa811b304c6008c11184a30dc0468c4a85070a0c60f82a1047a30ca144c2a1047a0a2461b8c4d00163192268c2431959091e6608cbf09a232bc1238cb089a3095c63f82dd05ce0ab61218caa84af0ab42688287189a095c1448c3889a331841438c47187e317c62a8ad718a50a1e12b8c351866099412dc2451835095e12282831841091614384d109c2095c12d84cb048913861378bee89a312e45ff44cb89962ef427c8bbe89972a4c5df80371779001e6b980071ae913266d780051b61131e6de84c71b7a0a7c6df44c795261fa46df44c59d060f3474244c39dfa271c77f44c195323ca42298f26897f3d2411d8f4a852b3d440048f5285130a0c61282950972097c6014283851212fc1378282897f12e460044bd952e12f46d18da104e62a6a25eca931b421f146d144bb817604fc09c44b997f209745fd44b79bde380c7028df51bee37a45848dde80a304c40288134896b08c410c44b389b21942258c9af16b626a2257c5230dc512b64df89ac8957155c26984cc89532a6454987af12e2065c0d98844894f15542ab821689471f944de89ac877b3b6c1de8edc81b7036c110448b953225b45a9896e890f22c454a40bd817a110a240c9a9168a26c223fc453153110ee21d8a9c88fb25044a1821688f7192c5464453946a114c54e40f18b5e03c423cc5bb044111c60b08163042111b61f083eb154d119e56181ac88c7074c05481ae88c3115c0eb81aa88bf1fd43fd821688b70dcc1b8821088b30f8c1f68aa688ab2a4c1e682cc889f21ac43a8220889b2a5445b8b53117103c62d780f10b55112e4598a94888f25a454c4101952e237c08088d48887074c0e6443f83aa0862219c51f0b2110c635386a3155110be35286ab155110b602882188853156c48344218e461c74554441f91f623d4110441d8fda252c4d4441b95c204da20cc37b142d105646c8a9688171fb440d42c7858e2a4a202ccdd19e5100e69381d91a51100659285b487ff237c59888d887fb22ec54a40dd81ba04a410b43f591be2ccc46e437d82762b8c09a412b82560df21f9c5e70bb90fa643383e887e33c4411b8f12820304041b043e98b7e24f21f3ce191c5d0e6630f89db0fca0e621f2ce91046a3a4a1efc9db13650f3e79983ce87b72c2c21e43d19526103c163439187223cf21e7c3911e750f3649a8a9687931fbc40d43c7887e2bcc21a43b9877216c21e2c1a3036620621ddc189031620621dccb230b650ede546875d0c520eca1dac7b515310ece546864b02e219221d0c3a115190e8e2aa8516874305f40bd8646873f2a4c20782c8873b1efc46e439b88a210ea1ccc9ad16d626aa1cbc68b0d1e2aa21cac81b16ae20621c9c8f715510e4679b82391e710e3e27a8384871b1b2c364821686f7224c1bd438b8afa16242d8438994ce29e21c3c5ab166a16b21c2c7790ab216aa1c1c6c70d8a085a1c0c75d0ab216421bfc61f13650df6092864886f7224410b437990a6215455441198232)) (q (ReplayFast.packedGroup 6 0x1cc623b8a9a8e5b1ec44b9472b8bbe15da391c50b16d6150a390c577042d178610b85e10aed1c7623e84a28e37390472b471995260ccc11087bf0b351c4e3d6881e81ab153406a854e8e1f0a844d444eb89d62a4a386cebd0e173b4c773470984c20862383cf07082e3c22382c67d0c260e4430b827f079e0b722e7c7c10f4e25042e747038e2e0882380cd051a3513ae3808b55152613ac4ed83068e032a4c27589db0b19148629082868dff06d42d44119952e14ec2a3818f023216c2120c33304421eb412046f992621be237dca97062e08843df85a48df314ec27a85aa8de7111c0bd854a8de316d459885ae81af206c06b88228dd7136c2dd85968dcf16e429885b08dcb2a740b586e388a20aaa370ca950f62290422546df89be273c40d46dd8a6e0a1a36dc91909be1b4e29487670b2103663ae86d280ef036406b859280eb01d403b82108db327444da89b08daf17bc4c1852a8dab27444db89b08da7186c3aa46d189aa0922316c6310c5a085a311c6270c46085a367c4d704911b361088471022d0dbe4a78a9d06de2a6a35bc0a10d6b03042be41178142037c2be40f381e6045c2d846998a4a16e42ca46979532152c2b887ad0bde08820d1c5710346111a34ac7a70b9d1a4e31487548d0f0844238809a8d0b28cc21b4029951a050c014811c8837106c09a445388a2114c21b421d843a08b4553468384a6092a340c0bf0af919fe1b6836b0421184609f81430431114e2298a98899b18a4266460f953a28c449f8436854b0a8c15282108c1b251c4a482168c17251c304c7c10b9d181e75a8eca85f33a9473c82f88c0b393c73146039c4638fa300ce231c7117f66fd8e108bf3001c6f245eb9b9e3792263cdcf1bd50bc617884c68bbb34b46a045db9a5a351a2eccd011a2d175e6808d1c85bf0b7c67942438486333a2eaccb5199d13161218cc8898732d466444c1897a184476644bd898212f43078ea68983131475b44bd897a0be43068e7a897b12f43058e64897b12f43048e50897b12f43038e3a897b12f43028e24897b0aec3018e1285770a042fe8dfc8503001c2fc8de6800f12f414082bb000e365a25ec4bd1ba10a0625f82810bd6356225fc49f0bba350a24fc49d0bb634ba24ec3e90bb234621f4c3e90bae340a1f4c2df0baa33d216fc2b105be337a158c2430562332a121c2a7048632da1d1c915046a0fa2113c8930a3a089c35e853707450b9e4ef860082bb127c0ae415b893a056a122c24505cd09be1228c4304de130c62d42a7848a0a9c25f8c4487e30fc426046158c2a1302310c3f10c4119f630a86208cf73b6477646739dae3bb2338ced91dd519b676b8eea8cd33ab476146679d5a3b02330ce6f05f919767238e5c8cb7391472e46519c8e396a327ce451cb5193670c8e308c9737c470346499be6381a323cdf31c1119161728dda899313246ed42799a9a09e2321cd4f04f117ce6a785f28c83349469c463f9a4a34ea31eccfb1a19002e0058cea8c6f002c67442e798860a9a122c2e7048a3072173cc1918610a567a0829485bb3cfc14a42ad9e823d1213fcf3f1e8901ce0398cd2801701cc0058cd484af09fc65c40738c6e0ab417382dd00e6095c640463784fe32f2317c27f19750a567a1829487233cd41c844c19e4a1302310cf2309811436790850c8c2f3c7c28643f19df60fc230acef907e1132e77b84ca8c273bd426544b99de212e2308ceb3098b183c75142fd9d020bf217dce7f05f50f9673e83e5098a3a2a1f2c3e51d31183e306860f1cee1314743460f87ca3a52306ce610c173934304ce370c0f3884302ce0f0c0737e42fecde30bf312f46e642e59b3a0b92264cd9f05c90b866cd82e0859f366416744c79b2a0aea25ec007098e13246c984bd1b4913262648db2898f131c6e042799ac209e22f9cd6304f10aa66af82a889ff357415442859ab60a12178cd570501001e2f582f1000e355427f8d68800f001c6bb45eb9a7e177669585db9a2a176667f85d799e2175666d82df998e0ac61218cb2854f316413742438986090c16f82b118f2315c153424384863292261cc41097f30646164263975e098a17fcbad04c50a5617f8295097e3d3a14ac2951ead0bfe17f84c3097e3d32261c2951ea90fc61f88f0f09863c121f8c3f11e31132e2658f0d09863c0a265c3f11e2d12e625c8f0b09863c0225cc3f11e290bf617e84c51d1d0bf61f28e9c85f70bec2628e8c85f70f9474d42f985f2131474442f987ca3a5a172c2e505f212f46d642f9899236ea172c4c71b910b8617082e5097a36aa172c4c91b710b862638dc6859f0b3c17084bd1b510b862648db6859f131c6e242bb85760b3c25e8da6859f13246da42bb898e370a13cc279057613fc6b842bb800e35fa154c2fd055213fc6b742a9800e35f2142c2fb050a13fc6b64285800e35ea140c2f9050213fc6b54281800e35e213fc27f05ca01cc63e82ce84ff090c654426f84de0b8415d82a918f509be1218ca684c70a1425c826f0502098c13f84ca89570a8422f821709de12aa04dc22f01ee02fc04d423b8476297c53a44b3951a1a342594467951a26fc2f9864e88c7074c054846708c5129611184aa87e708bc1f944438172110a1c4c22f01ea030404d400980120e22219c55f0865128611383a289132a6c5268342890b08943c4432f865e) (q (ReplayFast.packedGroup 6 0x235615884050e8922ee45d8a970a062a52465c02d007606aa434ce5307cb21a473383e4919325e476e48c799ae10bc66c4047808a01240d540418082011c0d548c58b2a2c742cb47698d1a1da2461c7770ea922ae36086bf042d22a645488ab088d22fe0be8220917739241918e4a8fa30ed42ba467b9d5e3ae476a867b0cfa0e443e883cf0c2e205640a8612917328fc2a448b78a762a5a45ac4fb152518166fa8b091bed0be630282f8914b03ec45247e9925a1476486890682432a340918abd024113ce2b0851d0d6213ca076c0e901da084214fc29f0fd22a4a459ca8d09be1db42a648b180fa0862409c1a7008606b23f1cd1b1a611e1e54684df10251c3604382a4896f184c433870c887f12dc3f140098f0e00220e9c1d3087d22be1758451088122b61d2806b0759223654c85ed088d222654e846f02ca10e230ec889111a085a279c88d0a720a1a145c25305161e3a159c253056509be279861d09a6092208dc26f023608821dfc3bf154d1cce69387331a5109ce1398a9a914f219c75e48a5881e04c2451c7c71536030c128489f8a4a088244dca9b08120eb21e0c3c115351ad607b86b4913302c429548978d86223e5258a22910b147c3d48216846b08d4554487190e22a62440c75d01422a3243ac7c700060862438c5cb1676152a3e9c9c5136508ae11581308f8b016c187479d952613ec6ff470788de1cc42a044798b7211e2382c5af165e16ca367c09d016e15f227cca8d0be226fc2a64037806e13e454942738f8a09cc54946278ada189c27786ce8c2b02ec09f81368b43245448f8aa889c72a543ce85a085ff0bfc38244c185fe1852131c7d30e0e098c39a84e3098119863e9866085f31c1c3e982f889730bfc25c44bd89c61c1c3e982630e6a12f476843e58fa60f92317c4e30c5d0bc639a82f0800f138c39a8263000e37aa167c735059d127e2718263093e351a170c73505c1191639a86448487098c271824280e7138c039428189c61cd413182808bf3098c27187350bf11276271826309390aee13184e30e6a0aec70844c584c6138c26244bf89c6098c25f486b84c6138c24f8d4085bf138c13182de8563138c13182b0854f138c13182a6847b138c131823c87d3138c13183e91a3918f6005863c8cfb0bfc33e43f185fe0fc2310c2ff0c41132e17f84ca8c270bfc30946698e0e19a2333c7070ccd0bee3e982fa85fb1f4c73882fc90d31c1c75448678e0e3aaa432c0c30af9218e3ad884a81f303d407c821090c32a6c42fc0c50399217656982048c6b155c31a86d090b71ae410f8ad3040921662018d348e6f26d44dd8aa8899302ac27380f089672a3425984d90d1a1322399c7370e660882426c2d506a22a9a425c7790c661d52424c885110e085a2f9c409018204c22e8ca8d0ba2132659d847a85531cd43e9870705fe344c20185d91a62176c6a582a90be60b842648dd70c9637b41f38e030c9e385c3308e2b0cce39043368e570cfa39ac1c882fb0fa23aac1e78ebd0c2e3b4c7738612908f2a743618a4b0a7921162998414908731542e08c529053157460b482781f6205e10f8204902b3ba47638ece90271d9c2a6480b9db61f1c76e480584c6138c158840505be144c66242d585a60b545534801860609ac166473d8e7a2a5a267c4e5099e09223f8c21f0fd7031409c47e39bc22a4c7018e050fbf141c6f48dcb1ba51a9666b87450d4a2a323eecdff1c02141c6e585ea8fb70e4430b83cf0fa11c3e4e2870e8fb31f944d647d787862a6a31bc9bd1361095e3d484468017138c31b87d504ae002a3eac745195d1c1e74f836f1d41138e63a80b118ed0bfe54d870684c7098c27182fe8fa739d44908e728fa33d1c14a425784ae01ca3e7c0ef0f9b101c1ee47cb8a2632c23e4c40707491f1e4c1898104411f0e07d80fd135115be10b82470add1b5e36b8a988adf15bc27682488f77105c20489b08f7306c40c585a68b4b06840c485a48f6f2a3410b82a10bca0352065c0cb018e16aa068c5b101a216aa37fc1970dfd1ed654c82210d2e1eb40d988228f672a7452587228f4b16ec26d86eb1652164a3d0c5bd0b7e2aa23cfc5b90a5e16d23cecb2b07f91e6e11084e901e11e662dc852f0b6114d620483dc894314d4250437f938a0dfa3cbc9a3133a14f23caca8d139e17c41bb4793951a137c4e282a1076508ee4e0823a8f232a4c4ed84f50b91066640e8199103517d60198413018a03e409845e1842e091c2fa85e08f1f09b4125478d937a2a623c4c1b10316105212cca9904b226f4223478581020c8c10c45c58a760e1a2e1c5c50b862aa2389c3330e2608823bdc33304421eb441147758a761c4216dc2db04311dce23784408ed31a241104763952e292c29d854482a3335c0a88cd884df349c3928d28848b144c66284c2847b091411e826e8ebf078c554475399ae1a8466c427d8ece09f23a7cedb13063b723a2ccd7028e3362275ca9310ae13aa2f0c2750bc10ffe1ff8a968e7f1cc4237872284a32a6c1288b0507591cf647485310a8d1cae75c8ece8d37335c34d8cd88b3f33f4682429d85421caa08dcd270e5234a2083c11b020e167a084c3fd0212112a0bbca99127e1ec44de86f282eb0a7414b821082d305d40bb821082cf059c0b482108b1b13a42c64399938a0e6239cce1f1c4d1cd66c783b51b21) (ReplayFast.packedGroup 6 0x284e276821693ef02bc05684790b6a2c943cc48d59a4e079c69444c988f21324273887f966216d2414c92b120d2016050857c8dc72a7417586e28fd308c411045f994d61fdc3f4459b8bf217f2183ca93060e2c942cd475f89de1b420dbc1b70ebd185e30b83ce8cf727dc41488d485df21fc33d42a985de21fc154473593ee20a440242ff90fe0bfa131c9f710520bbc39a8262897b0bbc4fb88290e6a12f22fec2ef0bf9001e4fb88290e6a001a24fc82913ee127a326c2ef0c990f9e17783e6848720a412145f9905227dc2fc449d905227dc24e44c59052131225fc82913ee12fa435c82913ee21aa16fc82913ee0b7a158c829056108f6414823c880b27dc20243e993ee20a41f4463d93ee18f2005c9f7001633ec687439190fe0e421e7c87f079d283e1778e14941727dc67c4a0993ee33da502c2ef1c2d0f7e31989bd14da24fc3f283de8dc324643704719952624c427487188e071c54381479192621e4215dc55912621b9c3cd428193ee0bbc41482810bfa27e415d47db90fe18843ed4055951a02a40908055035928064ca82310f8d27fe4df8629135127ee4fb8829098a10143ea82de8bb7176c14244418cfe1102040c9bd127e26a202cc08100b208624fccddf0c0a378243fca9b1e5e11dc79842ef9c160bbc7058a9710fe3832177ca9505de383227ecd2109f907ae2ca8b1f0b31079e0f581e7043127de676816d19dd21666898d1f10b127067678e53138112de72b84b693bb229c76947f98c3e27722b2c5dd05e109be2b287f904dd06be0e9821900b606ba3f1ccfd080634143f149f3836a0ffa4f6ca93081e0a6c16149eb905230fc42182b0839f074c0e742a790520a9a43acd071a3621d2427c4f51262213a4f4c8631bd9279e54a89190a52121a25bc901096d27963f687f3042d278e02e81a693c32a644de854a83c30c0c0f082d4854f210c15349df879a0d8c29d8a9693bb26bc5ae89ac910b2a542718885089927565698334901319fc1c44807900e20242c8493b8c7215da19cc3391275272e1428d311a89270e02a821891eb05ac24988f493830f9475c49b982be2172022c30b008a0c4a142c73505090bc639a82f089ff1cd427f46438e6a190a13cc73504f10a0639a82808bf31cd42fc42bb8e6a0aea4dbca250f411fa62ad87e88893020c2ae8448934b172c0d181810441223e445888e876303141d8499f806e13b4098499d9232137c2c8443f9bde10fa4cdc5590eb61d522cfcd3509fa14142cf499788fe28cc0d3499587821f5c10c499389da158a4c7c9c70915263666b86a919b122fe54b87bf11ca0fd243ac4031a611be63eb88748b8f035445f854e88931dfc37c42db8892171a046cdf51bee023416d431b86362a5244fc005044121d61e088748637227c18d4945952a23944a247c98f922a6a30cc097013e18642f385fb12cd262e4a483f283af2a4c181839e83a3075c0e88aa69313004c0078324930f004c0078324930b26dc4e989b28d7b1aec35e8216889f37d42278df692e325c454d497b882e0f2c4d7497981922a6c20983a492e7104c549497188260d0a4b7ca9d112a14f24b6c21f01f60d324b5c937163a1a6239acd53042a3542039c73500e625a4666407380e633924b4ccd719b233145764417882e2a6a2b1c5630da1259e3068720829f11fc518830e81c7038c0a78216884b11fc212854086d305841b488648247008c091445388a624fc54c49658f8213bc10b406980ce01a4188407b810201ec188496384d2092a1a1ca9b08de0d0a2e5ca990b962d442b8496181ca04c22b4c5690ada085a0a2c14502822a9a038c51f050d011e54b854516be169a020c21903a6016c0208047119601c24aec9b11686269a4adccb10baa2a34670874492730a3449c49598eee15642d8469394da1ddc2ac869292af29b412a877712ab15643aa439391de0e4a4a9ca8d0d12253e2f6854e84e709cc54b49478ee216f42da4895912a2a5a4a2c7af09c524f677789351535129604c84a489e313c427782c292770d04553493986760cd249bc5250b72165a49ac36706d21db2497c9310b89240e56181ae894b0a8425247ff952a0c4456183128ffb1ff43ff838291eb2b341024641946219a231fc6410c7e349c6948d1f1a262bea439ca991466111a081c593020616420f9c44703e615d2433c47f14622222334ca9d086e2d3428b46679bea21cc6fb42fd85fa19a2167c2fd0ccd0a1614282ce8e6b01cc673466990ce19a2172c8671d7d0b86170873505ca377246fc2e11bb1218e1708dd685f739b417d476d810e237a10ac2150eda2a32430c47d11e91ade2ac886280132764004463594961cc443044c9814e13222f9c0f70be5173e3f685ce8c17224430540df81be1ada270ca9b08de138214cc29912050efe3f98634877b3b6c76e83bd077d1ad61b486b48d4b1a9466c45d58c5e175248bc7ff0ffa085a488ca991462068a484ca4b0a15208626d8820920b116c12543f587ea2a5a481c3670f1d240673582fa91ff022433f48fd87ee171a47bc20d040e2a9a47ac217048e17ec35788da91e724fc518851691c71acc3d948e1952e21ec525854691bf022410848dd868e123419a44f9951a134c27c48db8bd215da31ac4ed0c69236610f80bf039d1c8e3918a9c91af05e43b946df8f621b7a330c6610ccd)))) (q (q (ReplayFast.packedGroup 6 0x19be48c887b15320d7451885ed079608820d9c4df12322a6451889cf10e2223440c81b308f110364798a9c845b11d4116840c81ff03fc55b41e9819219bc09841e583d2079410c40df82de037a122c2450faa26aa464c8c91db501b6164847c80cf019c036825e958b00dc01a85aa958711bc06281c490bf11bc42f4ac180ce01b422a42e387de0b8a122c5d5135609144bd4abd8bce111a141c77705052aee13985449573138c4468316956f03dc108481b89be27144f2881a956b24fc44b4495892a29b454e4ab39a6213fa558c717095d2abe2fb85e312cd2ab626d85bb0b25279e5af89e6950f380c32649298fca2a1a282c5650a0a1ff2412c7b110491eae5498ddf09f617f23c0c08d0462113a177ceaf1326390432d866105dd0ab6156831a89931324110453f952637842838a80852f24a452787810a7d05fe14b817e855b1eac2714295855a0a52555c3c7154b151c5aa841494ff22ec17c45dd82ca22ba142c5db0bba0a1250dc0a709910bee72982fa8eaf087c4dc45958eae1652399c8df1bd91c8672a82fa8c5b1ccc22744458c5a1c821e5c52511d222f2075c0eb14350b761e58444855711fc51882aa84ff09fc16e4a63844a1e624a1c51f089511162498a9b082e26f453f8973154a298c1b789411286219c23787b1151a0594222826505e60bd448c844b0a3e085c111821101bd2a9654d87e51526104a551c4c9143d08e64be8238950b2d543604a7f951a124c0bc820b102d29be3718b130735294e58982aa87ab25041ea4a4d847a130a507ce031325282e7198600940b0bcc3b643f1864a0ca21cdc2eb07350f3e75d8ecf1dd2184c1f8827f079e0b7240bc0e1102d131e2b284c688cb119452946bf92861afc2f185f712751ab6356899a911f13d43bf892e8973038448543cf879e12e47728eaf0c0d17ae6e585ea911333f468285d714fd20267218e568bd7131c5328a0f09f637842f547fd99fa12742b28402888b114444441e188ca111421c41df83c2077c16a47e784ba0e3a2afc0ad014a0c6a1ecc55f07b11e3e4e08ee28ebf03a444146f99db61be476e42ef9c4e0bba349ca6b0ffa223a0bfc2f30f1d00460bf80111011190e3ae86928aaf1f9c2ab875e8c33028c362861885c3190c170427984f20b82322c6430c890e4613c8644855b0e44156427f872209fa326ca050c9928265028e2c93272814715407380e6282a27fcd4b09fd25ee6718a0891ab29b4526448395a6120a2b7c9170add178635e85e091070584537485b91aa2a522fcc8830bf115ae2b58a8c8213042454a43d590f20f523c8c791152518c63188992894b025425243f782da216a109c3f704250f4e1e98a948c4f271c4bd40e38fce189a01cc037007101660248058819b0334071486d950a219225bce41096d1676436859c84cf099c12545218a72148245cc777057521ae48e88b885e321ac17842ef9cae38f41774aa19bda380a16dc6611cae0b6a54fc16503220732544c1c50076073243aca8910e9244e7198e3c899302ac264449f92262aa2142c49f05092a4654c89bd0f62111a4dcc20b1371242e105816b040921fe495890a8aa714c42a940f188f221fc0784a8f880a175a214ca6b0fde24ac2144a7d94fa269a4adc95b1411283e7008a0e94fb26f431c863b13ca29f2544c5dd1a61165e23c84a70b2d2a1e49f8636950b02c42b84733846602322eec5051a2514062ee82f083bb30ac6588a8d187e210c33d41db9a4e34a439981dd03b61402541c2e51da5177643785dc8f3b13a43824605941e18143ce4a819bd2299253fc4031a6125ce5368417127e18dc3f2897294fb11f45314a7b86da0dac3b64a7992960e0c250827494ef09d4123851094eb352427f4483953a0cc404380890cfe0992200cedb132a3b721a0c79908f21002109c4830682084a539c25508fa26ba458c02b116126ae6708a08934f26ac5b389a68c832a7449f864094df028443242ef9202394c45383e505dd29966ff8a0e94c726b45a389b083572bbc0e341a983522b640d54a61880a341a4fbc5250aa521be20285d88ccf37d46fb866710de2aa2297c52f13ed143625c83cf8a1a0f3a52ecdd51bd128866ff8a0f1c4d1f763ee8a0e91ab28c451047db8f622782090ca8d04160384090411b91aa001408d470b9462288a16dc9010cda229c7698ee70c261f6a109c21305b512fe25f82f085ff19b4453870b05fd296e26d881c82131ec4518810894b33b6c5008edc8ad71a242f6856a8ad315a410b84ef0491242e48587ef120d295e3f9838c94ab141c6e54a53888a174a2fec5eb0bf91abe35786b1042d294611784aa949b0e344254a4789b216ec21e4a439476085a3e9c7e50fa528fe28f82a08d271b0c3494a3b844612aa51cc6c50aef17ec2bb4953951a137c4e283b2908b2a3430f89bf12a5081e10d820704091b8623c843c8d832a5c474884487b31b041ec4609951a1a3426c847a87b314e403843d7862e149422643d58f5218221e9c5290dc10f2e1e983cb07ae0f641ea8535153528d60da854a945f02240b34a2d8d320882514c15f104d26ce4de87e513651f766f08a931baa37a43ee479b926614fa3ccc7990f35289e11886108943147c2504a218f62112a50fc945063528763d4844a943702841b44a198f52138a50bc73108de145a50ac7790575) (ReplayFast.packedGroup 6 0x49c0928a9907e62a3425d820b03ce048c04287ad00b6053c51a836283cf02bc00280ab079a271c77780fb08120fbc25d83ed04162a641f987ad02460c7c0f38145068e2a4c3dc87e50f8a09020f3c0fb08121fc20e0c4790b6600dc4b641a593aa248419d87d1010608bc3b68eef126a022c07d840904ea0e0c0d28eef092e2a644398409140e271c07d8275070617dc55785e3043e09540e0810f028e042c3088205030202b405387150e4a269423f81be838303ec20487f0834b1fc4777892110e6102450389c7021e050c0858611046207043d2805b03ce06941808ac9053226844c8830683833bbc29d80fb0382049438887770ead070610f8eef0812281c4e380fb130603240988037027e042c0a1810f0dfa24bc0788a9308ae09b44bc81c1035d260e10f8eef01f624ec4dc47d1951a0a8444d8eef0812281c4e38a8d10e63bbc07d8409043e1fc43e883f31531258e105853b0efe087c38889b902be07645368ac90359226e2fb829c8fa32a3426f8eef081203240928ad904e21aa40a58219046208840cc83c50fca2a4c3e88298860f2a4c19983068f4b2a642f48a330f4a26920dfc05b034906062bc81c1037e260c44d4045815a029c0c089a50aea11fc1da804490e7093c4b147c5963e207a091c6110432048c09a445795321eb4439431f952a115c18f87c493bf2a644de87ad0aea06d44ef45638fe609542b1410595c222447778893020a0a8412a8a8d0ead2b8654d8eef1122025c25387f30da20efc01b896c95bf094c14c469794661a5a1a5c16706952b762b18557006e22945494adb83a206b20d4c1a915352b6609c8025026127fe57381329213242454e495b927e27fa122c24512b52b5e02288b106252b5654c85f11466068a484c90916d2211a567ca330a8524164828210914f17c45198570911b104c062813100622b140e9884b84ba072a2a5ca6d10950d8644683610a9506a6135897082330c0c08c805b03511976721865d0cc219b433e82950c2e184c7738ed3114e24044898e58959311fc2288540957b057c105846286930d2454b4599887a16642c9805d12420c2a4fbc9bd090127264d5851312b505ee0be817b04e110562a38acf082925d647888f9155111ce2398a4b0869249e549840704da0b0a487c5031c3d0936126896287eb2a5c49383f490f339541f2442d864211b2015c02b085921d62f88872817304fc05c813890d7149c17c483781ca103c3704829819211121e4c7b1137a0f223c6c47d157909163178cc5199a09122cfcd0510b234842cf4395876a1e341ca456988be15a2410c097155d1f6e3ed8a98823b0a7c04040238286008c08e43e9854e18bc66689ab1a0e0fa443a84048f9f137c4e786528f5f04e445686108f5726fc4d4476192320f2a398c85710410a1624e828485e3344c178452d9b961eaa143c52d050d054666b8cd902a227da372c6c30a7910a6487888b08511b860a18031083508ee3b08a2b047519be54e84910dc91016153862f199a26ac2618405111233f424e84030bb518361f787ce86930f341a486e680db0a6c036458f9232137c2c74469953a28c423440d98ef2036224ac4df08f511a6306843688bb21dc41444338c6a2a5a1d9c273106e0b0a0f4c22503d1099654e84370a2e05b431a406d80f22a640368a9d146209941d9836f0866145c54b8a49148a15643ae81df09be10f43d089c9148e2a6451884df0f6210f443889750cdd10fe22e811e886701b454e887b152d0ece314806d153a2a5c207826500f210cc21f84691492291454c8a9b04d615640af80c50eba077c3078731043e1b2436587a90f5e18d410b81d503a6134c018843d0dc22b443d089c9076511a62068a98887f01b454c8265152e10cc54e840f09121032219c06d153a21ec54b431b88d20732168c3e70c9d01b6247806c83bf2734435406d953201b403c8a9702ca2a6c1b28629075211bc43389bf05c622bc4a284df159106ce28f88c482330b4416b81de81a323ac426407781a20462036ca9900f21d742ac843300da0d9454d406d80f22a5c03685590eba2a6403b893f036501de54b848f0c5215640b5875d12322a644e787b109be206403b86e30636219c54d431b9532251421f831a88672a7449f81b280db01e448c875d09be156454c89cf0f6210cc43c84950c4610fc37083c500da21c2568c0e50c2204f20f2c753131a08820efc1e503bd2b3e1398454959b17b4565c6a10af122863a783d7101509961328a6d153906ce54c87b103651b7e48c86de913b00fc10c426594da09941b28a9a892b228444e838084cb01e424a826513322a644df8a9702ca1b8c54d8a990eba156452388670f622ae2564c5590eba0ecc3704265892a0bdc132846f15352b1e2e385708dc31d7437041b38366137c21e45ad8b662cdc2d64ab79232137c1ca49558eba25524a4ca99139e179c4a4835c92132a74361890892eb25d43d04a0781f6281a07fc0ff042200cc1a64a07892e0f724fbc14b04311cc654e821f0ab21d745238a9715322a6c0628a3110f6183c0b686c3156e1cc4503863504a2071443881d904ba1f1c47485b913ed2ade54e8a9710f6103454c42c780620b1a479ca990a5726fc49f8446887f14ac54c414982922a9a16dcdd3087e37bc4c986471c82193432e82da8a5717b4295817d0ca5)) (q (ReplayFast.packedGroup 6 0xcc2b1837b045e084412782991535015620782230066259c064896080a301441bd822f112200b41c681a5138a3bbc01580d7106e0394536840f10f62a544498b63112a087c03c80b90ae607fc0fa876d0eba137c02a85e5010901565648041000a093c23c859880a3069402a89c51dde00ac06b883701ca224c448802d04aa103c14d887b152a225404b87f309ae15b412480e3006e106c0a38111022a043409f821f00f2281c28d81ff0eda1d7402f80630ca6060454c839f124217c402881ae834b2714777802b01ae224c448802d04aa103c0d287f309ae15b4124803701ca106c0a3875d0ca617b454c41a591262244016825506f60e342ef829d02aa2a643ae87ce832f2a344e284df076d035e4498891005a0954777821f01ae0d5c54685e71531035e10b89e515ba031454d402d9dde224c448802d042e279406b8a8d094a00dc4b68a9a8317085451440d79dde03ec3ab402d912622440164085810a0a8426f8767067e194c06481470271021654682a1138a0212016ceef01f6125c3ab8a29151a085415089c509be15342f38a988057224c4488eef1526053c01580fb043e00b454d896d006e24c404187571dde125c54987e5151a0a844e284df1452022c10a879308f61aa406b834e823f215c28740d7815e01ea016ceef01f604e42048a9a80572a4c02a889110f622545b188930056047c0168a8d0eb2271412a80d709be2a3206bc54d0bca15a2024c037069900fe354847a805b1ae45368a93029e1f9477780e51536102410f802d1dde03942048a6d029e2a6423f893f084a1504213842b15121eba016ca99127e26f451985410e0e0d9427087af007e00b4118830f061a24841da80d70dae1ed2021c33d066e0512016c043005a071a01fc049007e071a08fca93023e2a3454c80e306f6179c1ab411f84162a64449889104aa29b4549893f1366105c54d80c51dde039443d889516c6087c098803715b202e40758a950ac60e34564811e829f031454d414183aa06fa093c48f08de177208fc15f126a1c343b6806790e6010202ac05500cd046672588bb0e11019e77783ef1dde0a4c0334055912221ec44a889300aa2a34150821704463bbc54a84ab09a62a4c08c8adf15350466777840f0116087c07d876d017e267c3f9824880ab22444498a991dde0a4c08c825500aa0fbc0228a9a80ab2a344df85e700a9046677780fb1126224408c82a10eae2a3208cceef01f6125c54c8a290eae2a344df85e7116501ee23c82210a6216ca033ceef008a2a6a02aca8d0eba137c2a6405180fa1ffa022c0fb092e24d429a402b80563bbc07780450d861d5a022ceef00562a640778045127e21ec54a889316c6224412383bf06f621842bb85fb0162258a022c21f00ce0114015888b11222254449887b16c62334467814f00a2222c4488895112621ec54a8045119a233c0158a9900ce053c4de847f146601ec1058eef15260a6c041808b01de09cc0ff87770c86049c562833b023e01541cf88dd023101ee77780ef0ead014654c8eef092e0224041808701162a4c14d807b14da24fc1a581971526103c54a829b092e0d640778273006e27b409a8051064e0d1c0a18141153603bc24b8a95126a14d4439818b08b1065e38284790312065c4f0418b863e086203dceef01de26f449f854108b60b8c093890a80cf3bbc01580ef0eae224444a889310f62a540228b63119a233c0158a99041608cc777814f1526103c14d8083011603bc49f827314da09540fc81ff0eee0a0c564807b13362b1427684f10dc204d41cf83270082019c56b414f91260114466802b0106022c0448eef092e053c117801312ca171414182250695053e7778045153610244488895112621ec54a8b63119a233c0158a99126a1f94224808b010603bc49f88c104e61c343b6814f10e6092c0c581a50d8a17dc2f1893b043e26e20d2c3b50fca26f410b896509aa17143828947103e0e543c185bf10aa247c1bc8421144a08e20c5c7bf068211e411285b3006e20e441e8719144e04d20c0c21713ca129c26a819908f2164a093c95912ae16242c283bb08f104160188134805722444498a8d1532225443d8045119a233c0c08217024e2794777864300560854514402b9dde0efc54682a10aba1b4401b80830aae09cc549829b073e27b4193840f01f6133c03c84df138a2a541a98793016200ac0878a9b020a053a015c03708f208842d881eb0462089402e899f026a014401588b100ce0c420c0c93f151a271415082731dde08bc362889b0bce0fcc0418a9b081203ec064855d0e1a1db449a824b07560ed42ba898108f216c4382803703d1053e149876d126a1a0a093c4971ddd043e0c4818b103d04162f981f70d6902162f2878680f7224c4488aaf06f50116082837b045e3bbc386804480d301ec03483aa808b3bbc07d8893020a09d41bd8891070621ec54a8b63008a091c2fd85770162021430c8a98810b2a3454c886112c5011643d8a95112a222c7778079020a0dec117889304ea22441c18a9b16c624d43b681a5152a3bbc49a822f0eda21cc2048a07138e03ec13a8383092e0c9c04285f7043e0a745468a99155e178c12a87f11532043c0a38611040a01140c04085879a3bbc041853b011607041938eef126a087c00283cd1dde102450389c70a7603ec54a89df0162) (q (ReplayFast.packedGroup 6 0xf6412a80d70a65016654e8a6d0162210c54c835700b211fc1ec81e714ae020202cc0a90e8a2a4c2098eef153a29b478d8cfd18560a9c31780731a12090c0e0859f1c3e2a5431e863f15320bbc2098a9d14da1d3431c863b0c6609541bd81050dba14f402e83110c6a0c34062805885df020421f87f31a26235420187f10dc21f8c6628469021a046402084ff0bb232c400e82e10bb612fc2b488df0fba0f9c2b18e3305dd016602c83a6856f2a344df84d306a50ad656b82b7056a04d409e83bf1051161654a820303fe10a411f8a9a8433013c10c4029938e26fc014457793ca058a2b6c0d70de115a65498de1011a192a2b1ca931bc20234550455f8b7e248c2d845238a461ae454e8a9b06da0dac3b64553806e105c33c81308a9317c432945238a46021c0448a99084219fc54d45338a6e16c2291c087011229b454e867f153510862108a9c8a4325d4725451b8e8a101228cc1eb0e7616ba032c4df07010086032802104210d5648c83548a1f273c2f88786829b00dc27a85f282770534553405391261b72027c053009e04ea27bc98912dd04160a1810489e3137c2a644d78b7223a42a944d5819e10f2267c3111496174a23bc57314e221dc23b44ad9092085c28f86dd152d11ee54e8a6d10f629e44234477921a24ac3f7890688e30f3445b895888d33314615884313f511965a8881c88c324c414143c5953224643d8887b14621bcc50f81271535036e0be8819078a036a22dc87b152d116636d87670a522cd42c74457951a137c3ca413b82722afc09d44478ea61fa40a8443f8d86230a210c93f084110ee5528a96886f149c0018118885b021405d821887d32a3454c85f1137e0fa41508ac687eb2a5c18b87bf10ee0fd2215c311149607a2213ca9d10f611a2210ca3303cd106e1498a06876f273c1db43f99526215c2c643e9953217c41edc9bf03450f663a8874d03cd0f5623f8a310ee60bac54a43bb90020862036c06d04962a321dcca970c6a15120d5c1ab03890ede43a8a988767105c2e443af87ca282c72a40cb8a76032a1d1ca970a6623a4525887b150a23821cfca4b06f10e6e3fa83d4872b2a74529843a86f321ec49f870a86e3246426f89cf10490d4e54686230a990d3e20487ea86971f14411433d81ca14d219bc7350cf62a32188c47715350c1e2ad892b07710c064e383f8850b0a1420242ad952a246415642e38d86255a093c365024d0b7e04f889a859b0b7c1f442cb91422a5215ec87710fd012635c804883171d740c5429d812a158a143c8a71531008e0118a8c84b3276c3fc411d8536047211dc91f0475092e14782e2849321f4290424587362a7211fca6f153908e62328a9c84471ddc35641e183c22a720fbc0af0abd07a654e83db0869079e54e854116c610da0efc3cd0765071e3b581de82ff0dac0bf401190fa0f62006c00d0021046608c8e48838327241224019803200540a841bf803e006c0a841a58c3e12b20c1c0e10fe106062de859482c724fc4fb4027859a009c161414f8a320a1a0a0c20d087d01564e68a2b00a904fe18c842c824716e446240e78dca2a72071c2330a4d035e51589b6817317b4138404d858604c4031804d0ed9021609c8ad9138501d654982cb157e0b32037c1a3158d016e05880a106ed01563b5854880a316e407385b2805b276c3e9402b80a22244449802b048e2a640168a8d138a137c2b58b6301060efc045837b045e179c3b6827106a608fc0c1876b00aa27f4512898b0caa196432b879b00b603c202ac02d151a271444888930056091c54c85e704e2137c2b5893f10f62a5444a8eef0346096423c87690a620ee449880551535016e554805791da248c1d1405585322a4a028c891112600ac1238a99005a2a344e284df0ad624fc50689f501060efc045837b0bce262c0d182710caa195c078404994da1ada021c0b10bd206b2019ca9b075e2b941d5402d805a00cc54987e5005613d44988791119e020c1c34033805a2244449802b048e21ec54a8b63112a0efc1bd8275045e2a6c0628eef081e0a6c10f80e50eae057c3b6820b14da0e3449a887313362b2455e8041002a00c4568402d80563bbc07287790ead00ae44988911dde00b406b80e5009200b40198b630056222c06b88951126224412a804300a20dec02a8a9880932a6c13a8eef0ac6087c0244055845e1ae45368eef137a28cc46d85e90a82123c064803701ca103c2b884470346055c1da8055053613dc03a82bd06e2092a02ac5590eb611e410f81eb0272148c0a3822109b62ab4408850e80a300dc2b140439dde035c072821f069a2a6a019c21f005a035c4498891005600cc1c68563006e3bbc207808480672a6443d80d71dde2a5402d8b63005a29b4564889311220954105802b081e039405c8837112a010c43d8a9516c600b45368ac901ae082c777802b081e039405c805101620504091806f0066053c4b0404380aa015c01b856306f6259c11780c90272010c0af804080af3bbc207814f12c1010e7778043049e0a6454d404388e2084402b8461008608b454d406f80ae058c0d3405b90f62a545b1802d01ae3bbc015840f01ca02e441b889500de016c02b821900660212037ca9514da2b241058eef01ca02e4185830f00de057c02040859dde053c4b04033805a3bbc015887b152a224c44a8891006e) (ReplayFast.packedGroup 6 0x7fc0cb8091127e2a6c54c804d12e6065c4de8083010e2a4c05680a7003608040ff81f90ae607d43af876d02ea09b401987c70d2e2a645498197046609b4000897314da26f4062848912e20e940338633077e1de44d7838d13a6276433c856d0a81019e0008a6d020a04c401b829d071a0de427b842500ce2a52048c88300c70fc454e405f817e045a026ca930036080c10081ff03f207d4044808702422a640cb80a9077e065c549829b153201341ee83ed07c626f411980ad014e2a6c02f804914da10a43af8211000209b41c680330f8e018c0f3847f14622a54176887305320d6402083b5004e15d41a3809082432a6c54c804d032e0414054829b07ba26f4119818300be0d340858a6d006e026c108800104da0a74244838d06f213dc54a829910e60ed40d78a330de503661278266815324fc54d8a9d065e220c192409181622b6a031c3c5024e2a5202fc0ad014e2a74197846f064a10e4451847f10d901362038a9a8097051c3508a8c8043392418c8e4a8037020c1778a9d14da2a64010801b12b624d454d401b8a46012c00d802105de2a74536836f153207fc2b981f5026a013454c802105de2a74536874d010224d454d404d83ce11fc4cb881300ba014c54d893512e602043a486390c7609541bd85cf0d2a14f4549827311a2234c1468303158a097a025c02105de2a745368a9900961d3404089351535012e54d857305de2a740fa81ff153204d41b78a6d03ce265c02e80530a4611fc409804d1232387c67e807918560a9c31780731a1230fc42182430382167c0ee888909fe372c431863d0c7e0b845468745196200840548e5f1e3608040fc893512e63bbc04081630c6e1d0c31c863b04aa12ec0f5837b0b9e15a42dd8ec7152637841f38ded02410086054804d1242022472f852319fa01e461582a70c5e01cc6848c3f1086090c0e0859f1a0a0bbc54e8a6d1e3618f431f836f1d5e2a64101820103fe15cc0fa829f028a3bbc54d8091152a387c010804b101a0132025cdcb137a2c7c40187e50fda1fcc4b98df71bc20e3476381e7030238cc23f89970bae204c02e805313ca29cc12a822f0eda0bb402f8063066a0f340258a99137a29b410085730eba179c06c8357034e194a025ca8d0096029c00185bb0802146423882a9006e139c30a8436834f051c3f84181987e11a406c81dc828b24d454d404d85de2a741b78a6d009a11fc0f386cb0d920f6454c89bd13ca26a449a8a9a809b0bbc54e8a6d0a460dbc54c820103fe07e42b981f5009a04d40d3805d028a1d243a686390c76014c1bd8217153614f434a893511a2234c53e80c50aa616aa0a2ca99137a01341778a9d14da0dbc4d48935153504d654c89bd05de2a741b780b106ba0082026ca9b05de2a640268091953a29b443d860f0d921b2c4f2406595260c0c2098144809b3b1c29181ff03ea2a5470f8021102606b40d3805d01220f34491893312622a4c2098de100f215cc0c080a9126a3bbc14f80891cbe148c67e8c2b054e18bc0398d09187e210c12181c10b3e0bbc54e8a6d1e3618f431f836f1d5e2a64101820103f226f411d87ed0fe60e340f38053144a27945398667155208bc0e488c913a60bb466c8cc508d2013449c88890062372c27f842d0c8a218c00f864b0ac60f9c4c9865d1c4e29946f48dd3080a0194658409183fe07d42918021034e01740d688131d8e02a449a8eef053e397c1778a9d14da3c6c03c836f1532080c2b981351122224c44a82550fca27944b986eb0a222a4c11786c90eda079c02f80630122372c032804a826b0bbc54e81350d921b2c4f2413585de2a745368a99121203140ff81f50a4600840d3805d035a204c54a8935011201e41b7820103f215cc0f3853d00a628ac51283111492071412e89bd13ca1fb43f9897314e608bc2a9876d05da0e1428c85ab00be02143d0873b000a06f4403830b0269051616383ba809733f431e8c2b054e18bc0398d090c7e30fc42182430382167c3228de11526387c536820103f215cc5468cb103ba1d1444484ff10c637b432383e70242146401b86790c2a012a090c8431d5e2a642dc880b0c5a380c4c9865d1c4e29946f48dd3080a33144ec89d301ad024654a829f06b20cec40788dd06260e040488a8d024223f40a2430b8bc615d2054c2ef08522a7200dc01f00362a34054861102410bbe04480870cfe2a6a16dc5bb014e1d1c3a084d501e10b0e29284d6856b03c4272821683271394078413588f201e429181ff0ae607d40f5859900ba162c26d81a704421a6401040598e921d2c28840218112021c010867f1535012e161825f026a0c9c56b402180f230ac15388430c5e16140418c3f04860704025876d00c6017c000808700422a5404482ed0a460dbc7578a99040608040ff81f90ae607d454e8a6d153624d402c87430e761d043ae81dd1112064c4de84b0832733f431e82a70c5e01cc684863f108630fc12181c10b3e13fc170875d151a02a43a28a9d14da079c23f8cb11dde3c6c72f80b11c3e2a542b98a930826020428887f303260c9c19d82c3004e372c01b811910c61bc42dd85b90b02202c02989670cea331476382851c660b6a0c9ca93082602c419a830b079a01740c98053056a097c01b8ac50512212a02ccc3f1cbe2a6402c8a9d14da24c44de87e512521b5425889d70e92))))) (q (q (q (ReplayFast.packedGroup 6 0x30c44683b3010900a61c780c3070d008e0418931153224fc53680271536031400d8203040207fc0fc8081000a045c0408005010624c40438089153224fc53680271536031400d820103fe07e42b981f5112622445b18255004609741c780290efa031c56c84171365031e063825d000a24c449f80c5024e105c4e885530fe216cc30880d70076217c0f34127927e26ca063ca8d137e12ac2668ad5045e179c152834f0eda09c40a581448053020c498857303f207fc1008a99004e2a6c0408005004609741c78891112609545b180af015629b4062804d003607d43aa895513360e1c063838b151a00dc2a984ef01861db41208515069a29cc14f80290289045e08b825d071e016431a803b010a10242668a8d024e18443a4837d006e0e1a093c4171365016629e83d51445008e448889304aa24fc53680c5039607540e980230ef20162011c95507be2a34308808506fa189c011408181062a6449f8a6d004e2a6c062804d0036080c10081ff03f2285415d84790e921dbc3be8081126224fc53680c504ba16b401b855309d2030c1a689af044220c44dd89b507260d8a040c1cb022e0ea444a8a9503aa017c3b6808110e6016604284170812016208bc0c515860714188853c8187031401b8553069a269a02fc891112608bc340888100be0dec05882b6809f013c0d640a9815218cc54c88650186220440281170162152c54689fd13e226fc05084d311aa1e8c3de89f30ae904863b6800113ca18c410b411795322194061880501620f6c546410d8ef2286c54a83a910ce0c5c1564027804e2a6a063c8810d01009e2b981ff0402080c54c801b009a031c0138089010604840938777152a004404381f908ee043409380370eee2a540088147006e2a540088945022e11fc1558a31153a174c0e1832500c208bc509414788f211c443387b3028e055401b8a95045e039c50d815282ab0c940ba8435066a070c4908aa300c10436549810d02aa13bc117894508f60c94155415389da0c5c50c8216824f1ddc29d855f152a004414186f101e2251c499894511ca045c23f82ab146228f409a8a9d0ba6070c192857d04aa1cdc44080a082432a6c1018027152a006c0ff83a8820b13c454640279536041409381ff0406006c21580c7009a2a6410081f90ae607d40aa8a930112021c0418a6d127e054c3bb84790c86108409081e701e211c4546811d006e118c3af821104da249c013814482ab013404188b8820b049c082812700362a6410181ff1536054c5368909024e224444981ff0402080c54c801b1536020c0a980c70856021c04480af000a02ac0fc81f514da24fc32184210242079c546847f08c61d7c020821104da1eb44de8027080e20dc0aa8033077e06ec3e38217008615d20aaca9b010e02243af821104da07fc0fa87c9106e03240dc83bf02aa1112082ca93153208040fc8573010611242308037153603141a689730261009e4de8a6d023a190c546893f096225cc2888027020a27644e980d708e1055605881ac82a711bc457414794da2ad2093c1ff0406006c37140c78d86006c10181ff0dc62a5406383a91535031e2b981ff04062a6400d804d0e8e2a5404180790a761d04063857303fe080c54c801b009a2a5404180790e82045c23c82db044214940f540c79156049c4a2847f099e063c06385a30539028605880a10a9904d62c3857f0899031e21e80c70de1049e23c80f1018e10f208bca950f7a23944a2847f099e0ffa086c53b152a11841a0893109de259447283090b51039e0608061882604c2026c04d1536039c03083df1531042e54684df0aa1039e030804d153a11bc00d820303fe07e4044808300c6112406189310fce071205fc5030e71018654d804d00362a64101820103fe07e40448153009a006c54c820103fe07e40308865021a220c5464061953224fc53681350ae607fc101801b009a020c0448087046608040fc81f50eda0004030893f14da1d6c35c822714661084171870710be066c268406180c2025c04f86390d92208449d808102aa055c05f80e7153224fc06283d508de2b0c42f81170ae200ec54a89bf0f5e0ea416e40e783ce109c23f8a9505da21cc0208143069e13340a34061800208cc030893f14da118452586c309de0de427b837b152a114c46b80e680c3049c0868a8d00c20d3c152810b067901860b9893f14da031403080810e9a18ec4b9837b0686024429e4173828e1d342ab838c82a72a7403180a908de219454a8439073608bc3af8195151a217c00884aa828f2a34062814712e602420a3ca8d127e29b40628233028a0de40a18ad9152a0df408b80230242189a048c3110c6a02440e24145927e0de427b8a9510e62b24020410d927e29b4266834f0096043405f41358ae607fc101801b011208cc54c820103f207d405885ef02a6178c0b9886500c61db40938a4b0d861ddc3ba4127800221940318a6d024e1d3431d8255095a0dec0298a9508a6278a093c86500c629b40408127081225ca093c86500c624fc53680c515b2049c54a83a910ce285c09a81c5039a09a401d8084826b29b424483430819049e1768873035d020614f82a301010486536874d0c7218ec20c411788de22ba05fca8d137e18a43ae894e81532a7423781e8812300ec3d7406785da0a2a026c0891536006c54c82030402) (ReplayFast.packedGroup 6 0xca11ac8c905ba08d41de434d8a721512086c4e90b76043210ec21d069d09ee46482dd04f60e3a02ecdd300b90b1601b84f50699034e3a9898d01a5098e12782c504c50ece46482dd15510ec66ef8a930e660e4a0becdd51bd205f21d3c4fb0b35007e1d285fc803b007c00e808c874b0294053844e816702bc059844e873b005400b808c872713ec50740d3913e0542067c0d3019e20621c7cedb1dba2324405897f0b850bfe4808f1d05fd0e36204836501c90e2e3358679135d065676d8edd0e9e1f5c21b40e581ca06521c2ca8f065d0cde689833686fb1c0c1be43819db63b74464897f0b410be621b82f886fb12bc110437994ca098a1b9c91510a62072148c2910d050486090852684cf1ccc13343638d3e08da1aecdd305b504ee7248e4b01c60c8418c813a866f298419b4357832e169a090c69f02410d4e062841302610b6e12482da86870184565434180b234f20e9c1d308650b8e3f082e2867b344c2018500854b0a9475c4267941e1f7c13343379a360cbe20189ca854f33f4153432782fa17aa186ca9712621d8a185c0fb0a690bc6421822a85df1a1454e42e38f4e182a16fc91910b50b7676d897f1db906561f78194811b023445a425b950e0b1412d42db941e099c162c9f91bd1097e12f8b070589073e0e981cf04ba0ee2166ca95110e250a163c1bd0bf90aee07d87f1004a25b215bc7bf0b4d0aae54689cf0209083e517885c822f083c4d5897b12d2045a154c7d7054900fe26e803e8137028404d42a7951e272c20142a587ca10dc72942a3987e210c262429d90de1f54115428b81c21d5a142c36704da1f22141c9cf0e5906c60d081b1103d09e611e885884df2a5c498804684d71d9c22b41a5834a26ac4bd89691499090e1218a9484d308645308745195d090e3d88a4113ce0f4a0a3c63d028d07ae005823d0c7e21640f541dd83ba090a133ce051325098e7028a0884b73814326424f9c06282208ec8df0239092646f8dee8483218c08e407380e6342211ec0731a15002e039800a84770cdc2eb422b866e176210cc3371a0d083e15385d484130a9c31741a5847a17520c0c1811539019e0d285ca8027004c0334203859a0a12100c43b082903de3628820816b03dc05a40438bd2010a0ffc0b307e907f61db8a9883f7028c16f41738b9a05ca0d3c887034d07e6358824883eb24ac30e8906828f18fc0a341eb94ea09e20a3c14704f107a64ed84a283ab1fec0ea41dd847a18ba0eac4ef094901f6689840300f9072638b82c2838b21ec54b41bd893a06f20e1c39d152d070635186a7078d06f628282f0837712f41318ee4837311d412d406b843e05e407d806a816b027405a83730af9040e26f810283673b6c76e89810782013c546874482fb14fc3028a6482e305c40be848a8197104412d4035806a104c06541af953609b44b841a78d8e12820d2ca990bce21c43d38216832f107c54b41958526123c1ee418194960e0c29e406b95361024035417584fe126414a4173841207f40fd820f0b4216720abca8d137e09c2098c9ff026105566f08a93023a192c52a886282a7252c13a894d1475051e2cf8a74828b26f43d3840a828716fc49285b2827b057c0ec81cc820f0c140838768824f2a6448c87b10d322ab4379822081c7038c08c406b953613841a1806b005104862908e4881bf0db406f411d8c8e19244fc8dec822f0a9c261410d8a7624c42db40f18666296c3bd40cb818a08aa063c73110ae136c23240c390ee1472054cccd135502464868561036502160b686c3040902064ed826f08fa069203fc0990efe15bc49580ca80fb347c69a406192ee25f4554405f938a125202eca931bbe13ec540405980362a5a01dc03b1531010e05889030085013e4c68446806300c409e404d998a2a34658851a80932a6451887da807702c444c8b690ae9009e3d689e08047012c2bc401b804e006c101820103fe07e454d8023153a0ca4237885f0ba6065443282f30ed9008e0138a9b018a006c54c8203040207fc0fc8a6d127e008c549841300761d3431c863b0c5218cc1bd8a8d0122016201dca9b00462a4c20980870112020c53680c5009a006c54c8203040207fc0fc857303ea047401d8779009204340278083007615cc0ff82031532006c0268a9b021a1de449f82010e821b2c364812110ca02a4441804108cd013e4aa8a8d08c61b341368489028a00c40a1813c8083198c078403b80462a4c54c8a6d023a2a6c2098079010624fc01380c5009a006c101820103fe07e42b981f515b2018401b805f00762a4c209893f14da00141358ac108f203c422a84890e8e1cec03f807d06f201640f583b1112a0174212830c807700a401d86c90d72074c31a804111220a741bd40418a2e103423f8a95009e010202fc1f90402009c54d80c500462a4c030841315b22a64536811d010624fc026801b040607fc2b981f501021d1c01d826b09120de402c8a95112a21cc02f876c810300dc56280f104ba00140e7403b8826031456c80290842079c23f81cf03a6232c10c81ac8053031456c885f158600ec2164023810629b454d8027009a2a6410081ff03f215cc49880230e8e1d3436586c90576117c00287bf00520974040804d0106008c3a382bb0d921b2c54c893f1536006c101820103fe15cc08680a9024102060e581d5018a)) (q (ReplayFast.packedGroup 6 0x11ec0674109952a23a4243401f8832007c43c407f952a071403f40e98d1217b430d87ce819f0f24067810901d22a6c502832906d61db2084c0cf0792022454d8a7b1106018a067c3c901c22a6449f89bd0792082c47a80cf0112021c54d8440819f2a543d88919038a28c408483fd009205dc0da822108f2033c485855d044a1bc454b44c79962086467e832f0099112e49586e68793124c2ae8a9b098e2a3454c83c90eba041426b43c9898e372c615820919fa128c0398caf022e167c3228a99151a273c26f8d3d14ea090426a8a951c3a11a448c83c907ce378472f8a971c66140c32784d1098e2a3454c84d5152a2a6c36f89190f620d9419482f705e61db411789e50a3e112c43344d19dde020c61f8843126e04ec6e98de903ba12dc268861f1989135e11f8a9489ab2a6c263823e89a332bc54684b714ca33142b5844e820b2a3426f89cf06aa24642c88a3f12321ec454689cf09be1644082851f0bce206a243c525090d131e24984c6899b1aa408f44c795322a34263845105d62a6c3b9836b06da1db2263ca9512920c9a1f2cc2b010627aa1cec38306f6053a0ccc6df1292069c4f240c783aa2a5c498893f139e137c0a28199103a031c1c1882f105601ec18681fb06f50c9e54a86df0f62246451882cd13c9073e6158c3f05460a72059c4031a2633f46158c3f13d608ac263801d99fa2994193801d01660e720cec273039d061e0ce818710b90c8654b893111220f9218dc70f1126060210ec765155504ee615831a80433924725802102760c8410e44c3907a24ba25fc71b08c10c6e421831c83a3074418d88f68977156425d411f8b76047a25ec5bb0f3912ee3bb852e823f13a408f4017841233f40398caf022e167c559884303fd005600a801700c91256062821f08de2a22230c49b14d611821cec04f06790c7667e8caf03fe0c720b9c3c7124605ca18ec9cb08050af62ad82bc86231254188839c858f372c6f08a931c92392c45d831d11f60b1a25bca65064e0074059804f0ff90d563f68354895f291c11044ad99fa2a3c23b43ed8a063b1c72f8507049e1944330866d07d9128e039800a84eb21ec0d38274890312043f9818087db0a4414a8e3307d912860b5823e89333754124825b092a14fc2f5449584c602fe1d683db08ae02fc38d448d8c3e1d94345805e850330ac61f8280854730ac15142c782a218b4163448b86660dc21ebc3d7044111ee00d8a9688ef2acc2014317948a1e82156c317055911d675c83b907b20a4413f881502c11106228846f05d61102238c3830f6509d613a818088d31ec44e78ab68503210c14042f18806344c67e8c2b05e21592232c90110d20f12231c8691d5e0f1675c83b907b20a941e244538a4e0484222c5ed02ad0f7e48082fd10d22a0c33982911d5e05d41e0c2a507810da60c68368870b0b941ef432f865e0e143e581fe879f26fc30f89ae85f32a6c76383ad0c02240417e887908a62a0c76d8edd0e9e0f3c1e182f8874f377c1d38a9287b33b1c33943bd95363b1c1de83d880a313d42ad892d00a1048e1428ee308890146028812285bb2a4c3f289db09ea24c416e84eb0f7e01ea1cec3ad1c3e115c1ed8e270e3629941ce80e288c3397c1ed44579c660eb471e83b707b5114e48082fd05ca2a0c1488ee7078205d2226cecf052a3ba41e043bb90f23ae47678ee9050a0a540b084cb1dc60eec53f84008893089c1df827483730d1c24681b888171ccc2054447854212c2222c4cb02c205d221fc49709362572004ca49001110e641f883b0ec510d6449889113ca1c3a219c3b5153217c4519852a885b1984713866d14ca0a441ce83a5052a038c1f6434d952e292c1a6442b91c62a72202c2910809054e1138152884f113c2fe43cf8ce60f3a0a5c5fd0c0502ee05d814b027102a60548116884b3bbc30942579532250412b441f8996106652c80e30f1d105e757872a882b132c77183bb0e9e21aa208c1fb0441077671982670e36240417e8e2703b904fe724813f1c95070e54b88e50385102e27d8a8683bb3abc7198a971d8e38f41db890113ba19cc15281dc803f007c30042a59d8e2a6c7738ee91db63b743a78ecf07860a9216fce3305bd0f8e3288809059e0f8a1efc29107bd10161e0829487eb194440483da81531f54054413b8276000c0a441dd81360fd20d2c1a50faa077217fc64f0e36198417f43f587ea09fa1eac67307a90f1614883c487eb184c04b43f18e360f8a1f6c4b702c10c666ef8a9309f6192a0a4ce491c960464190831902910f963e0876285bf0eb471e866105be0f8e3368901052227741efc2951dce0f021eec71b07b7198448083d98cda27741eac2911dce0f1613f83c18c2605821ddc6071dc90b96172867087730b9476a43b79c8639621d6ce410cb50b7e7208e588017002c31f42919e3619f2142cf1b0c41058678d861681373c7433e40979e3a185a04ac161013500b630f802c807f00fc546407f85be2a52009c095012e01fa007c00f002503de05180f684770ba4148416f850a2a6a05ac16f016907fe10c823a815702ac0ff426784ce0ec210cc117043100ce01983ac80bf017c546438f93b6213a086c7770ab204320eec1dd13550d7e1f38650835f2a6c1b581ae86230e9453241218a4e1a74090405d9b96017216eca9312620d7a019c3111576) (q (ReplayFast.packedGroup 6 0x29d412484a30722090412d8e5f151a30fc4f58843045600742b28263036a036c2ae84310076100c69e8cfd18560a2c65781171a0a344c68d89cb041201cc2cf8a751b96374c12484a30722090412d80cf153a2a6454b8de11bd22a344f5801d04c606d44218c3f045615947198eef1cbe137c48c8503146224dc38d890105fa118c71e8e2902ee109a06dce1f1c4e0edc71e890105fa118c7248e4b117623ec31686f90bfa03661d781d8818f24fc54689cf09be2a54193891910f628c43d887610bce189414180db04e100ee041803a81772a7449f835480a738f40da83b70cc224044ee8673054a101201dc431051634f46578c2b187e04ec1048cfd00e6045c2cf8a751b96374c12484a30722090412d8a8d153200ec2348e1f06ba06d40298a97111e03ec66280cf153a0b8c49884971086292c72f89cf09be24fc3f281d506e60e0c7638e3301760b8c54681d507061f9449f89310a76273c449837b0542179c0fd88b301e22174057855d14c502ee186847103021e5c5158a2514ce231c3fe80bb151a273c26f882b107a207c497895f044a22cc10240bb932214b42f583f91c52180c1d78601076e1c8417e8a830ce63abc04fceb9054a3b3c1428175082a058201fca951462142201dc28b00a62a5c0678a9d14962a6454689cf09be00ec30c83bf091a187c1bd856b007e2684087809f00022a6c5468094813f1dfc2538381099100fe54e861906f6187c49f84df0cd2060451281450fda0dfc4c289d90b4100ee218828b1a7a32bc6158c3f0276372c1048cfd00e6045c2cf8a75019e2a645468a970592387c1ae83d500a62a4c54d84071ba637846f4829b092e092425183910482096c4218a9d1496397c4e784df198a03ec25b8e27076e38cc71e809f005600ec4d189a1021e087c0c582bb126a1fc404a81fd00be00fc17480d9044202ec25a403b952e033c54e8c2b1a7a10c467e8a99051632bc72f8c3f108604ec1048073022e167c53a8dcb1ba6092425183910482096c0298497151a0f541648e1f06ba33146f08de9096e389c1db8e331c7a027c015893f1536292c29e86c50d8e2794063843115320a2c54689cf019e2a7454b8a4b127e30ac69e8cfd195e397c61f88430276082403981170b3e29d46e58dd30492128c1c8824104b6014c24b83d50592387c1ae8cc51bc237a425b8e27076e38cc71e809f005614f436286c713ca1e9c1a580010cd228945158a9b0a7615744b6876d0dea00dc35a85c50b6a251c01d8933036d031e0c084a5006e25b204ac497031624d404a876c813f06d476383df058e0be2029c431051634f46578c2b187e04ec1048cfd00e6045c2cf8a751b96374c12484a30722090412d8a9715322a340678a9d1dde24fc1648e1f06ba027c14580cf15322a5c54e80530295027e549805d07321f9417181d51c4e331418d849b1d8e2a641db81b51cbe240417e82c91c3e210c6158e331c7a118c7248e4b1176098447d81510df21ff419981d880a72a340ea82e3070624c43f2809f094e085c1bd80c700a60d342c1883d0e09027e54681d50fca273c26f809f0bce189438e82ab105a210440e855d0b121c120a5ce3308622a640678a9d127e0a2c69e8caf187e04ec54b8e5f151a052c24d819506aa33120cacde11856210c6e58dd31bd212dc763820919fa01cc08b859f14ea2a641648e1f06ba3bbc12484a30722090412d8eaf0332065416f414b9d8e38cc6f08431051634f46578c2b187e04ec6e5820919fa01cc08b859f14ea033c54c8a8d152e0b2470f835d153a3bbc6e9824909460e44120825b0a76397c26f814b198a18643bf83bf091a0dec13a8a6714be0a541ff8eae86ab186421a8274829737846f48843185612dc54c83d5036a3784777884319fa30ac757814b0cc20b1c23242c9939e137c54e891910f628c43d88355059211c21c0c39d042d0a561d983810792157a0ccca99036a3b1c54d8eef10862a746e58c2b1d5e06643308e1f1c4e0edc1f189011db63b740d9874f13ba0f0c3fe86730f0217f4148860307820a520a5ca99036a3b1c54d8eef10862a746e58c2b1d5e06643308e1f1c4e0edc1fa89011db63b740d9874f08c60f0c3fe814a87ab2a7454a832710f628c436287b2870b0edc71e847a848f24fc43d8a310f621d843e380488087224c1bd8247008509d64de8a9d127e058c3f6848083b32a0c1ea849b0709010e54e893f0706292c3bf853b04ea17ec51c8711152a076402142df9c3e374c1ae8de9036a10b416f43ff93d2387c6e9835d07fd079e54e8a3303ce1aec2bb444f889e10dc5328e270e3638f448082fd08c50c563b385f1062911ee48083c4836324fc17181b088632a6454b80cf153a24fc21844659d5e2a6471483b71c7a24041e28869121e0eba218c0cf153a089c14581a087ff37a418843fd9c7a11921e4c145094d09ae218811e83fb268c4a941b1848e07a2087c1b1021e0ffa0d0ca8d153207f43d3826a831306840c483fe866714b41d740cf8792033c2498a9907fa2a6c0448087088103c6498833301e20d2c58f87ad0e2611e4274855d0b650036058800c87fb2a54294807e8793124c0678a971532090c11f8a9a84d72a3415083c884ab09ac546422384aa088a1e4c50f1519052e3c0814a819f124c06743af8c060eba1dbc913076d06d671983ac819f) (ReplayFast.packedGroup 6 0x34f476380531c4e1f742b28402805b2a6454b802d153a089c49f81e700aa0014546801f15262a6c24b814b06ce03aa02ac02d012600140168a9d003e2a5c5498a9b00d20152049c255153101a624b89350295015630f89c5077e107435e80a2805b015454c8a9b000a2a4c54b802d153a104c0118227153a24fc0d04055951a0a2a016c16d08422a62011c21f01c2060c088885c800b008c0028a9d153224fc0164023951a0a2a002c005151a0a2a002ca9d153224fc54b81d5137e001454e8107153238cc54b8931152a007c19d8a9b092e0a4c0a0840901f63abc08f8caf0046007c14981d5153a24fc54b8931152a0cec54d8a4b0a760c841c18181159225bc449837b054208bc07b855d126a1db425e868304a609cc1ab83128047344c201815f043e0314514896d011224d415d855d040e0b1420d808707c201a472f8023045a003c16082bf01fe00d434389d5075612243678093031a22540e5825d0b6610ec2e087851099008e70f8d3d1856082461f8843034a08f467e859f14ea051c6828cc50546031c08e83e7019e15946ea82db036a198454c8a971d8e007c6ef817d1c4e0edc71e890113ba19cc15283bb050a18040ba83a702c2263420f4005896203f4312837b02a2057c10f828b10ba08540a985370aaa1f9454d80c5043e057c0ea8a9d127e26fc258862506f603f449889b10f761b644eb85530fe22b641c385b3028616f406b84850a2e285c3c581d306ea04f4173800500aa008c0648a8b0bfd008e23c85870bda0e840114153953a0b8c10b4151953a0c840c0406982be125c0438a9b126a022451480c5043e03ec2048293152a0cec445833102a21db434386cf033e061c0c6830f00d222740e54151818a1a0c126819c81df03bc1f78293092e24d43e64107820e2a3414541079532087c0ea8a9d152e054c1138a33084226fc35d837b08be09943e1819107ed04163478a9d08b617c451b8529020a09f43918a5f14ce041c0f7849e82970a3c30641499a26346c19b89cb028a006434d81da81d703ac3b6414599fa210c61f8c2b065d048e4218c3f1a7a331461581b3037a32bc145411f85260fbc02241179526377c205410f8c5613e2082ca9d127e116c177410392020bf423a8eae81670b9409140a3938a187c20e8767044e112410b80b314ed02662798a710446028c2798a710ace088c04c81f481b72bd42fa816880eb09cc03a40d9985630fc421822a819f331442181ce818f0a9c3a2831c803f007c0af4031953a00c429e40b389be271419f85e50cb2194a02fc90105fa3abc02f409f8d1a047a047ccd719b21a940f286ab0b42040a02fceb907720f641488ec7089900ee70f8e33152e00ec188405d952a21ec51882ac80773b6c76e874f08021f5c118844e803f007c00d8a96806b08340e8401f952e007c0678429153900c65b4850a80430ba414c401f953600d424b80310aba0a2c546818b01062a5c54c801f108a0b7200fc4310076100c69e8cfd18560a2c65781171a0a344c68d89cb1b960824039859f14ea2a3454c801f08d2387c1ae803100ba389c1db8dd30492128c1c8824104b606d472f890105fa00d4041821f01f62a5c7638843187e08ac2b2852d075e2a0c3398e330c02180c067834f0042027c7574031819e10c454c801f152e00ec2018d3d19fa30ac1458caf022e34146898d1b13960824039859f14ea372c6e9824909460e44120825b151a11a470f835d036a00d472f8083108602cc71383b71c6638f448082fd092e03ec413855d040e083454d8a8d09be273c3f2837303aa2a7449f84970316087c07d893105360b1449a8045045a00c41bb88450c3e123401685e70ba212cc52f837b0d1e01ec1ba810e80633abc10f80fb058a103c4988a8d08d22a544e784df153a0aec4b6834f057e023c0a48489060221a41fd83c502ba00ac087802100f608cc35081588043137c266401f819e10c454c828b15262a5c01a803b092e2a340418d3d19fa397c6898de11b96100c6158caf022e341468d89cb1ba60f946f4801d187e209c10688431c66100c6158caf022e341468d89cb041201cc2cf8a751b96374c12484a30722090412d8263075a157424b8a8d0316087c20780fb05362a7454d8ec7008a031411680c7020a387c7578e270cc20edc71e890113ba19cc152828502ea0584265801f0c3e017c25986910062106200fc22b0aca087c07d8cc505760d3c20c801f011e0e944c68eb9004206ea01ac4310076100c69e8cfd18560a2c65781171a0a344c68d89cb041201cc2cf8a751b96374c12484a30722090412d8e5f15322a344e780cf153a3bbc49f80db08d20e643f28e1f06ba087c54b82e301b2126c21f84b10db203c43e1870f15363b1c4eb8625018a154c0a28893006a20ec41f84a70a6e16cc18b8544828b01747138e3300a63aba06cca97086200ec69e828b195e372c5468a9901b611a470f80cf153a0e646628eef1cbe3b1c7198083080633f461581171a0a344c68d89cb041201cc2cf8a751ba6092425183910482096c1ae81b51532210c0598e27076e38f448082fd08c6392472588bb04c223ec0a886f90502036206dcad301b503c648f805481b7020c7638e33019e10c454c828b152e372c01d84031a7a33f46158caf022e34146898d1b1396374c6f08de915263bbc10480730b3e)))) (q (q (ReplayFast.packedGroup 6 0x2a743598ace803b020c70f8d3d185608240188cfd00e630fc42181a50b3e29d40a3828b063a04741f38a951c662a5c00e888f1bc2099c1d68a9d152e007c146833b000a29ac54686190aba00d43bf8a1b0a76157c04480870c3e223c4df8e3316d6299c52f8a4b09363b1c54d8eaf00aa2a3430f877f0a760f3414480770cc6111202ac939002a0ba417680e314b203e40b3871b08c23bbc49a86b50d9e02c4032815704620e5c3b4818903e501162298a8c806b1dfc44a837b13aa13b4144401d803a331469e8c2b041200c467e8073187e210c0d2859f14ea051c145831d023a32bc5468005153a29ac7198e5f14ce297c54b853b1496126c763855d1d5e00d40228a2500aa0f342a3818f00ae2a5454d801f0042017a02bceef00a601843fe4055985634f461f8843063a082467e8073034a167c53a8a951d5e021c2ae8cc5028e04746578a8d003e001454e8a6b1c66397c5338a5f09362a5c763893905d203e402f8eef00a61ff410f88c7041e015c10a808e808b2a5c54e800514be299c00f8a9514d60a2c546801d0aba00d40188a9b1d5e331469e8c2b041233f40398c3f108606942cf8a75028e0c7408e8e331cbe2dac29d8a4b09363b1c2a1815f00d20f341a3834506561d8c0c78273008a32bc5468843187e30ac3fe86f506920792022c0531dde015454a801f06760a3424d8eef127a00844d080fb008a1db4252820708da1b3c01b831f03ad015601083830eda061402a86b480d3007454b803102be2a740028b6b1496150c70f8d3d1856082467e8073187e210c0d2859f14ea051c145831d023a0f9c00f8a9514d638cc52f8a67151a157401a8de104ce0eb454d8eaf0112021c20989bf0a760a3424d8ec71272005417482ed01f2081c37a821f037202140738215041a00dc4a386f10f3e08d42dd80e30e36118477789a30d6a02c40374061918e23bc0f2405f9536001454689bf1346137c04a4055816223ca01ac9bf0a762a745258931064210e4186803503aa12f40c7883d10561dc42388705028601ec030836301ad00766628e1f1a7a30ac104803119fa01cc61f8843034a167c53a814705160c7408e83e7195e2a3400f8a95000a2a745358e331cbe2dac5338a5f06760a3424d8a971d8e2a6c44a88910056224c4fa8a0d13aa022c1e68eaf00aa022415089bf003a12ac25e81fb07e604940d1807b106a21044d640559bc2099c1d680530ffa33640d9898d024212fa029ce1f07ce378413383ad0cc21f7424c8e271db63b743a78e3d05520e12021c03703bd00d6261830c80632a7454b822714661acc0028b6b085622441458a8d0ece17c455883e8803b0224043801f004203bc1088a511519001600e8a93000a2a7454c8a31152e21ec54d86410c1e24fc206815f0736285c10f828b151a26fc018828b151a26fc10f8a9b018a04f4518815f127e2a4c24b840901f6062c02182c5108a15744ed8931058612a425740318962003c07e80cd0a3e217410a899c803b020c0028a99152e2a7443d8053003a00d4307401d80a63bbc69e80311856082467e8073000a2a6454b8a9d10f6190403e8a750806344c61f8843034a341468d89cb051632bc06c85651baa092425182e1023a096c4f58a8d14622a6c49f8a1702be331410f80c5151204f416180d3000e00747578a9d152e21ec54c8a311536190449f8a17043e057c0628a89027a0b0c37c801f08520fb2029c00515322a5c54e8a31127e125c54e887b1536285c062816f153a21ec10f8a2904ca03ec1b4876c80872a6c15d821f018a074c49a88ac806b24fc518887b003e24640b1817715221ec41df880f0fda04a406e88bd11ca165a018c00505161164546402d951a1d9c087400581060012007c9bf088d001600f80051526141c6f08c2b041230fc42181a5047a387c69e8a971d8e00b467e8a99028e34142cf864b14ea0f9c00780311cbe38cc0af80351dde010c01a8eef003e001454980311c66397c0078e1f0a0e37846158c3f10860694104823d1a7a00b467e81470c960f9c2cf8a75153a2a6449f8a970a260f3c4e989d9051632bc18e89eb04ce06d405d833d0fba389c1db8e3d00be21a47248e4b01e212344ba4043951a32c410589eb028a099c0298a9d02c61fb41df804304e9014e17887dd1c4e014c7574035800a2a6c00f8a95152600840078a99153603ac54689bf0c3e137c04a4031953a10a454b402f92560a2c546861f137e0f3c3d5838b0cca19dc0ab83870bce14dc48b402184a60082007ce1f003e001454985071bc230ac61f8843034a082411e8d3d005a33f40a3864b07ce167c53a8d0515322a5c7638cc50546031c13381b505163abc65780691cbe19847198055003e00145498a9500d238cc70f85071bc230ac61f8843034a082411e8d3d005a33f40a3864b07ce167c53a8d05198a0a8c0638267036a2a6c7578e5f0cc22a641458a8d137e087c2fa8413037203140af8a9d127e0a3419d8a97092e03ec4b6818b0282209c1a789350aba081c01b8087008a003c07f868707c204fc36780b1031a1c6c31a8901005e2a7444a802b06b20ef2017c26500622894515802f151a2a5c29d86f50b8a157c499842f021500be01a88d905a60d1412e820100ca0c8c017835080ab3bbc02a849d003206fc0d9811907e101a654b8429153901567198e5f1c3e) (q (ReplayFast.packedGroup 6 0x344c54b8a93051632bc10c8d1b13960ec400f8ddf13d6009467e829d0aca05f471383b7120207ac18c83e7036a3abc330821f137e299c52f89311d8e2a6c4d18991134203ec16289350aba172471982731c7a08ec01384d9012900ae7778457020606cc1d783a7198a187c0f44025952e2a74145800516d6089c0d040219d5e2a7454b80050936000c5498a6b004a387c6158209187e210c0d2823d111e3314151826909fa002c69e8a7505c20c641f3828b006201541d881b519fa32bc72f8ddf003e198471980211db63b740d9874f0fae1ff421b803a804306d46158c3f10862a5c0018a93111e331454e828b195e00145338a5f1d8e1184010871b093a006426f8e491c96038c47c88f104d5009654d888f018a087c29d8a4b12623bbc01580fb069e25b420482c5126a15740128033125e063c25e807b14021bf43778acc80632a5c29d8003152607544988a9d044e2a7400f8a9508661d9c3598a9700062a4c19d800516d6292c2f88a33006226fc44a889106f61edc3ff81fb032e0adc1be403b82fa1c6c71383fc8043001454e8a6b1cbe000c24d8d3d152e3b1c05f8ddf003e05f42b2840280072a642ae8002803b30ac2cd80451bc1000e041828b151a2a5c0018005153a2dac5338a5f007e34f400e8c2b187e210c0d2828b195e086401d89eb02922a5c54e800516d6000c0258a8d0a2633f419e8dd50042007c022853e80432a7454d8a97000a126c00e8b6b14d6000c01d828b0096007c0438053151a187c4df801f0316008449a8089108a1a1c05884671222197c02040539dde397c75785031a7a30ac1048c3f1086069413c8a75195e08644f58149151a144c67e833d1baa09240f5811d04b638cc3278a6714be141c763824f0e360f6c76d88c9091a091c0b983b280972a3430f89bf153a28c401687670be20a1c56a804b04ae171c2a786bd05861cbc082404b937e28c411387670be22b545238257115225ac369822109a6178201dc03b05162a3454b8003000a2a745b58a6714be00fe43d8a31128a26fc48c87b11292137c0bb803f00ba049c16689e5104a239c3b2827680770a2c6578a8d198a2a5c00185031a7a00746158209187e210c0d2827914ea07ac0028a9d14d6397c6898a9b1c6600ec00f849b010e2a344df821f16d6268c0c5802101fe291c06d86b50162119c48888a902e228b201dceef00761b6c546403b99fa0c7420180cf023a15947578dd50492096c327866100760116518887b12321ec40bb83cb006900ee69e801d1856082461f8843034a09e453a8dd504923abc0f5811d1a26007c283800509362a5c7638de10a7e126412784650366166a01ac7e50915000e0018a8d0515000e001801d0516095401a8003152a007c54d80210c3e26fc26f8094806b3abc7778d3d1856082461f8843034a09e453a81eb195e08644f58149023a144c67e833d0c3e38cc0028a9d14d6397c5b5849b152e3b1c0f48052804f2774152804510d23ae476780b31db63b743a7898100f5008e27a89310c3e26fc26f856b0046027c03d40238f7e21441c74003807600740028a9d14d62a6c662801f09362a547198e1f1a7a30ac1048c3f1086069413c8a7503d6397c5338a5f152e3b1c4df8035198a007c54e8005093629ac54a8e331c3e34f400e8c2b041230fc42181a504f229d40f58e5f14ce297c6898a971d8e2a6c025805f00463bbc6578eaf004e28cc4f78cfd0276000a013c01f153600740028a9d14d62a540118caf152e012c777805f198a38cc70f8d3d1856082461f8843034a09e453a81eb1cbe299c52f8d1309363b1c7578061004e33f409d8a030005009e54d801d153a2a5c02f873f003e00145358a95004632bc0258eef12623314062821f1c66387c69e8c2b041230fc42181a504f229d40f58e5f16d6344c24d806119fa04ec0af8403017a06ac06c811d04ba15941f38dd504920b6c0da80570dfe009a02bc057014e02944c68007089d015e54e8a9705c63abc6578eef137e00145358e33108630fc72f8b6b003a344c24d8d3d1d8e30ac02b814f1016079403440579262075403382a102f6015a01acde102aa0a2c657803505162a7454b8227000a2dac0d040358276099c75780351dde268c01084df012900ee1458a8c8007100c06c811d0aca0f9c6ea824905b606d40378003126238cc293871b07b63b74405827b020214c441e85b28007000c4c68007007501be3a7875300d3001c1884061800a2a745b58a97044e0682011c0c5043e104c19d828d0046060c09880db022a044c15c82b280bf2a7454b8005152a012c49881d5137e2a6c062821f0826007c535833b051a2dac44a8891112627d4506837b13aa0a841f981250582068c2b88353026605ec0ab86a900af01ec42087d8809724c44df8a9b043e0314209801f14d62dac24d89a301de00844b682bb01f6062c06d803705820afc3b6834f126a24e424483ab0d6a2254058846701aa012c03d8a010b4a15d200eca99003a2a34145405599fa30ac1048cc50152341461f82a3018d01261cd8a42803b157454b801d153a28c4525887b0e461b1c36289e5152e007400f8a9d000a0a3452f8a670a762a6c2098b6b149626fc518887b003e01241b881e305b21e2410083c70eca049a00ec01d153100d670f83e7036a014c3fe8cd90366263409083dc8063) (ReplayFast.packedGroup 6 0x26fc54a861f00e6000c54d890d10ee112c1838013007605ac2de8395002211fc4a28a1f0ed217b41388044802b1574001802705ee0f4c1a08cfd01062a5454b8e330082397c016877f143630ac1048843187e069411e8cb100a60ac44478de10a06387403980391d8e29d4263814702aa099c168871b1202005417e866d00be09fc04b806913ba3aba013c04f07a6020c016877f152e286c01c8073152a007c1468041009e009c4058e5f185608244218c3f034a08f465880530562223c6f085031c3a002c7638cfd00de0b840aa8eaf1c660b44330866d00be09fc04b806913ba240438d8267068200ca013ca95015a02bc1a4802700b3246c19a4011952a004423e839508fe287c35f8217110a1ea447387370de5013e54a8a97000605ac54d8073010e022433f83a8802b007c1468a9b101629641a4801480832a5454b8a8d057a01f2016ca990aba000c54d802d06da0dac3b6402d80e2022c72f80591a7a38cc54b8041151a26fc54a80730072000c03d82f7009e2904016404f952a140c70e8c2b0412020c4218c3f034a08f4657805314ea002c170815505a237845468cc5003e141c0018ec7153633f402a803d10ce06a40de8945009d01ee001816b00e62a6c194402d839200b43b385f103f2095c04240718106010402c8a95151a000c0b58a970a7600e454d84131262023c17a82f305ee03e445f876d045e0e240608049016201c428f899d126214ec10a876b0eca083c112855f158a01ec3cc8137149e1bdc3748342811f2a5429d80730072000c239826f105620cc1b8408b80062a6c0458b130905022e001816b00e62a6c198832880b3006c54b4041803e00e40418a95152e0a3429d8a9b082601cc00180df0426016425c808902d60894114821b14f60c940f082d50aba1db4239826d00f611545628040807b019c507871b12020bf452e8a211c7a21a401e407d94e20116001816b008900f6541867300be00f413f400f8736003a03dc53b125e20f413740738926000a037c1ff08ed00f604b841700dd00ce67e80328073000c01c82eb00e62a6c1b2866e80732a4c0418039111e2a5a01cc08315262a6c0398a95003e000c1c68a8d152e24c429d816b091e0d94149830b07c203ec204807d044a1ddc04482070aba12f404582f7064a070c2f9814d016a030403d813915b21a8401c815902b600f2045ca95153601cc00f8003152e2a4c247836505260c2c03e877702d603ec04382250112217429d8473072a09bc0cf82730d6a0abc482408588fa0fa203eca9b00e62a5c0418a93125e00dc4b64077952e24c454689c7152a156c05587f7121a21dc25e80c3004e268c4cc85ed02f6263a039ca930106005c4478a96800f080c0de8dd5000d01be774842480d33b9c21240679baa0922030ceef0a19017e777809a80bb3bbc2604057950e0eb2029c21909f900ce019832e809b0594220404b8eba03a201dca690075002649980088083097c5494033834a09a200bc0171526000c54d8a99152e006c249816b0066021c0448440806714ec4988a4b127e2a540e281a707360a2c54681d5009226fc00782a1070607ec2f38a5f14ce09c447083a303821bea00cca8d0bce251454a812b01aa171c50f82c30af61bb4079400d8002095c006876c802f2a6454d8003002e2a5c249816b047e090a00bc003002e2a6c00c8493000500660b5823e802f020c54b8019153230ac61f884315262a5470e839b07ce005c02a804d1a7a075425d8011042e1afc01a40178006020c5498033152e2a5454c84931c3a397c6158209187e210c0d2823d198a131413484fd1d8e010469e810d002e0ec402540418006020c5498033152e2a5454c84930a06387472f8c2b041230fc42181a5047a3314262826909fa3bbc6ef8ec7003e29d41d886511c6607740be804b00a60bfc757401999fa30ac1048c3f1086069411e8cc5098a09a427e8a93001600640208d3d021a005a029ca9919fa020c091404b9c66140c777810d0976202c17f8eae80830b8418c4019828e0c6200bc4ad00321d1408d801680672a64001816b008200cc11f8a9a8083124c001400f83aa11f40074033800605ac0208a95121a2a4c3fb8003152e0264019804480830cc454a890d0106156c54d8003152601045388a97008a2a344b58caf125a12f443b82cb108634f402a8e1d1856082461f81a5047a3314262826909fa29d41d88cfd028e0c6408b85030ca2124c7778ddf1d8e007c1ca847f1d5e25140f281bd02fa389c40482cf0cda026c13f80970c263b9c4ee82fb1c6638f2022c4930416205a020c55b152624b43fb8a9501862a5a01dc9d9052d00ce2798a9510ee243454687670a52290401689bf0066251423e81f70d5e085c3db841080672a545208a1c80630d94036402b87060e7a013c3d7152900860e2893f146229b444b40038006006c54b4005831a1ad2001c08300062a34002849b0416057c40b4003953200840018a9d152e011454940258c3e26fc0c5855d108a182403d40219532387c69e8c2b041230fc42181a5004207ac001827914ea0c641f384031a262a74549828b195e086468d89cb076206d44f5800514d6397c5b58ddf09363b1c00f8eaf004a33f414e856502fa389c1db802b000a2a745358e5f152a34f46158c3f10860694104802104f229d40018e1f0806))) (q (ReplayFast.packedGroup 6 0xc249801b0021003654689bf0019004654c80070022004c54a807f0a3e06c2009ca9b0006003a008c0010806344c6158083108630fc0d28cfd0e0234f44e58209047a21645598de10e66007c549850700160b8408e800302ca2a640038a9b08de3b1c062821f092a0a2c09e8eaf151a32bc719851305620cf452e837900ae004449f8a6b005d004672f8661001e2a5470e85030586288438d86f91c7a2404336886913ba005a007c46f0bba021c47f400795322a5c00d8a9b00020314001846f02f2087c24981cd002a001c007801d00260bd41798018801f001c001800102f22a6c10f80c508de07342498021002a001c54a80030926087c113800f0006000454d81af00220db43b6400f9526003c54680e11215008600982f5130e006200eca95148214a4000800302f22a6c062846f043e07342498a11062a2a34070890a803303e454f885c802f1cac0348ee3004100460438016800f005454a85031c3a00046158083108630fc0d282091a7a07ac11e885914ea0044001849302f22a6c24a821f1cbe0314662846f1a263b1c67e8055080604f422184b9039e04742b282c3011a2a346578eaf00ce1be40698a0f000e0d7c5108661101219b448089dd00d2017413f809700c200747718603138100560018a9b0029005e10f81791536104c0d781a901f200a200ac49308de05e4457836d06d61db2009c17903360e52008c01100062a6c237848280232a5c0088493000500460018a9b0022114417588d706da0dac3b640119536000c000846f02ca087c221849514d6156c00f8a950bf2243422e829f065a0192000c0011536000c249808701120132000ca9900010036546876901720882000ca95002228c400181c5152e007c00a8a9b06ca069c20480e501f62a3449f89bf0c86005c0008a95002a000c54d840906ca007c0728a8d0022009c4df893f08362a5c52580830a7628c40d381c512620e6c02481d507060a840fd85e70056055c4c5898f14ce00640f6821c80032a4c00682250002004a006c55d000605ac54a8a9b10ba003410a876d148e05fc1da8ab88003000c1798a931536102400f829306ca0394000832b0eda08c405a806480272a6c001848f003e0d9420480e5151a2a542ae8013000100560018a9b002a0dac1b6876c80430174030827e802b004454a8021151a009c00a8783152e24fc2ae803e801b05ac11780f50712003442e82a1042e085426980a0804f297c0e34015803e005454a8011152e1574525828d1536104c04181a7038a000439e86c100861e7a000c55d00062a6c54689bf02d62a5451881c5152e251449f8083000208bc1c4800d01620a8410b827102e2064c11040018aba2a545188003038a251449f808315361db4000817f076a138c47986f306c2179c15a401794d6156c00b4021952a004454b80210515005e486869308b900560418a93002e223c54b401180062a6c03984a11532157404180731536009c001801106ca2a5401c801f02962a3454b8033111e1dfc0b581e1137e0a3c03680fb06160054016820707d60f841e6833905aa0cd41e882f305ee00dc097812d0eda1bc442e857d0b82085402d884d11d604d2019c011003e00e414780731536000c1b2830b07d6005454a814b151a05ac0f0806d01f6081c16a83e1154e0d140418a97006624c41e880370aba00ec00f801100e600e454d8027152a000c1b28a9700da0a3c0b581e106160f8400a80fb040e0ce41f58aa7068a0cd404483250d6a0bdc16a853b080e170442688eb0402133c0cf8a2880771bc4112885d042a137c21e40339536000c0088365004e05ac0f0801f00e600e4147830b07c2005403680fb040e0ce41f58aa7068a0cd4044832501821ad417b855d05aa020c54b853b080e00b411288a510ba00dc0cf8705099e17040688200805b000c0138a9b00220d940b581e1003e01cc01c828f06160f8400a806d01f6081c19c83eb154e0d1419a82f70aba0b540418a970a7617142d88ac50b820d6c426883d11d616a2013ca9b0006009c03984a0804f020c54b892b0a76004400f807300722a6c001836504960a3c54a803101f60c2c54c83eb07c201dc00a816b0472081c19882d5154e11cc1a28075008d004654d8003002201cc2504015845211ac1a380ca80232a642ae8015137e2a54016861f01062a5c3bf80031436004417b8027148207e43b381c9128a1da42a484d310c211f43d48032804f00ec69e80271cbe020c54a8a97002238cc016877f143600544478de10a063874039801f0072141c6158209108630fc0d2823d1d8e33f42cf814714ea192c1688041152a000c0b5808305e60bd43bf853b0abe26fc00f8039051a223c54d82310dce25ac1a482c30f3e24cc48e87270e521c7c01b80890eda0e5c554835b0cfe274c16b82d9060608dc05b86cf013a26540f88251084606b2020c80b0082000c00882f305ea2a6c0768a0514f6220a020c31d04ce1c6c48082fd0cda017c13f809700d22774757403b80362a5a019c4e306c1009e1988011810600b43bf8a97143600544df8a950c3e00e40398003153600440098033005a2a5c0398a95002a000c54d816b072a11fc013403382d60e5423f89450ed208842f6827100960a2a013c87d137e0efc3d8878d0611004e00f828d12d60d2402c401181061dfc50d853b0abe) (q (ReplayFast.packedGroup 4 0x11bc2ee4001800600040038491152a007c0048a93000900262ae80070002000c54d8365152e020c248801f0012052c0358a8d15321f9401140099532000c54d800706ca00040bc800909220ca417b8a9708de174c23f894500d6003c003800309222a6c0bc800b001315740018001000e003454d836500d62a5c54a8a99001224fc5468027007d00160b28a9b043e06bc018885f0eda0014413400f95322a340038083152613d44988024801b000c0038a9b003e0e32003ca97000e2a62005c087011219fc3af8062800f001c1218a9b0006124c00740078036000c249828b185608240418843187e069411e800110b2002c6898cfd0e02100c55982e11a7a272c08e800302ca004454d846f048a2a542818e1d002632bc1588007151a144c19e806707260d7c7578a99001a397c330861f1d8e38cc38d890113ba19cc02f827f012e01a476e874f03d224643d8803512a20422006c007151a187c4df8a9501062a6c48688770fee0964028808106de147c0488867060a16ec0064013851630ac1048083108630fc0d2823d000221640058d1319fa1c042018ab305c234f44e5811d000605940088a9b08de091454a85031c3a3784133835f003e2a4c28380071d8e2a34657851305620cf4009800300222a6c23784828027397c719803c8023) (ReplayFast.packedGroup 0 0xf2001c001848f00022a6c001800706ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400000200000000000a0000000000000100840000008a0800008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400000200000000000a0000000000000100840000008a0800008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400000200000000000a0000000000000100840000008a0800008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 47, 53, 55, 59, 86, 91, 100, 157, 159, 205, 230, 235] 0x8400000200000000000a0000000000000100840000008a0800008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x102159) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xda19416825)) (.fork (leaf 0x12223c46889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfa1b43284d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcd593242)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ca1d436865) (leaf 0x13783e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be35c678c7)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021e43a869) (leaf 0x14685c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe75c7250)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe17c2d857) (leaf 0x10de14426))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba16c2a853)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c4778d1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xdc5b1360)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21a433849) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x11d80a)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2102202402803004)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf5de4258)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc21742d81d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2644a893) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd55a3246)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde19c31847) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb5563234)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023f4768dd)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xee5d5254)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c234467851)) (.fork (leaf 0xe61ac32863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be33c4f88f)) (leaf 0x13e2744d893))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12789e)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11f88e)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfcdf23e2)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c631c61883)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x340580a012223846010) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21bc3382f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd159b244)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee3646b897)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e47b8d9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea5cd252)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021842f851) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xde1ac33863)) (leaf 0x1b22644b889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ea1d439865) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdf5b736c)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2023846f8d9)) (.fork (leaf 0x1d21e434865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x11e88c)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x14620c11803)) (.fork (leaf 0x19623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12e8ac)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b234464889)) (.fork (leaf 0x1ba1742d81d) (leaf 0x133836))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd8daa248)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646a899)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x125643274))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb956b236)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x87)) (.fork (leaf 0x1021fc3783f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf1ddc256)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e635469853)) (.fork (leaf 0xe619c31843) (leaf 0x13683c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1622bc568ab)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xee1cc2b837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe45c1380)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da39462865)) (.fork (leaf 0xe21b43584d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x120890)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xea1541a815)) (.fork (leaf 0x15e27c4888f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xffdf83ee)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf61742d84b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xde19c17827)) (.fork (leaf 0x14224446889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63ac658ab)) (.fork (leaf 0xfa1b42682d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcf597242)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac728e3)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x129822)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1b235c2c857)) (.fork (leaf 0x114197) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63dc798e3)) (.fork (leaf 0xf21d439835) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12681c)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d21a433849) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc05792f0)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf7de825a)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a232463889)) (.fork (leaf 0xfa1742d84d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x20230440841)) (.fork (leaf 0x16a2744c895) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1021c43786d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x124818)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11b806)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12b8a6)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619431823) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1be35c4f897)) (leaf 0x1762744d88b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21dc33837) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe35bf24e)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239462865)) (.fork (leaf 0x1d61ac3182b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc758730c)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x420740c815)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfedf63ea)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x720dc1a833)) (.fork (leaf 0x16626c49883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x123816)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde1a433847) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb355f2bc)) (leaf 0x17e27c4d81f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148860))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a8a4)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd619c32863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f44087d)) (leaf 0x1722844c889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d432855) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe05b9370)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61b435863) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc3d802fe)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15222414809)) (.fork (leaf 0x15626c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1742a81d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3ac678af)) (.fork (leaf 0x1e61cc31833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdb5af24a)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646a899)) (.fork (leaf 0xf21a433865) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbc5712e0)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x6604c)) (.fork (leaf 0x14622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf3de0258)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235469895)) (.fork (leaf 0x1ca1d432863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc5a8b3)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe65c5250)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0xda1ac2682d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xcb58f240)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee15c1b817)) (.fork (leaf 0x19e27c4788b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x101dfc260)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 12 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023045f8b1)) (.fork (leaf 0xf617c2e85b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x720d412815) (leaf 0xea1941a825)) (.fork (leaf 0x16224447889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d638c6586b)) (.fork (leaf 0xda1942682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xce595242)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca1d432825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2744681d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e434839) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe7dc8250)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e27c4b817) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023c4768b1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdcdb2362)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21a433849) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbf57723a)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x15224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12d8aa)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1151c7)) (.fork (leaf 0xfa1742d855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2744a893) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10a16f) (leaf 0x141852))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd5da4346)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xce18c23827) (leaf 0x12263d272))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb6565234)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x102a03) (leaf 0x149862))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xeedd63aa)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c48851)) (.fork (leaf 0xd619431823) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba3544e895)) (leaf 0x17627c4e89b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39837) (leaf 0x148689510))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe2dbe24e)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc6d8623e)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15a2744888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfe5f525e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x106605262))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1622b41882d)) (.fork (leaf 0x16625c49883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd259d338)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be35c69857)) (.fork (leaf 0xde1a433863) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb255d2b8)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xf61cc3585b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xeb5cf252)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021842c821) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c440871)) (leaf 0x1722644a889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e638c698b3)) (.fork (leaf 0xf21d432855) (leaf 0x145683504))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdfdb836e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d21a432829) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc357f23c)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x12222408809)) (.fork (leaf 0x15623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfb5ef25c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d633c658c3)) (.fork (leaf 0xba1542681d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2644b893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1e61dc39853) (leaf 0x142854))) (.fork (.fork (leaf 0x10914b) (leaf 0xd9dac248)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xba56d236)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x4f01e)) (.fork (leaf 0x2022043f871) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c828)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e635c69893)) (.fork (leaf 0x1c61cc33863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de3ac578ab)) (leaf 0x17a2844e88d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1288a0)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xda1ac3282d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xca58d240)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe15c0f817)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x130830)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19631461883)) (.fork (leaf 0xf617c2d84b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x620bc1682b)) (.fork (leaf 0x16228448889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63ac5586b)) (.fork (leaf 0xe21bc35867) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x122894)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c63897)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63cc758e3)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe95cb252)) (leaf 0x1722dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1be17c2b81f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd219c32863)) (.fork (leaf 0x1422644b889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xea1cc32855) (leaf 0x144681286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdedb624c)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d21c434865) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc157b2f4)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x11620c05803)) (.fork (leaf 0x1922a444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xf8dea25a)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 20 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a232462889)) (.fork (leaf 0x1ba1742d84d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xda19426845)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1161ed)) (.fork (leaf 0x1021c437851) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd7da8248)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb8569236)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x85)) (.fork (leaf 0x1021fc3b86f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf0dda256)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e6354698c3)) (.fork (leaf 0xd619c31843) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x17e2ec4f89b)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23d4798d5)) (.fork (leaf 0xee1cc33857) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe3dc037e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc8589310)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x11718d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xff5f73ec)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e324638c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x1a62cc49883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd45a1246)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee35c63897)) (.fork (leaf 0xd219c23827) (leaf 0x139842))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb4561234)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63cc7587b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xed5d3254)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c64851)) (.fork (leaf 0xce19431843) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x17a2b44e88d)) (leaf 0x1b22e44c889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xea1942a835) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe0dba372)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc4d82302)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c6588f)) (.fork (leaf 0xc217c2d81f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e27c4b893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de33c5786f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xdbdb035e)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b23544c859)) (.fork (leaf 0xd219c32829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbd5732e4)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x6d05a)) (.fork (leaf 0x14624c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf4de2258)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1a432825) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63cc5d8b3)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe6dc6250)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23a4728a9)) (.fork (leaf 0xe21b43282d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x121812)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x14227c1081f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1025fd3f8)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(prev h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x118a2f)) (.fork (leaf 0x105159) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x15a29416825)) (.fork (leaf 0x14224447889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfa1b43282d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcdd94242)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1b432845) (leaf 0x1378be))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de3ac678cb)) (leaf 0x1ba2f44e88d))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e43a839) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe75c738c)) (leaf 0x1722dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be33c6588f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c4768d1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xdcdb224a)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1d21c434867) (leaf 0x12964b276))) (.fork (.fork (leaf 0x10b13f) (leaf 0x11d88a)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x13224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12d82a)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(conC h 11 (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xba16c2a84d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2744a893) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd5da4246)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde19c31827) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb5d64234)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023f4768bd)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee5d53a8)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e234467851)) (.fork (leaf 0xd619431843) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1de33c5788f)) (leaf 0x13e2744d88b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39857) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe25bd24e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc658523e)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xda1341680d)) (.fork (leaf 0x13a2344580d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12f82e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 6 3 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a632c61883)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16625449883) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1bc35867) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd1d9c244)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb1d5c2b6)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023e47b8b9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xeadce252)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021842e851) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee1cc33863)) (leaf 0x1422644a889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63cc59873)) (.fork (leaf 0xea1cc2a835) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdfdb824c)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d21a432849) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc2d7e23c)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x18620c21803)) (.fork (leaf 0x13623c45883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfadee25c)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d236464889)) (.fork (leaf 0xfa1742a84d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee19c2b847)) (.fork (leaf 0x13e2644b893) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e23bc678af)) (.fork (leaf 0x1e61dc39863) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xd95ab248)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646a859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x125643484))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb9d6c236)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x4e01c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf25dd256)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c698c3)) (.fork (leaf 0xe619c31823) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da3ac568ab)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x128820)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da39452865)) (.fork (leaf 0xda1ac3284d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc9d8c240)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19e27c4888f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1005f93f0)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 11 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18e31461883)) (.fork (leaf 0xbe16c2984b) (leaf 0x131832))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xee19c1b827)) (.fork (leaf 0x16224446889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1da1b42682d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122814)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc728e3)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1298a2)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c4784f)) (.fork (leaf 0xbe15c2781f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x20238440861)) (.fork (leaf 0x13225c4a889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63dc798d3)) (.fork (leaf 0xfa1d439835) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12689c)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d21a433829) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc0d7a2f2)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xf85e925a)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 4 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 20 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b232463889)) (.fork (leaf 0xba16c2681d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xba15426845)) (.fork (leaf 0x1aa2744c895) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x10f1ed)) (.fork (leaf 0x1021c437869) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x124898)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13a844))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb7d68236)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf05d9256)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae35469893)) (.fork (leaf 0xe61ac33863) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x14227c4e89b)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe35bf37c)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc7d8830e)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7a0d40e815)) (.fork (leaf 0x11518d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xff5f725e)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1a626c49883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x123896)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1a433827) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11a804)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xecdd2254)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c2344678c9)) (.fork (leaf 0xe619c32863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc4087f)) (leaf 0x1b22844c889))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e634c59873)) (.fork (leaf 0xfa1d432835) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe0dba24c)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61b43584b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc4581300)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x19222424809)) (.fork (leaf 0x19626c45883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfbdf03de)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be344678cb)) (.fork (leaf 0xc217c2d857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xdbdb024a)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646a859)) (.fork (leaf 0xd219c32849) (leaf 0x13b846))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbcd722e2)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x6a054)) (.fork (leaf 0x18622c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf45e1258)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xca18c22825) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe65c5388)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4728c9)) (.fork (leaf 0xe21b43284d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcbd9031e)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1422741081d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1025fd260)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023045e8b1)) (.fork (leaf 0xf61742d853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x7e0dc17827)) (.fork (leaf 0x1a224447889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d638c5586b)) (.fork (leaf 0x1da1b43284d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xced96242)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e42c839) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe7dc838e)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de33c6584f)) (.fork (leaf 0xbe16c2781f) (leaf 0x134838))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xf61cc2d853)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdd5b324a)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d21e434867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbfd782ee)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x640a813024043084)) (.fork (leaf 0x19224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf75e725a)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19231c62889)) (.fork (leaf 0xba16c2a81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x10c16f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd65a5348)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde19c23827) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb6d66234)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1021f43d875) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12b826)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe619431843) (leaf 0x114621440))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x17e2dc4f897)) (leaf 0x1762744d893))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc33857) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe2dbe37a)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc758723e)) (leaf 0x1161a7))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2744680d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfedf625e)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca324628c3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a625c49883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd2d9e33a)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae34c63857)) (.fork (leaf 0xee1bc34867) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb2d5e2ba)) (leaf 0x17e2844f81f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0xf61cc3583b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12a824)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023e440879)) (leaf 0x1b22644a889))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e638c69873)) (.fork (leaf 0xf21d432835) (leaf 0x145e84286))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe05b924c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc357f2fc)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1322240c809)) (.fork (leaf 0x19623c45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfb5ef3dc)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba16c2684b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1e61cc31853) (leaf 0x1428d4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12581a)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235464859)) (.fork (leaf 0xe21a433865) (leaf 0x126645274))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbbd702de)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5b036)) (.fork (leaf 0x12622c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12c8a8)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xea19431845) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63ac5d8ab)) (leaf 0x1ba2844e88d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xee19c2b837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe5dc4250)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcad8e240)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e27c4788b) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1308b0)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a631c61883)) (.fork (leaf 0xf616c2984b) (leaf 0x105603262))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1a22c448889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc3384f) (leaf 0x140850))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd0d9a244)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c63857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x138840))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1478de))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe9dcc252)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10aa13) (leaf 0x110619430))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xea1cc32863)) (leaf 0x1722644b889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63cc698b3)) (.fork (leaf 0xea1cc32835) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdf5b724c)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x116a2b)) (.fork (leaf 0xf21a432829) (leaf 0x12c651278))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11e80c)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12620c09803)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xf95eb25a)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b232462889)) (.fork (leaf 0xfa1742d81d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2744a815) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1181ed)) (.fork (leaf 0x1021c437831) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd85a9248)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb8d6a236)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x7)) (.fork (leaf 0x1021fc3785f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf15db256)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e635469893)) (.fork (leaf 0xd619c31823) (leaf 0x115623444))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x17e2dc578a7)) (leaf 0x1ba2844e89b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0xee1cc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe45c124e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x120810)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13a2540e815)) (.fork (leaf 0x19e2444788b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xffdf825e)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xc21742d84d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23b4758ad)) (.fork (leaf 0xde19c2782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd4da2246)) (leaf 0x1622b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1bc33863) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb4d62234)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x110a1f)) (.fork (leaf 0x1f61ec3585b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xeddd4254)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c234467891)) (.fork (leaf 0xce19431823) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17e2bc4f88f)) (leaf 0x3605c0a01322584a018))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12781e)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61bc35863) (leaf 0x13065927a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11f80e)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xba1340e80d)) (.fork (leaf 0x13a2444688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfcdf225c)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de3446788f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb215c2a853)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x114a27)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xdc5b124a)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1d21a433865) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbdd742e6)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x79072)) (.fork (leaf 0x18624c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf55e3258)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219422825) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3946a8c5)) (leaf 0x17a2744a88d))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x106a0b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe6dc638a)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3ac718cb)) (.fork (leaf 0xe21b42682d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x121892)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7a0d416825)) (.fork (leaf 0x19e2bc4780f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x102dfe260)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x244a2ecc7430e8e272a25fcdcb097e37322ebce0b0abe38322eac85714c62152189ce1b062638722e9c77f0efa0bfa2e4c8750b9117464cc89a88b9f262c4e545cd8ef61de417f45cb9486104a162c2c505fd172643982fe8b8f1ccc53887348b8b10444de45c3882a26f22e0c719086516fe4c28989139516f62468a2f091d06ce0a18517036516ee1bf84188b7312bc51984b08b6f1ddc4df45898626162218dc2b305050c5618d831505e902260448631137516d6244849101a212ec180431f864e0c7a2d8c9b7131a1e922d7c3090ede1b4436545ad937e1dbc4bd895e8b570c2436886fd0d95169e0eb82828b3f0f9c1f183008b171a444d94585914e16122c3c9bd0856104c1cec39b073a0bd22c2c8ab0605160e34a89b2863f0c7c17a458181e203cc1804573813a08ba2b5ca230f0115964db8239141608d22b1c1450f4202642bd822e8a9726ec43f82d1110515261c5838705e914fe4d984350a6f01ec0604533937a0c84220453186ca0dac180452f9c7a39321e7c3cf195114b61e78ca68a570f3c6524529879e328a19ec33d1781149e19e8bbe8a330cf45de450f867a2eea284c33d17710e061c08bb289ff0e045d844fb87022eba27bc381175913a61c08baa87330e645ca44cf87322e4a265c399172113261cc8b8e898f0e645c644c380162e121e1c3c3166512161e18b3089070f0c597448187862cb2140c28116250e961d28b0288cb0e9458043a7874e2bd21aac3a715e50cfe572833f06aa2b5a230c33f15a501564d78054885b10b44de445592f618b43c04453813e112c072445190e226f422184108883108c20944338e7a298c39d440d87260bd2056c0ad05e90f3e64e8001193d00f6072803d01d50f1647088e305fd0f064dc834700b60d3a1d1cb0b161a022e317808b13750e665c4830917150e065d38ba9028b1b840a289b686a72e5c5018b9882d32f0c0b48bc4867b2ed41868bb686772dd45b98b4913f62d2a005cb3700160e5c1e18b6f06762c8c5998b4300160f0c1408b6f06762dc45ab8b5916922d2c59f8b31078a2c8219dcb61163227dc58d400b879e10341e18b35072e2c9c1e08b17074a2c241d1833d06a60e041cc833b0016392c7248a988017002c553433b86762ad21ccc399157d0e061c08acc86a70d4c56e433d867a2bb21d1c3a315f5103659b8b46879f0f0c1cb828116b62d745a48b4b166e2d0c5998b25078b2c4c58589ef16190cfe19f8ac1060a2b0a19fc33f15890f0e594830b16550e5e14083c116290a061e183c5072e0d5419f8ae715d22b8456a8ad715a22b141408ac2878b0e9c57b43c3874a2c121e0c3c1074e0e8c57c43c1874a2c1a1d3caef00062bc21d2cafd060e2bfa1d1c33d072e2baa19ec353067a2b6a1a9c38106a62b2a1c0c39907022af21ccc399074639247238a968747002c552439986762aca1cbc33d06aa2b6219ec353067a2b221a9c38106a62aea1c0c381072e391c7228a94872f002c551438186762ac21aac33d067e2b1a19ec353067a2ae21a9c35306aa39147218a9286ab002c550435386762aba19fc33d156e0cfc1a98e411c7e2a3a1a9c00b15390cfe19d8aaa867b0cf419f8e431c822a4219fc00b153d0cf6556833b935e2aa2005c9ab153500260048a5b00150c660048a5900150c4e0048a5700150c460048a5500150c3e0048a4b0015001e0048a290015001600289db000d0c3600289d9000d0c2e00289d7000d000e00289d5000d000600089d300050c2600089d100050c1e00089cf00050c1600089cd00050c0e4d889ad138d0c064d789ab13890bfe4d689b113850bd64d589af13810bbe4d1800a85db251400542db9286002a16bc94100150b56469800a85a7234400542d1905e001a167c81300050b36402800a85971bac00342c98dd2001a163c61d00050b1630d80028587183c00342c18c1a001a15ac60b000d0ac630380068537176c001428f8baa000a144c5d300050a062e7800284a3001c2e68004849b001c2e58004844f001c2e48004840f001c2e380048407001c2e280048403001c2e1800483ff000c2e0800083e3000c2df800083d3000c2de8000838b000c2dd80008387000c2dc80008383000c2db8000837f16c400441af8b5e00220d6c5ab001106ae2d380088307161c004417f8b0600220bdc581001105e6297800882ef14ac00441558a5200220a9c455001105462288008829f0c44002414d861e00120a5c30d000905261858004828f0c24002411d860e001208dc303000904661808004822f0bfc002411185ae0002085c2d50001037e163800881b7055400240d582a60012068c151000902de0a78004816b053400240b382960012058c149000902be0a38004815b047400040ab816e0012054c0b50009029e0598004814b02c400240a3815e0012037c0ad000901b6055800480d702a40024069814e0012033c0a500090196037800080c701b4000406180d6001202fc06900090176033800480b70194002405980c60012029c0610009013e02f8004807b01740024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x26fa29dc53b137d15162a289be8f4f1e9c4db4809800e20221dac3b5137516a6000881486330c642d4441b883626f220cc4191379105e20b89bc8d1b1a344d9465f8616197a438c8851375218644089ba85b3000416c485f910626ea308c0030c21216e184811e87670ecc4dd43b7876e26ea1dec3bd1375115e187845687770eec4dd4859860e01c242bc0c11365215606189b2818f031c4d94347868e26e2425c305005120ee1a289b890730c340ab46cb86121b2a119c233136d08d611a89b6846308c44db4237846e26da1a7c34f13710d361a689b886930d244dc483392c226fa418c965137d20be4ae89be905b259c4df482b92c626fa2d9c95f137d14f629e89be89970c1c30f44c5801216ca260c4c1098a2722241c6df136d0e9e265848316fa2dd45b9882b09062df419d8b7316ea2dfc35a8b6116ca2d3c59b83a6905726cc07c4483890620ac4168483166e0e9c5a88b39090205ac1d1846506aa1d542308acf13c22b42416c48316962d3c59b83a690572d245a78b37074d20a60eb8827855a0a12412c2bb009603921dfcbf50e922fda0d9c37f0b3e0efa027c061009e06ca411c8b11172272a40bc05f06011d563aa8ae28aa3154470847198aa2383a241c48316d50e8e1d18b0e82d71c6458e416382c605ac2064813937200dc030834889e3090411f89b906020b94278834e90230c841928939121d203e4db809f057608ba403c1e1100d203610f8a050445202e687836d1a21201e183838b0de11ece62387b3189120166af88ad1ac1200e01e8300823b26e41a3811d069120063ab81d306061ffe00283008ffb320c15c8c808feb315462b8c47189230ec5128c328f4b1e944db4411882226f21a5c34b13711fbe4dc834f13be0d2a3f3c2e907691f7e17489ba8f83248c37347a99376167c4dd837f08460ef23d1c59905091e7e0a087f1136d1e261bf84168f0b25ec4bf89bb05d212223b9c417146e10423b0c9390cee243a3afc2e90aba1222064c2e509761232062c9b30192277c0624759936e027c389c577045d1a9e4b188691375180e4db823d046d16c64db86430b61177637e870305fd130e148827a83f307e40fb82f487cb180c4df43e182ce09ea1ccc7130e2a0bfa1cbc51f0d4d0e0618285dc86a71c3c38382fe867b03a44fa80ee85030f941f089c880170d4c3ac833d07020e945d2839900162cdc1408b3f09860cec5a9400b89860cec1cb8b5716da002c5c3475982d22f3a1a9cbe117be1d641a98bd08eb30e945d084ff0a4e133e0b48bcc874b133c3ac848316da0e941cb8b588eb32e0c2418b6916c22e045ba89fd16e5120e1d28b55166e0e9e19f8b3a874b0cfc1408b40867f120c3ac875f074a0e9c3aa833e8ebf0e8c58847598e322c7a3aacadf0bfe2b823a8cc8f000e32423a6ccc9000a332a3a5c9b919ae336419289bc8e7b363c2268d8c8baf37942838de68aa3175c70685511c15175e2eb89be890b38b418c8e2e878738d40048e36872f0a045a283c30e320e5c5914281890a1cf41d182808e7b1c6459043a396160e8c4d9808716191cd665e82fd197508be11789b684c3311c1308c488e332c640508b1a8e2f2dcc5ba86c10d7e0c0a37dcd091a3a347c6878d111a0628f467d46f180fa01c2377c3030ddb0c2c18046eb937e25e43b489648dd3000418e86e88dcb216c37246e985be0b62373c91715062442314c6290f0113366e584cd1b991b9642f83028dc7235c370c92312291b2635086c88db7198c2f085dc8d9f21bc312861e8d9b198433182fe86f70dec4dc46c99072104a161c73705920b0c18146c793761b1c54288848d8f21f44dd42c98e660b2439b46c586fa0dcc18046c38ff61b7c39946b9936e15dc35c86bb936e196404b83008d7326dc09d865a8d6f074c0c246ad937e25745428964881b0e3c2064239847226da354c91114ea24622a0c541137d046e1e9811b07b11a9e17d84a88d4b059c27c81888d47236446d82fe8d4326f421589b8873f0e7c4de4415937a111c20a44f1937208f411f824306020dbc27889c88d3f07640ed82f481a326e41a783c1092212240a680d106011a564de859d08291a4e215842d0d2626ca348c9f104411a2e11f812b04451a262c08301006a032a33ec1eb02e6167415682788cf7050411744f1937213c41b8834e8cf3076c0384677906a20dc17f4673897612f418046719376220c53f88848cbb21fc4dd465b847e08da32cc22f046a02c432bc2410601195649382e9068d194e04280c08ca316141ea864f916e22f4181421d843a27ac11045078a0e26e2326c12d0b79192e25e812d0919192625e812d091d191e390818b141e0612322c2f3097618e62598a09095918ce17983f307a918c636186c5139502be05783008baf382c70685d712fa26ea317cbfb1821187662382451891186e44389ba8b9f261c2e746198aae0882268c4d113910c466fb83111bf1185e50f827a87d3357c1f48d608c2b1fec3fe80e88c27258453e89668c1f26f420a8a41082118366998d468c1736641878d9a8c0b385c3024609937a0e4420846078f5226da189c3131c4118161898e1e87730ee44dd46038a8a287429d460184fa286c13c45ed8e02266c48b45eb8cc2187a209c413137917a62a9854087730ee451783ba8bcf24e448945e38df224e42edc915151a) (ReplayFast.packedGroup 6 0xb2e4c686430b620b2c3d347b190562a3441947ab8f561ec2044c0890c5a215a4ebc6cb05fd275617c8638903f0c0c2c2881f1145274e15980e48f631ec44e549d19aae35aa158c07310b1081e103820105620b0a4e7c9bd0856104c191831d03f127360bb89c8938f247c49289ca938b36dc6e18dd093870c4429583130e32133c3028526938312dc4e447af8f5e0c0a4dac6f30dee0bfa4d8cc25187526b64d68a81135f17d449c8852935b17d449c885093571ebc3d349a9896e144425849a78f5e18ec3d346238c46132a13cc279141e09fa2a9c5530a7926964d9862d0fca1a324d1c711098526863ee8980933f26dc2bb8143101d265615680e4932724c448e8918932326e427c8039068d1c1617f87050701263e47083c507320e0216ac2d505ae272a16dc2fd113e0f4a16bc2d705b6244a4c1c7d913031bd43ea497f831228040c7497d93760b9c1f183bc8e1305cc0ba840c8e0b1c2438282fe926724cc3a3873692eb0aac14248e588be117417a447591ca11d44df497391ae15b41f24881872622024b8c70b1272243a4b7c349145a0d324b5c9b70482025c11949678fb2259638087d48117022c4d94963837200dc40a4653936e08dc4fc8238857b26cc14c8652854f0a9c15e89c892c304c428282e90ebe293424342dd85ba0b624afc2f905b12576096818c92b326cc14c807910ad255e4dc80310fcd11ce0da81b90b3d04f609e885a88e311cc23882f492a714140988951830a28340c3494b836a06e41804947810a0ed24a2c44308391f9e4dc82e90a0a0d1a2afc9bb0abe26ec2a484230fcd250e155829102b60a12440c09d00f222024a0c0370372062a3e0c7010f8124fe14c893b824a061a49bc9bf12ee235c2d9492f8cd6132a46fc32f06620bd246ec8dd11be0bfa496c8dd125720842d441e783ce049410d42eb85d626e2494cd6b1ada0fa46a988019a6a34fa1b6c36d13711d566758cfe899333ac682446188c213223a8cc4d18c11d366268c668e97142461b4735984230da377cc21187913a62748c1082d305a45f6463f97aa2fb22f5c16917cd175e5ea8be68b4b15fc3a88c628aff15443a68c4e8aa314243a58c388a13142439a8c228a1313a42eb8c1289d30c542848bfc862b05a42748be882d3131c0b48bd68053003c0068305009a0c540144071860e01ec0f680708a5f0df442e886506e61bba296c74f03962002227c8750c460c1c3b8863f0bd50cd62278334880715fc20144018b4a100219fc33f0ea90d5619f8b6506aa14bc5bd44c7867e131c2968b6686230c442a849279b8e375a48acdc91ba924266e38dd491fb36bc6de48fb9b5e36ea47ccd7d0a5123de6ad8d7091eb35746b748e99ab635ba46acd331a91234e6858d2091a3343469048cf9a16348a466cd0d1a45232e2878cf6879f31b41e748b998de0f3a45acc4518b122c66218c58915f311462d48a9983230b2005c00b18111ff60058c068eab2d94263433f8eaa0cfc59e475596722d421e1ce250785149e71183c289ff389471444cf9c4638a21d2c3a517e10e9e1d28bee80170e940058bf287470e8c5ec43a58eaa133c29384ff074e0e945d1475587462f7239ec3a317b50f0e71383c28627386418945519c0e154238cce030e310c466f083108a57377429545299b1614a228ccd890a31182e6c3860b0e7a364a305c60b1b3d143e65c850e89f732dc27d44f7996a13da264ccb109910f3e63f83ce890331f4240446598f61192230cc7708c11d46625874d986a1d2e60f8735981e175e5fc850997ca13a60b48bd2898f2de41aa41698a5e05a428484e917362ddc263416982d22f1a297cb630a5b2ce45a6416b95a205aa242cacf02d50f0e29683c3090a38ca1e1c3c31c7514b6297852d090a38c2296c3c31c710c461888df50bae37b2188c3111bfd14ae2958df30bae37aa295c3111bf914a6294873d1b2d14a63058da28a33146439e8d948a33182c6d0450f8a1e146439a8cc68a331d3466a450f8e96338a27dc4fb0a1e1cd4662450f8e9a334a27dc74b19c113de27b84fb0e6a330a27dc74d19a113de3a58cde8993132427b8735198113de3a68cce89931d2c66e43cf879e13243fe8c8c89931d4464d44818a5a12043fe8c8a89031d4464c44658a5611943fe8c8888cb1d4464b44618a5211843fe8c8688c31d4464a43a3874614641d38b9f09f50e8e0b48bca86ab0d5428784f709922e721aac169179105ae240816b074611941aa84610ea90d1646f86d50ede1b2a061cd83085a3602060c9b9136600e406180c1068a27a436246db8bba19dc17f85f90db51a9e2a785610aba1a9a32cc659136d19e618380990cf1188614581310441187e18386210c3d22964de839508861dca450c30700f201c244dc9bd08461e22446c97912fe25ec3ef8490823f0c2422f8127023d221e183809900e11e164bc87848d9f0c1c3674661860e19843674691847e04ac348868a910b0c1436d46b7806e1ada441c307013a01c2440c3070cf1193625e864c8cb726dc09b865a90ff0c3c45888d48ba30c240b6813f023d002600485d090fb0c1c2f5487b851a169a1edc3d914660f6a378c30701360e140f086f090f30f744fa83d68d1f26cc3478a650b0521de13d8a1104fd055e18684bd027206d40968156902b06244ff818a81730c2c05c45438a86))) (q (ReplayFast.packedGroup 6 0x28be3a28a2e96231fcc3ea4b0f96ea2dcc07f437b9a1e0dec6884a458d4620642d443779a22343c1bb89b8947b343c51e8d108a8726fc29e8a450a85166e2cd89bc961b063c4f1818c9617108c4dd4b0981f21afc4d94b07897a04ec50347678ece19043114b05855a03aa581c16102ca0bd2580c353121d0c9619289b8821f16c4084810f0ce52bfe0a583008147086c051822095fb26dc61887b3187631424e0c9b3169627024e2c59113892bee05483da95f300cc57bc1b90321276e2c089da8caf08fc32b4af58e821b7439d44c1805e0d1a07ac0f501ee13042c047f598ae1fd46188c3a95e7212c17a46f78bf61bdc578c5e1070128ae2ac87b7060519ee37b888489a326dc2bb867a899b372c6e684cd09a11ee662387b918910626148818883a326e41a58a2b069107360e681d113912bbe04d885890270474409830095db16446db4aeb85fa21e24f6c62510320bfa057c18d156202ba1dbc9bb077a27b41db408b813e0f62043c08701152ba600183f306012b9e094821a95cb04a442d849b091d27ce4db823713e608ca571c29904352b7e15c87f115be26da570c03506012b7e04f822e95bb0174029818a95b704b425e849295b303a403480e4858b2b5401e811b06010a6e14d82cf05892b5e67d8d1b19ce1d5256ac0f1012a03aa569c85700de2152568cbf517ee072c0e98300959f112c566c09f07a52b2e4dc82e909e60d1a564c187016a0622563c9b905c60d3a532c0f501ee27224cec13510b5053e0a7830093071fdc4c144859b7e24241888313090a370c6e8852b0e3218144ce8a64958b12ec561c2e5090d0866053806f043129a60988a558062292e0b28186840b082c10284889383131c52c48f98a9e28ca1d9c9bb010a0ecc2ae8a3f07691cf618683028bd726ec4bd8a5489d326ec5258860807729a45f189b300762d2c2f5862f14c613a2242c4851381030e06188f88c17030c305457f94d21cf2230c7a708c113de3d384f682d729a40b5857f18cd13ee3d384fa91971e9c46543a794d20e9a1d1ca69074505a60b58a6902d10e9653483a48e9729a40b5874a8aa329a40b58550958305ac53485ea8b4b29a40b585a4957f05ac534857f18c129ae534816b09d10c56534816b0629131e534816b098d0cee534816b06751426534816b0a1230f2454c00b11510c4624283108a57121429548fd94d623f247dca6b11f5146606185188a53030c6bf8528957b29ac6d5459194d636b2224c6670cd20bfa15fc5750a26112415f859109892aee333866907892ae60a0885a956f0ab443d44dd89ba141c2ed4ab585ea103417c83d295671f6c5534ab1830e01640c64aaf82da05bc17a46638cc61c3c1c04aad82e605d417a4aab8e221d8248ec61d18a91eee48e892113951ee63dd87b906052aa61488167030d2a9e3fb870b0fa92a96436886f05fd051e1f6814706012a8e01c829912a514be687852f1a212a864d9842b005e215a54fc9b9005e25ba54ec2b90ff608d21facc4704be31221f6c3ed07ea272254dc31d06460bd21d9c9bb010a15741d94a99937e1ddc4c6882e952f1ddc4db49af9272081c4d74789937a109c3c44877851a21da54ac16109852a4e4cd89708ee71dcc4de46b596ea1ad45b9433f937634dc1f4833e952326dc2bb814304612a3e4de859d0a652a0e156827e93d70d9c1b489c8818f26cc42a89eb018d2a0603f8241044529fe0988a7e857b26cc01c8435057927ee2ae89fa94ff00e428281908b7726f421385ba94ef168c2cc86ac94eb0a342cc887694e326f41908a6d8856172e2e585c28ffb0494111400b94d21ff40058a1b17c5002e1d3800a94d7369423a8da694d32e5c0998b98890b24e46f7416b9372121401f816a8187030c4dc4a67886e26ca532ce2b0785276615989d894af059452b451582ce14542774a63877e2f42530c131030d297e36e874f0e7529760b289aa8a43148428b891292bb06d44ae497d810225f41804a5b85e60f8c43c4a5996ea03e45b949a7934e26da52bc04d135700b442546b3937e26343d84637936e18dc4d546b18d621acc4e54a5593760bac316865c9497299430d4a498056010c425463d8c7a21f2523c17111870acc30042e193661ac43f0858285b30b8416c42f7927217f442642d985ee0b6221bc8c3086e26e2461c8c313752906018884a856302441584a398e821b742194a37828a10ca519c56f0a8d28c604c8070801326240044a2f8e820c0a514c323063a27a2513c3cb0c710df61be883a93f702144fd4a23827212f42dc4559988e1ed462443558ab20c6219fcd3f1aa6359a19dc33f06760d5250fc323063a277a01dc485007605aa50eccef1a051d6e5fa875b17ed241e0ad8a0e88ab1f9422a43b9921a241c2d94081937602041f383b894372fd40de8bf69423357c1fc8d60941f0c044a5803312fd28262bb82fb07a629241ef457b8af615bc3d84a07895a28c42584a0397ea1d5c5fb49ff8af215b43d849fd983a30924fdc131043527e62fd83c48f6f311c3db8c488c9f357c3278d6093ef04c42474009926a00224fac2f9095127be15282b70b6127a60f581ed05e92786152827c93bf077c0f082f493b7024c05c485190a22a0442949d98522056c13e49c397ea1d3c5fb49c19b7e12fc4848dc31ba2270a3d3ccab05d632b22d8c4b91381) (q (ReplayFast.packedGroup 6 0xc025f8c9bd064a1714221454383c6150a5f7c12702792fb660581e5181924764db8c33187e24725f4c9bd0856104a5f3c9bf03c6150a5f2c1c30bf62f2a35ac9bf0d6a14ea502c491140a12325f0c05d06012f7e35b865683a300dc1b581d097bb168c2cc882c97b72bb46e144c1886a13025ecc75108c101c604e838500e11a3601f868c97af0ba42434bd5966e2b445878b1a97a70ab413c4a8182622a025e7c59d16f12a0614c8a80947726f420c8a3b082d0ece21a83b2979b26f422385c2979719dc428480f8ae2203a585cb5d10d22c2c20c49c18cae08e2263cb37098e27025d0cc2718762e4a46ec09f11b9293e5998d0693ef13d44fb49ed85ea02741e946b5949e150212ac53104aa27aa263c4c706761ad45b04671887e2e822e8c9bb09d227b4338447188e217425e4c28b03c60f82029c05300be0d2a5e3c13b04750ece4dd82e907652d6617280c9140a1242525c41f16b122de0168a4a8e7b0fcc45b873c97670ab45d94bc586020b9c2da4acd8aee2b32567c2fb0aee2b3a1f3c3e7012a0f6a5e1cd0f0d8a34425a3c46518a2319253ccd0f168e344251fc3d3147e0f522d3c28b0b4d182e53c882e867f0cfc3054bc18b3e296c1ec809506010d661ae835906952efe1568bbd83ae0a0a1adc5ff06b621325ddc12d097a121a5dcc28b02621884558818d014603543398ac306012ede0938488976b0ed405283bc8f4f050408f44658f4e1192230c7a708c112063d3848091731e9c45c43cf8f4e0f3a5d9c44306fe027c1ed803d0b3d2ec62ae8131090e29342444baf937625ec32e4a7994f220b25d6c4d103d626da39ec73d06012eae38587f70e6d2ea6025884a974f027c58243458dbe0d12580c939160101b61ee806d07a52e962b6857910612e8e20682f511be257a5d0c42306fe10724bac28b12e920ce4df897b10d220ca5cfc1310516277c03e821a973b19943ed87d491b707fc0f485fd16c91b5646d86d4973704bc25e848e973320146a549fd98aa1fd43d989fc8a8f153c2b6839103c6151a5cbc55d04352c862fa8b208ebb2fd43ae8bf6972b17f43fb82c890cb343c4328d1097271874628448385720ab42418432972317d43a28736971f00141814b8d8eda260a5c5c07f019502c64db82ad046a02c41174b89816612ca453c23f0441206e4dd88a710352376156822e8da7070c0f486f30da61b7c46e40a7814e08d2589c09316252e1e121823d13912e1604989e697071c44145827a970326dc11f813b13e52dfe3b7877105fd26b610389ac96fb26cc0788b1896f72d74417487f813e110c1e946bd8d7a21fa3d3cc73053a31c21d2c7a7074a285c5f543a5874a300a50bcbf517ee285c5f149d79a4e2d7469248dd91ba275a5bcc28b02ce20a2237c1d908de2ae25bbc9b3051a2b4a29bc9b30a6e0bd258bc66b0cda0bfa58ac1bb036e2722265c6250995087e0a084ac81730c0432b8083162a2c5c10f80b894e72464539890e96e316740b8828496df110c01e4b6d9372108c17483c0883726f41bf843f0835286e5e8863f17fe300450d8be30bad185e30b827c96d7217c216c42d1371106e4de831708352da614589df04f52d9e09581cb03192d961a9873292eb075c4ba496593361fcc332896496c7266c1cc87f316bf19943ea4a25944a0e025aec3951379206e40d84e8910b07144424b5b8cee1bda5acc42913912d5e146827a8837108c20d4a45954a29124f8c22113e2088a442c5dd11092d56623825b18910eee4dd83bb13e20ef2512c03f137122d64bb88fc8a8726fc2a78542915f22d44578c47189230fc6198a2518612d4e14681e3050923f64df85b314f620b247dc66b0cda0f12401c1290ba1164620684430236200a02cc48d031a061c02c86728a5314a42c844f78a5223ea232c46509ed0e9e1d38c028f4f0e9460245918b2223f2287c5911b7113ee27d87a70a1e33e25a8c4fb19e92cce27d8cf28d471a8c5994a4583e229125a7c1ff11c219dc17585a893b700844ed4ab38cca2aca5a6c59d051a05c44ba497388ea25ca2afc97b0abd29fe21f89bc85b30ca41c382d894430e444de4947937615744a349cf853229fa4d1c9bd087e0c5c20c42cb859626da497ca21139d24b638589a285b715e416d476b90e624b2313c76b0c4e24ba1bdc04b06f519ee2fb867a968f217436288650e79231e0f683931105002646380088dd311741c782f90dd1046608c814d095525be4b789b88c7f15fc31f47b18f6226fa5a2c09301d528ce51989b6968725ec4154b41931a20aa236c46d08de0bd259fc76d0b652cf64c68564967725dc4df4b398fe21ddc4d045199af214622d6c9bf11c616b259ac5fd0e652cce17f83530dbe1d9436a4b31878a20ba597c4fd096e1242595cb2b137d2cb646b897710592cae434897b0ed21aca594c869137d1b5636a86ca964f0da41a746638bee198a592c9eb069d21f6312887c96471ec44df4b218e8a1ce2519c2ad0ac911a60f78a3288cf119c23482f48bbf177c1c04b1f855a111c07549e581d627940764b1d8d461aa2061c0c311f526ae6738cee86f705744d5437786ee0dec4e44b1b862a29ac3178a1b17c5279e07589e701dd087e033806b043d2c664d9807f01892af66b3860b957a35dc3054b17814a02ac10f4b1580de029c10f4b13804200644db82ad0cb1) (ReplayFast.packedGroup 6 0x32c645a81310a0a31d43748ca5091a125c24c8cb102c22c0c206844307a6026a658c5050262123424d84990912156c3258c750dd2277c24b828b05062ac45868ca7037e053c06f843b139932be2cc81e3051609ea4afca9b12bd32b65a489b317a218bc4eb89c30e2d32ae0b087a693db10344f64ca986ca2b1a653c6e9081a138e4ef84e2994b11d424a88fd0ac2121a24bc49f092e281245ac9bf11ae22d2154c45b0551328e04a83f907a932860928ab8993f14145dc4c9d8a5a2fda64dc1c713d5325e1928c96993334642be4a6d937e25ec3b885b28c6b0c5c536461f8c6a187a64bcc6113790dbe1b78b86836702140d94325864a26f264acd3f1aa507366af8d61182e0fdc1f781cc9927026c1e947758eea297a648ca190461134e2698dcc991f110c3b94c8d824a31ea645c62f184d322608d8656990f0e4c5814c858fee2cd2641c1d70c413206317873498ff3084628862f07ea2b4263ecd5f1ac2284439e48bd88861dca39ec8bd0e7905e61bf841882ab05540bc818c98f70a2c0ad8b0c98f3097c63bc005145519865fa8bf715a20c2e18586609843309c6104c75851629a2610cc3115fa30ec610496992ee25a2632cc6508c901d603a8858829f0f74036814e98e7027c0584105820a27221a6c34d1371090e0eb8557048618823d7c9b9062e1eba4f1c19905090d361a789e3069916962d28460985f026c07244d58516078c61744d389a613541804c71826201622e5c5cb13792b7e15c87f115be26dc50c809f046131be11189b3137213845384c6d812a279258bcb1705fe17e41c04c67813e0392631c28d105131864dc842b068d2cfe4df897b167d183e2e1860f16d530de21585c2983329bc39b4b8d93362e3231ec5cd0c79290e61b8a431831317e46e89b692db25b45914c5b8ba62a9a4b2c77712c9316618286da98af1de4365c6df0d952d6e0e08b5a89971dd42654c4f94ca0cf25f9cbe317e531360f28777051609ea625c43d083e170a621cb6f187b046c32c4c37886e104a36ac7070dbe1b52265c641099530be15987a297e729ac5f94c19886e170a495c8191255305e5088301182b357c1f98d6097e718bc53189d695d3357c6b08a1115d2193a52fc6250c791d3e0a583d48e330fe418046618e9e1d5c18145ef90321daa12fcc4704be31222efc4e305e9154e2f783990bbe0bfa271c12510b50f961c883e489bf26fc1c485528447088c4de43b994be2bd40c642238cc2135c26f871915822fcc27184e108a2088c1dc89b8974704ec41c43b983ca0ee426f84d709c61394270893d03c218040ef8a4705722e8c5208c150bfe1cda560c13115813056145813114d200c43a4819097e7088c27284e1051609ea5f6c37f0a652f9e20685c497ab30dc2c5466197aa26f2020c0a10cc100ae015804097ab137c2708546979f15842a549e190ba0c0a143c28713c12cde5b98b0f00a60c0258dc5fb14491c6627084df0a8626fa302c7190c09088e26b84df17ce04c456084e3044613842288abb13362c6c2d986098c1226f258dc7cf04452b062b089770911088e11187db17ce1db462142239372088c27088a480ab17fc02a4abf97da2f524ebcbed166e2c6a242cbf3090900ee59b8bed007505ae59b8bed02d523564eb88d48c1b275c3064169966e05a23a5cb3717da1d2a2a8cb3717da1542535cb371581169659b8bed0b49263e59b8bed157d22a659b8bed14d50c5659b831486772cdc19d462f97da18ba284cbed166e14223dfcbed1151002e5f6800b183230ba189cbf3062518165f986048afb275c69744f197da305a237cbed18290ebe4eb8d30844714344de813109ae13945e7829d0fba061c4dc803118962f9c09884d709ca2f3c14e87dd030e26e401f877f044624141e285fb131d088e27284d717ce266c14e81310fba07943bb877d0efe1efc4db83af0ac2156c2a785570aba061c4dc803109be20b42be867712d62f9c4cd813109ae138c11184e309ca138449e8087187a10dc237840d0825088e111851309e1312e62586e913bd312e5f3813109ae13940c389b900622ac44cd84df1896235c24680590936047c5d1840d0123024403a88589897292c24980a30ce525ae246896b00b131160a2873a875f137c26b84e3127a122424982210436053404383af086e19dc61e4bcf937a2f9c5e78c43933613846214a4b8ac2153c2d9414d869e0f040a6865689e308f44dc8a4b078213c25e7cbe70eee26dc5e7496b893625aa394c03f0e52061a14bc297036e0632621c70b0faa1fc45bc89b6987b235c4bb891b11e21972346c9b90d1a0d3a5f3c4df09c22f9a020c041109530e63fb85f716c91a3621b868c964b111c2e247af94962c923d6c7ad0f5d00a60188028986f10dc1a34c3580622ea2154c1310a9e122207dc2a901f62d12616c8c905ed18262218608939b12344e6817b891205ec2464991937210ac4c84c238c3a30c2610cc53183a1cd212bc2571391307e2fe89390e6d1d363a68464983700e46074c138a0e2442608c9bf12f22cfa607c127181b14140c34b9782522e5a605c82b15162dea604c7f30ec6259a603c53112dd194e4db81430ca5301606a8222980704d4090885a97fb26e4282883a97f704c45cb4a978ada15dc54b89be97f328f467d4bf39c2615e470a47f598821fd212fc25f04b6)))) (q (q (ReplayFast.packedGroup 6 0x199c2654261880a0d3212bcc471892098412b4c6b8b3226f262dcbd117b211843db8c4b993a2fd25f6c16117d9291636f8b648cbf17c439b463d8606161432f45538cd207042a9447183e2070431e41f783ee004c2384965838a07fc52248d58fba2592369c1ff0ef21b4a45cc9bd0b3a29c2401c45f03be200a27dc8b909f50f3e1e784fa919722e446544ff879e232a189c31309fd133e18984ce875f0ebc46a4c01875e3512278c3af1a850e9e1d384f0874b0e94278448198d61202237cc0108dd06ce21381b29843266c62d4671862e19c2544c3911511302e64789bc83e707cc4db4415882a26f256bcad713792fb60ec8ca096b72fb44de492b989626f2433c86712551ca60e18b5a83a307444dc44c1898226e2285c50b0e512f9660589be96f307045f2454788b6151a5a7c59d16f122160e08884969b07c45a749db803e276a3b2c1d716990cce19283328dab32d44de46bd8eca1b5222ec8bf0d790b6622e82d88e331c646104cb9841608ea014c165005130d653280ea97430a4465740e980f2221a023c047020203a2478c54f0a7919e619188f080fb01f433c437d806e0df203ac08d00e9263e0ad897482bb05740ac82f488c3263c23048f182ba30d2346c68d1365134e2698dca91df1fc43b187d48d1b1a341a547a398a21d3238cc7191741119647888ef09d10dbe1b7865682d705ac23241ef83de0ab43d144678a9e119c29e4bbd85162ef265bc1d717a5286e31786ee882b0c5c20a49dd84de09d4117418b831a27740c54a09887e2822412ca1b08dd203e2648c988afb346c2be41f58b0227920f9c56d0886027c40781f303ea209455a4cb58722166445e4cb3937e0f146344cb188ea116c6344caf9606209a60dc29102c2306a38ccc0d18a10d4621583508c6718cc38c4cad937e19d447e4ca7937a0dfc649c423083118d631a89bc941f0a440ad8645141d31c654d8a4090f30bcc43c47758ff61dd2500cb7502022dca248c4911402122a5f7c2b3050904160ac8bee82072dcc081810498d326fc4cd8b3e9873168c2cc85b312f626fa606c7b318651d463a8846097ff2c0c13d4bdf88861062045c44301152e7e04f82bb01c92e4e5c989b695af110c20b4abf8a1e370a544c4430ee522f645e89bc94d321741b984610cc21d46640875094af2d245e88cad0c5e001455f49e19a1e344443289e0939b15f451e8ad68a8f16642a3496b855a169a46ec9df0509236e09885030ab6122243fc04b08191f5e610861d18a11f364a58b15087601b23bac6df11b51cf62218c928d0726fc22d83e487ef357c6b083ef87de0fdc4e44543807230321f2c543137d0f764df856d07c90a061bf828107b90436086810e865b0cb452b467f8a0e281212dc25b107119d647085cd14be0f12251c50514a9018603084a3137226f44cd89bf0b360e444de87730885128e03089b9094605940b082ee8c1305940b0840d12be2c0a241c9b9136600e4215848307e515ce6348480894726e403089bd0b46128c145844304f61dcc0ef8a690819129e63a88e4894714144dc42ef937a168c176c443081a1dca0d7ca1f0b9501864dc893d00c206bc4de86090f9a21fc4dc89bd0f9a1ba40d78609094626fc030893d05da1c2c03042ed921e244c23a88e311c223ec2b986e902620a2c39e89bf0eee1fcc3ea82ef15822c8c1458131176224f425387750fae23740ad8c390bee198c3ce87370d0619d433f82ed10be1aac16985ce91bb04c43948b168e7b26cc01c842b030e25645814573940a126c24b828b0ae61cf243fc70b121e11d450284990c961ba424b887f08ea281424d84990886125c1458c7518e2329c036487f88862c0c136839301362dbc0a74573936e31d44ef8b0304da15ca253c9bf0eee129a3e6c6090946018449e89370f9a08ca304c9bd094626fc0d780611372110c30484a3137e018449b877f0efa19da304c6e911ba26e43748131092e0c941f989b3137e1ddc6528609140a238c55d8499093619dc18386cf014221fc1e948dd906a20dc2e9860908ea0f14145830716061cf243fcc751606329a39ec9b70262125c0c3896b00621a7a304c131137e16cc5258ac1092a121a253c937137e1dd465283c5158216ca251c9bd088626f44dc83910b321dca241c959153511e61fc873c87e726e401c8c60835f14144dc4061937224f414581af00720fcc64b84830e2205940b08233121e11d40988a05030a26f42158c61081a20ec50f8a9b00c211e2241c3f3137206bc01c828b0262061a23cc2b10ce50fce28289b885532ffc237423392262a244874205940628aa0d7c9b9055215dc0eb89bd195e05940b0840d046614140d782a90c1232bc4de816102ca10340eb8577116a0fcc43f41af940a04c437484990936122458189ed0ab6027444181af087608144e682a104750fce25388dc846732bc0b0893d055226f40b2840d0e2218240eb857708ea12842518495122e141c119816102ca10342bb89b30e2211d448b8507121e20dc41a815b137e075c14589b9126e22d44bb8b7f02621ba4472847911e20c1c04e8b9f0c4213a4555822f07ae0fcc5ef8482846704c44728ca5090e0274441820b046532be154828b177d25ce21d83dc8c1326f40eb859917a50aa64dc89b7137a32c449e83910b3214141548973195e1c4448783250c11) (q (ReplayFast.packedGroup 6 0x26c11744e18ba616ca26bc0a907a912864d98299197d127e30688e884ab0d941b5825486c70bc41b2836284ab086c12a44938fba2d7a1cfc2bb136d0b3e4df8777168105c618283c4829305c42ce84ee822f052408b84aa84bb26fc3b68b42848f2cb44df421d848e27aa024c3010a6201241b1421b84ba096418041ad826e08ea0ccc63f077e0aa20c1c0f1170905ee11f812f043905462cd899b137d018e0788b4480c30aec04f8443058901664de89b700b206640bd8061093e0e7c4df899b10de0b3c4dc8505026221a45ae8a850eee0c940d688370cee0f141848ba50dd2056c133833304ea163c63a8151052e2c5417a85b10aae124c310821b0942060c03183d6894f33ec46988cf1a1e34444328d0710ba2ccc515841f98a2120212bcbd9083e095a24fc599073d126619284c71692110c3508418859f0e7c167859913790b3e0cc89b70ec605ec1928061059e01644df8869150a21bc5ae89bd133626e428283f3136620dc33b87db078a0c242418ba5137219e422181310dd20bd439e809b0932128417983db13ca124c0548053041e055c180449b92be0bd20bdc17b073e16644de449788ea243a0bdc93d033226fc4cd839f09c20184437886d073208cc4898507121e11d443489bd16ba06b402c8131051612340bd88db092e126425d87cd02b60632030c39f00b231ac28b8060892b2ccc63f40ef8bfe03ba242c7c70f86243a241c86f16c511861598c2e88431f443e9890e878700e42158854873f01644de89b90dd20a2c4a980310262056c63d89df13c501860cc89bf133626dc3bb80610d662a6423a8ac10a0a26e20ccc9b9137a066402c435d9a3a0eba0ccc1310516056c3748c7b094606644ef828286b311843a587b317b10cce1458332866b16744de433382620632163c7b705870fd462542078446149c4d9420580f229a2066c4f502622aa202cc0cd00b208144ad839f137a1664161849f040d0b0e0668059040a07944ad89bd0b3214ea103c1e50d6908160668059058e26dc4df886d0ef225544a789b9040a0d4c3b042059172088c4d9405980b226e436a40f593fa03d450182a881f30ae413c4059819a26fc43489bd16ba01644dc8505093e128439e84a680b326fc06689bd040a26e428288690dd22d7424b8a0518ea126424d89df051603e402c4205819a26fc4de886d10de24f44db82050b3a168c1a988d7122e23cc3658760840b03345ae89b9117903e639e8608819b033428289b881eb315463b83c2819b26dc62d80cd08b626fc4dc8495137a03e44db89bf116a25dc35985a3137203d44db40f9826231d465284870ac203e43594177881a2bba066c0cd137e3302066c0cd1981042e385899b15261f6c55d88ee819b26f406689b31372120c01c8161127d03364db8c5b16562b04359877705162f441d183a50016307461488af186230fc62e87790ef638044c689bd09ae37646b9880517c62fac0668b49098e175c2378c2513fa30ec2b9820509f631945a8810b136e316c56086b3131a26f446b88b517ba03d44dc410b9b62192c46d8bb1140a12fc0988d35097205dc4dc8ce7094633bc37d8d0909e2233430688f50186121457685191ad6356469f8677088603e441683c5021606b40df8cfb06b20d843d78037007e0a94339866315b1042e626810b117906fe4dc8c31136e340c64c857d0ab214ba085c161081903e62d18c4d02c20bba07acc4d02ca058417740cd936e316c56086b305161dec4c6893d137a033445a882d0c960f144dc83f3085600e460d8a9b062e20ec03c8b79019603c436240cd95821acc3bb828b0ef6079426b893d0b462a54261892d04f20ae407a89b907e610ac01c8a9b062e01e410380cb197603e406685cd100e17ec5bc881b16ca0b2416187930f0618ac31e40f58c96236c5028177037e0594145893d01ea27bc21e84210b86105c1ae810b0a462c0c2928079066a032c01c833289af3304528822309c2139426b89bf13662b0435981e50eee2d5a3ebc5490fad01660988059023e332603a82f4998f24642ed870f0789298614c8a609477110c51d4c6f8516277c13d4c5b98de018246ccb6102010f0e62a89fd07ea2362189c3130785303604a80ec83f307e45f7410382062dd21a8c4f906a12bf63a68c0d02d50d4601c835094d32bbc46f4a5783c62fba529c2ab177926465a88d06800f001c4e54101986226dc60e8be317a22d2426385d7020226ca3aacb750c622dca080ca570e6a04022f4c1e30bd1149e4dc83211321133e26785268afb339c4dc8c990afa343c6888a690ea9236656882a88bd30e0c2f444df95fa31921c4c4df14a60e2229eca530a7904065ec855907ea316c5ba8b730e2e0404002825e90cf23644334bef8522056c5f74cc58f421cca661c33b0bad31fe6838bcb9a3a13c23ebc423082514ee1c8853a87130e242f442078bea081c39986df179508163eb8c7f18a218bc002820499831b544dc4a45906a19dc4248a44997f00e42158856997b0c942e54cbb906a17ba301c2a10c0532d63b18b9c8a7715b429d47b9993215f443287550f722f6226ac15b09a9328660e8c250dde1f5a64ecd591ad5323e0228672839f2fd40e78bf688c330742a88bd9184611821b7cb8706ea0dba12ac25504a627aa265c021012619620a8c9b9083e10640a8834c880b) (ReplayFast.packedGroup 6 0x15e45ae853517c90c6642a811d063132464a881850396307a644c499137911a622d846898ff059c6268b4f136d28ee51d89bc98ef16742284c6d88862e9a35ac85515a61ad23cbc7370f2e1ce2635cb590cad31564df899b0df5203e4078d3e8c231d1430843d9987e3152055ca0118f101ae03580ab07b1319e47686ca98b724e459a4c518af21ab2620c7771061308e4db857118bd13462688ab4952f2a5c5d24c1386fe0e441ca89bb137e266c45a40d5816e03540c64b13962626da608c99b137d303623a84d91825302e011801f0256252c63d4bfb837231ea4b1c5071246258a5f0c2e306992c5e58b89be97af04c455848a7825e229a5eac5611959150e098854288e714144ae84730b3e00dc4bf490f878a243a4cec12313392f2628384f3122d23e622783c48a9b15842a684388fcf26e421a80390fcd160e2c188f881072fec2ae813101062ac42484bb589e6088c2774af7806e2bda5d1c56113fd2ae60948ab886e70dcc4dc41898602252c0198188936b26d436547b99a0632643dc8d108b1b15dc55a41db8b1a076a1d9c3b31375165e2cb8bc897130a2c4a84b85827e16e25b1c2ab0a7522ae4de88ab0b462d744dc88bc915721b443788ab0bba248c46b86e696bf22ac46b899b0f812c464ef8b5691570cd45ae88bd137118ee31d88ab114529d60f18a74902f1ddc588431995a6205c4b74295852a0c625a1c12708be123258bc8d7162d0f8e4de8443194d0f5e17983e307ad2d061568c6684fb0ae43f8827c965b0cbc1c785c487070e0c2d9402b866200aa592c09b16dd2c5e4bc8438811b01dc04688588923193424849358ac215341674931926224d43d54afd878a26fa575c04506790526190814895c726f41908be891bb0a2c46e4a13802605da4f6c1b5025a064242ec86109d2021c42b44c39606130a117cc91045d14e60f285388f7332643dc885d1a1d0d8614689df05050d7e1b0835f01c914e629c882e92d318bc5098ab68dd726fc46b86ea90cf26344b44541906a219a29ec9bf0a7a15024b4c86911ae25a2248c3010ce612424abc8bb060116562ff8a4088d715dc4f643dd937e11ac2ca83dc8e9b26e4190874c8b07160c01fc03f13710c9e4dc832712ad27ee14c89fa831704b40da818a9597292417a4ac7937e2a9459f4aa9936e008400c81d70d712a8617d8a688ab32e6c516855891e323c44df4a87937a10346054a4596d60bac1a34a158c3a1edc4db46a78a9e1a9c4df45518bfe17f415680e483a31a440e843a7874e2fd41d283a317a228545fb44838eee120a0b5c55102d5126e206849a91f32f544d948a98eee2d8a423c1dd11f11f4e1cc87d28297052c4dc450991521422233c467137d05de00681768aa7211c52241c5838a154a3fcc76d0ff11e0e3ee87828a4f199429343c3878626ca435ccbf13650e261c489be8bd317a44df435186420d42309c7f3196910e64df8831150e16ca14fc613137d076e14f843881b70ae406d40e983b603a2202c86b080907de00781f6833306644124a959372108c4ab4a698aee0f520d2c145034a1ce2370c6f90dc102b604e80ad10b1299e4dd82e307c60eea3c2c56112f61e144dd8a4d17ad29462bb86448757322411d411185fa208456640ad87560f62013c111004e02b2515c2eb090d282e04f8b6e940725544db475f82621d7a4f1c9b9006e278a4f5c8d718211d7e282875e8df71bec4df49e386d625ba270c4e1137d1fe64cd8ab2895f12cc50584ae80131fe4004449185ce12424a3c23f036a20e249fc23f02ad0e0641b838083a30a2c0e880b88e0b19dc382414b93760b8c563814b0775043e4dd82e9128d04363398a04820f043c08681070ce50ed64de859d076918ae22c85b10b790cae22c859d065618aa1dac32b127d01ee4dd842700f60ed24edc9bd088e10624e0c581049629924aac955137d1a2e0f287770eda1a2c4db49a180f62bba4afcaa105e9256e4e089b692ab0b3c5458a988faf1f5c4de44a988ea12a24a7c99b154d1a460eb828b0d2124fe59289bc827b075c0b6812902791a3615483bf104912a65c484a88b6b0c0417285b486f326cc01a80f310a906b611f81ac86e31fbc346436f847e09041b7837106f20c0246dc143057608ea469c5ff109909560788c0c849f026c42c414f836a06e44a582f3029d03465da80d08493276c124824f139108860928255044110e621c8354919f029403383d8917702a403483d890cb309448e8c4113f920b62068acc90370c0432b8ba28fa719dc58b406d887e0bec03647d1997e01bc1e140e7812a0f6c05480e6829f053c31c4719974a1cf2284c4c70afe2fac1548c270a121c640b542f985f22b32165c9b70fe60b2a003c8b307de22ec00347cd8886103420847c7881a1cf22a8c55115f91f0e0788c6c8f5f01e4292479380960bd234dcb6114b229aa218c43114cd036e050869b01c902ce06d80b304611e0e14e8131030d1d364dc842315951bee3bb882e8d6b25fc5648be0876f167c1db444d83c221da1d4c3a107522bac1ec844d10990d5628183548c7b163c2c989c88c5f0a340eb8a8282d7131c2bf8beb0552175c3178ca1183a15440b58c230e9918ae27a85148c132e04180459b881a10622acc12f097a122a29dc9b702861c4a293c7f7134114960988ae28a471fcc3bb849289cb))) (q (ReplayFast.packedGroup 6 0x2d7409e89bd0ece05c42a44209813e1e344de804b1102110c401858c818b2df404f83b30aee050c0d6823b041e082410680c501e616044a1899b16be22d24a1c67305ca141424347c19336235c3e048858a8e26f23c6cb41088626f238dcc1d131a2cac5bd810e8c5f307453381cd0c5e1c6c4de8b0913361d8c3ec8855176e2d2c2638b4b077e0aa40eb857f1302250c15e816911e626ea38dc9bf0da918be4b4887b0df21c6c317859913791c6e4df839d02de05b42c345f98bf222122c3c9bd1102110c206842b153610621cec769130224e42bf833b098e2d845a587fb166a307c3c687210e3611542ed8793137503862c3839d01c12ede4cd87d90ec621543808abb0cce12643b04b09937a2d3a071c0e313792a264db8c330c3a0f623d9c9b718621ecc1ec47ef85ca1fba53ccc33136e002c30e88b094cf002c61588ae91e719b433588f294bf14144f64a598b922a624fecc2b187e27f20b4cb6114b205a243dcc5d09fe0734156887a8d4b0f1435248f38dea16644df8cb3078a126455241cd986226dc00588b1115e1ecc60e8c28839323cc6d84119839a071c0e483f6822f046408b883a8a6f0c8c29b4a3b8a8e26f23efc13f023d14de213831d007214da03ec38b00f903464dc8b5d10d21f7c06844c193720ba426047ff961e28043ff87169427062c2c04793864a0f8c4dc40db8f26036a3c4c9bd08861e224fdca891379136e26d8300939b26dc04f82ad0f2a0b1242cc6c5107515d64dd837f14cd023e03b808f071607b442c44c58aea1312406c02100320a3432b807f03ae20320c1c2ad03051f8e3f18808853f26fc434898d053d0d0e1a18341140924664e68c98921f07940eb86b3136d23c62068cc88f6b025445d89e48153027c22589e701522a82220c013001a152422046a585fe1b444da410f937610d4087448985be1222233c28b0d490ff64d98079094107be3bd8a5e81d30a644df81e503de16640b28161073a03a423343fb87fa0fec58a47a7827612f425646db93d21e9c17a44938efa1fdc24946c98b3a2d5a342c98d0b9a20ba2eecb9114de2c822e2cb7516e62c3c5848a788b37110c07544998dbe16ba242c325083109163da8245136d11c628289bb05d22edc2118a950a9203421eec9bf10d20972194c67905e9066621189bc82ef07541f640e181d22a6a066c15b118502fe5e887dd053a26f465a844303c2077c4dc842b153619e42cd406591c20192008c199137a131c5a48011137e166451083dd127226fc0f186c9090a11d44784065878a238c62c401180ca06644de80110fba2d742638b4901c228ec05f80cc81c3131c5a4868516ba11c422180e10fb6131c5a4868504ea05dc43789fb137505de5ae8471078a126454940e18b8a1e2419289bb10de0f145494011833226f4221806516ba131c5a48685002201945ae8199137a0e8c48c8a1313761c9c24c886f10da110c5ae80e10b461dcc4dc40e18bba24441e288e3060a1b6a008c01110e621d444b886908e226ec2dd8325185a0ca40704011833226f40328b5d098e2d243428177121e109c008810f137129864ef88a094270e8c0cc89bd1302110c2638b490b761bc44dc89d990062a6a487c199098e2d24342806516ba26f40bb89bb002321bc4368b5d08e20bfc18483c506a6131c5a480e1002a00444878443013e1632487c9b70ff61b7c24c8c5b1602168c4ec40e1921e1fec1a982ff078a1b7c0708c5a921f26dc55b868191022c0a238cc890cc503864ec82b302b603841b043318cc6243a0bbc4430b3a059c2e28331065e2da2032c199137a01942638b490b3a29c44dc4065994a06642638b49137a0e8c14e847100ca1a044c0831b155e05b403c817692331f74523898089cb15e44c684e48d0326f42388199098e2d2414e86811426323a340c079191d01960328199098e2d2414e87dd137209dc2a1452585ea0c1c03c83c514961492238c06504e226f42d18ca50332131c5a486810746075c4ef89b7060a11c41e2891913022984192893914e52986025884b005e26e248cc02d127203843ba86771232141c53040e1805a168c1bd84af14c101960328199098e2d2465289bd137210ac50f80e080cb0a740cc84c7169226f465289b9085601943ee8c8f001a004c54340e18332131c5a485c301c229744ef40e388560c5c5e640d391c21d82032c27f01a6038c3b984c3007201940654ca5994a26e265fc443071e171265dc9bb0d8e217c1758ac0996b056c18d496d930e25b2652c199098e2d244de842b063a32944de8442994b0e3c20c4ca191ae1b9a523c59d148d323e4dc842b183600e42828a9b068e0b7c5818542971703c45c5498197c60efc4c04c7390ca15ca5ffc91d13fa30fc6318c3097e716744de4be586860d042444b93936e075c122823695ab0a2c5ff48d39726234c07248d1897612f42c08443067a2b5464745138a1a144c4e448cd97e61cd226dc9b7012e01ac11a44af864a141c26d86a880772d844d98a5900750bc617884bb095d096e0da812b04b508b646688d117f2341a115c22b045a03922ebc4c70bad1aae32188c90d552e4e028844701c90ede011801d076e26ea4cecb9318c910464de88df082126065f582a88f2b31cc4db47918f221e54399417b8aba05ea42ec45f133921563f889808c37186c216885c8a6b) (q (ReplayFast.packedGroup 6 0x10d417487e7146a2ff2147c28f05121f5242ac855082528763da830094370acc19e4a199436029a50bc99b162d25b63b689be8f5b30cc4b689b686d726e418b836b108d18a63d68629060527f61c58508892b20f424a42dd863a0b724fdcb6d15fe0d32278ccef09e125b6645896c93d7322c50d49e791ca0bd43cf812910b5275e221809f132915162b6845b0a892726334866713f6229465944f18d4a13c24d0c3210846251224ac8491a2233ec24a431f863e13ba32dc5790cb61aea265c9b70032132a26cc47509b2141c37349818a0a26e243ccbe3073a29ac43c497d94761ab23a8c9b7186618743a8496d9876029e30e8b46812726dc04980a6871b0e344de423585721fc411a4969835216e20e7c45b0c8905de5fa8bf7039e05dc56849558f66307443247358bfe1cd2053c0a713cd197642e8645060107d622181f4886310c4211865c92872b44645492f8c1632045878c4a86c7078403a40518a3e0144223836289eb13d4558490f937e17244aa43af978626e21aec35d10f60eba442c4bd110923ce154898117a1211e2158846910b04ec25547df8fbe26f21cecbe3073913c65e584f110f72fe4681445385162f5a026c04d08a51fbe64c87a314390d964dc83650fdd0d2e4dc836505ca0d2a195c32b137921e66458a630b29215e1e28a92848309043398c6a899b03cc57544c789ea1e0a237c9b7013e267c50c8a9081fb134c07e84cc8553131c154846f142e175a10ac215042e215a324c6490b6921564408a9a908f00d44b7482594362d1c346870d8c3a1c323efc43f062e329a3c6c15b14a51d8e4dd837f12f90fc64a5887907d7252c1f583f116291cd602887328e57208c517470d9862320230cc9c9170e1862245c48f145a122a19dc33b055211bc50b8cc2873b0e745f5846f13022f4466140c58f7e0312069c63f0cd622bc3d980d28de718fc33588af123a034a377ca41137113c668f84f08db7347c60043af9a3e0eba36bcd1d180108b65a8822c8d4b2d446844695966608b2240cc5309011a366298c64874f0e9c6144685874e30aa005c3a700150e961d28c288cd70e94615463f874a002a317c9d70ddd182e4eb87348b2b275c61344c7898e18fa2bfc4c70afd0cee19d863e8337089c0cd458796fe1a920c4c15b0311120e436848288e311c44dc45398d0a26fa284cb030db51356191859482d714240b5403b807626f224cc6f3093112860f1890e892726dc04f8a32888332fc4de43e5888226f21d1c96d137d0e6e2ce8c7e83b3076455c4347995226e2142cb2d1379083e1c289a0838b116c42341c38386071207ac0f5137d05660ac87de83fb182c4df41f987262bba0f7c86f03dd073623a8538833f26f43b3859917de07e41cd892e833728bc36b872a82e32a9461c4169933623ec40b413d8b4626f207ac99b13d503a62218b9e81c3273c064894a818b22bc06240d38ae60f3a062cc73079d02fe23a88d7019100ee1908694802300ec5e883a3074a031401d8bd107460e9406984ff11963174008803b01a613fc46580e118ba02fc4de842b13362f441d183a50e1604f44128c2b17fe05940b0840d15ad02fe4df86d4802330746148865104a0cec2638b611696004433280e9017e16644de40bf97a20e8c52b8be317d603d461f8c3118c605940b080be81d326fc3bb894e818b26dc53c84ff119605a448e8c5d17a20e8c1d28c2b104a0cec2638b6116961fdc3fc80c501d226f2062cab302a203120b4cc1d18522a22070cc5d052209dc2a140d380762f441d183a50016299c0e688af104a30a460e80d310f605940b0858681a70cec5b087fb098e2d2c3b180c502a22aca062cc630e1a05940b08b9d133626fc05fc0e1137900ee4de803b074e2f8c0ad80bf0b46230c5f78a1f0f1902fe1d383a50afe131c5a58be307460cec5b084d5137e02fc1598291018a0e9c5f18767085600e450f89df0a0a0b7c1a340c596e232d437a86650926149c2fc8c210efe034a01dc00b07ca30740cf828d183a18bc27f88cb18ba1f6406288b90075031661889fd11721c040628171137e266c09e857f0d1a23bc5db815b139e26f45a584a1057a066c0b481fd137623cc142419f936e29e427f88cb18ba2a24615820f1336067c19d8b61098e2d2c3b68526841f083c4de43e5985222bc27f88cb18ba21944de83e518ba1b544cd89be87cb2a241f289bf0cd623543bb87dd08562d8419d857f13021bd442a80390522056c3348667078a14144088b8b139e27b44094829860e0f122fcc8370bf10f9633583e5151223545b0833b0afe13544c043e58b32116c1f2478d885605442e54767805e05bc38dc323175119ae5a584c70afe2604215803905222b4c4ac815b052200e421585051006273c4f68a9b10250e7619d857e841f26fc1468599105205940b080e0841326ec2a4810e833f26dc2bf828d130208240ad89cf033e1e32104c15b00721bd43b68527130619b433589bd078a10ac282881113da0c620b8c8b9018a056c4de859916a6066c4e7413d8676131c5b08613169503164c0857f098e2d2c5db86d5137d00ee31784ff18ba232c09e8701183a1f644cd80c5073a24e44778bb718561fd4613803b0eea23ec3358760827b1b544df40c5910a0ab40eb8c1d051a031446a8209133630743b18b2b0e3626ec08784751576) (ReplayFast.packedGroup 6 0x63c075407185d201c4282899b017a1db464b898311f625c205ec6e9155e15dc017803511ca126c4f4865c81770184020814f133626f438580bb017a184c1558aa88177053c3fc80ba817b108c4d9803905222b4a05dc0bb13660a444d98039035625fa05dc94b141a15dc0a181a706fe15dc4a5819d14a20f5c22f809d18e22392030c041137a053c2bb899b13ae011419481b1144611d43c989708083053c2bb81430eda26ec05d806102fe235415585f900822a943688b9308a9018605d89bb029e0564030818f137101864d98159137a053c04f8b5d08860be4074804b0aee018411f89e911b501062fc876d11aa26f402085f9017a28840e240bd996621f405080bc82ff05fc0d6886f034226e40a782bb0e0205fc4cd86e7033211ba0d6c9b9137a053c4eb804b02fe1ba40d6825d032506b64de8701029e050c0bf899b0dce2cfc0cc81f283431c0455d81ce832727a44cf418f93361c043ec876d137a21bc374818f11f605a41e28967017a0c1404e89e9155e279a0c7c9bd147624e44d9842b0dd2266c539828f106e099c1224159817626ec0a7815901d626e20acc9b3029e027c4dd8cb114a226e44de86e903ea053c074809f0576012c2bb89e9035903ae4cd89b30eda03ac4de86e913361c043ec876d11f605a44b380bd014202743138aaf078a0c144f489e681d726f42158cb10aee050c59f8c39072211a4147893d096211f40fb8854817b0aac2bb8143045d02ee05d87f90a4102ee0a7817f057626f405d846f0886027c15d89bb12f615dc4cd81930a76046c49f8a0b143902ee4de8443029e027c15d89bb0aee050c4cd89b301d203ac468804b03422d74436886f05f20b141cc81b5025a02ec4f48443013e0564443858c817702f405d8951031e13644b441a18576234404f844301d615dc0a18cb1034229444d485b9142607d428e850302ae092c61a42bd88be2e12132c70b11dd05c61c68382829f26dc0b88bb7029d09763808abb039e266c3b68967137a151c367886f0f3209720e7c8e3078a19dc57841998e021db44cd89bd0332115436887230a8e2b1c33483808333266c3b6897d0e021f6c3c3878b0faa16ac36a8669158d053e0a7817102fe064e4dc8131137a2aec47088e30a0a19e40c988030819064e0cc8307032506661e283990cee28945c4414f93720a2c4de814f137606640ad82e6829f05c43ed89b70eda266c4bd814f0fe62e742418715195a151c4de414f937226f422189b713361db44bd853b174a1ed40ad867913361db44bd8ba5026214144a0814f04ce22f20a7c44312ba0634180814f05e61cf4472417182e226e415e89ba82e30ecc4d989b70eda266c4bd89bd0a421f643808c0902d219b45d2853b137210ac37483b704ee09941398aaf051e1dcc29f82b1127a00d433981710b5605140e788a0876f26cc14689b7076626f4290899b0e021f640b486e7136626e42158507007221ac1db807913b20c620e7c3cb095505c64cd897b0eda2e940b88ac7051e116c0e7893d08e514fe4d9842b13361db44bd87d90e0205a44be8c090cda022429f86d10b561e2c3c0453f8a8e2b1a29dc391072a23f2290c9b3052226e401c89528343110c3e1897b0eda27fc65881a10c8a011429043b3937226cc4de8767076609dc0b68a86876726cc1d989bd1366110c3e1853b05662344266876d133625ec29f412393760ba41bf86e908561d8c03d88e505ea048c24545bb99e2340c48c453f8ece0edc282830105e60b945028b4308ea239420687188a771f0452b4521835211ce51183008843153c5cd43b7852200e452f432986fe110c5e042e793760ba41bf8473077501064bd876d133609bc2cc8275196632b4020853a851f32f4539424584ea0aac2bb81430fb21db44cd897b12fa2b1c18486d10b561e844ee8653013a257c2b541ab93661ba401c853f02b905fe2fe817e834f0bcc25d84aa82ff05fc5ae89bd088617fc23089b9032722f40c5827502b1062e374832882ff17fc0c5817f137a275c5db89b682ff062c38085ff0eda266c4d981a7137a110c4e9809b05660cf43e088d1048a17fc4d982b30eda110c4e9809b0f82234419e897b13fe32c432286390b020f2409c8a23135214744dc842b08322a6c091848b0356313c147817f032620e2147c9b30bfe0acc19e858104ea2172122c9bb06fe109c1738581083226e41928a9b08be048c51185bd0a0e14820c5c76d133609140c5872f0fb60a3c4de870b0faa16643338cb313761e4c42b418b82b61db44d98421137626f41bf82e7088617fc4cd870b0b760c940c585811435062e0c58507181a148451142e793760b9c52d8ba3076d10864d985ff0eda25ec65889ff137a110c0d0825514ce283a122c76d034e1cbc4de87db133609144dd837f0e161f5455d8bf10e621082122c76d034e1cbc4cd87db0e161f544e489b8840731241228c468043008c01083ae8403080410189e093ab093412889e08f13006400d83ae834f26cc4de85ff0886274c15988d1034e1db44bd8cb113fe18e41e487731371069e3c489ba83431db44bd8cb113fe191453c815d13aa23440d381a113e929e6221809b185e07d40d38a2294cf26040c54a57954626ca51acce709e1285e4df876d142d28ce5c78ad0945f266c650495f810e257a41fc83d107e08ca516c9b90072))))) (q (q (q (ReplayFast.packedGroup 6 0x35614589bb137a108c267893911ae036409e80dd0de20dfc1f18a1f063a12bc54d8b03024a27c4558818701aa167c19c83ba84f3166409e88d7131a09e4383870f0b922f7441785390ef620d43b588eb163909e646b893904661b9c41b88350a7217342e48c670871037649186f9122d03664de80dd143e0c7413c8ad5100e0e2c06c877281bb26f421185c307ca104c1c38ad513be2c0c0ef822b01ba1802267c9bd08460c842ce816700762a3c300838701ba290463744cd937a0dfc074449b8e2e182a0cfc5fb033d115637a877d0efe29f43e787610e520f1221dc9390ef61de43c889f90ec10f8614583e0814f029c1634409937226ec2ae896083b31be449c87f11672199c55d87610bda076436f85c0879b110c44d430f904a2d1c5358a0104bd0b1e6188c3b136e2d1c1638824854715fc4794209937e263410440e18d0a247200cc01901c2056c529420990d220aa070c9b9154626f44dc820908aa26dc151830f099e10ac20484750a0a056c09883cd01c110264df897b0a760182187c9bb04121f9a151c209027a172c21589b8844b306c54d4209937226f455182910936102401c820901120c8c22a89bf12f613ac2668325136e1da40ad82a308ea239421d8a73124a1c9439387810ad601e450f8131139e24c411281b703760c3c26c42a389360c8c207801902b60a8a26cc5570c79082610489b888e7352c1f48472841326f41918208893726f424d89b888770c944df847509ce244421d85b28937006424d44cf937e22ac45a44cd899a26e21a8cdbf06a1133600c813d093626f21a8cdb1097e0d42262c9191a7d11162228593098913064c883b6896328d45e584df0042250a21dc7030dfa2a9217cc8f51932030c17c43958b3a168c539413f872a10344ff813e879b1ba440187670563277c17a840d05610a8e374842b100612c4260836113be106417a85930b1e0a8c21d88a10b620f3451344c1851a287c18d44b983de019217cc9091a7e091464e82f8896310ac2e5849b943e21da241ccef036a07141ba447d816e16f2239c8e9071911be4e882f98626146417c4469845e0c4a22ac01914ea26f221ac7ed1011031e0638b1915c1108654d8af2882f376429541f5849607d2205c42b153610721ebcc7d13a10f461e48638879726ac0d843b793560d721c6c0c307190ece4df898507b90e7e2828648873311d422d8a9886fb23d464e84f706f90dee122837a8623249c18842f997b60be21cbcd3f05790e364e8837c870708bc267438199ce1a5215ec2cb1aa6030c15e837d921214641228bdb06f70c4c17ccdd105f10dd6061851906a324245ed8311848a374426782f98a5608ba173c50f12290b762878dc485a32bb448a42cb9aae23da15ecd571ad90a9e3df88b084a318fc457400b801622ba122ce01062108be7008604801f003c271422b801a31c20cdc2510335083e17c89bc82ff05fc4de40e981d226f20f4c545137d076e42389b880a30c5c02841d983d207fc4da41c392f21e120cfc669048906261c382dc824708bc4db40d1809e18ba040c45f03b101ee41b81c2809f0aa42ca401981a20b9c4df899b0082013c4348b3f11f60a4403d8019003600745c6890680f701ec02782e7137e0104434899b19620f7415582d112f61284528865a809f26e42828081003a006c00c80d105ce26fc02788fb171a0622027c08113761414019801d003600644de842700f60b9c4df899b041e26fc3b6819f00821534174815f03b611641a88123165e013c1ba82a6841f083c0c44081937226ec0cf82e90a0a26f4173807b008226fc3b6899b084e08ac23a864d06fe29440408300845726ec4de84270a9a2eec3b1420f8e021b9c4088654824726fc3b684390a0a2232068c0d103ed04161c58a3081a301ec17389bd00822cac4dd810501a215241bd804b081e102c1158bee81a30b9c03d8041165626ec08289bd146226e454d87e680f7048c02082e7136e2cac4dd89bf137a067c16589b900f6306c14885370fcd01ee59589bb13720ba421389bf131a266c3b687d90e0230240b4866d16f62a642a6850514b201ec1848a9b01a213044724123937226f402082e7136e2cac4dd8427137e266c0cf837f01022b5c22180610dd21e4c19182b304ee09d446884cd041e048c47282f5126a0af432e8897112a24f41e888d2865f11640a4c517029108264018208854f12e415342e78a8e26f20cfc9b90082285c0cf42d1937e26341ee42cb91921994227876d0fb626dc165898d0c861fcc45489a705ce21cc4708821106a0c0c45182d10b5104160f5845f02090be618b8c9285cf17cc35786aa84bb26e42118be08083010422c825c8577182c3d1428f937a0cbc220425d937a010428b81491371091637f8af0829313cc0a4413f827e0e5a10ecb4b0d3507de1cf846e83eb087429841f38eb61d7451941cf85f611aa0e2cd4b125206c46ab41b59a9623dc4748d5707d234d427841b18dae21ec36d41ad96ea1b045b941ab872226f20ccc70b127208ca0c7c70b0bcd05fe215806082b32dd45b98a010d8231f205ec31d0179053e2a784210b6903ae2e2874a81d3110c20b4041808226fc4de85990d0502f601c850505be318205dc391072a24da038c37d137101865ef89bc808326e4030814f008202ec3fc89b3086a26f41bf80710102) (q (ReplayFast.packedGroup 6 0x219c19c877b0ef22aac62640c5803a051c6b980d512ee235c07d89b3137a352c5f18b49127203745e885d7051626e46ec857f183a0e941518c5d018a21942b9838101b234d43068cfb184a1b5447e848310da21bc5b083530dce1d842828dbf0612315c09881c911ce29546e682dd02020b1c2dd8a35072d051e06a801d01f626f40b3828b0b3a165c13d81e103be237c63b88b481f726dc15680d9003a03ec46b89b701aa25dc4de8bbd0e221b9c0a388691366119465b889317b9051e00e80fb137a26dc5de8711127226e446b88110a0a15dc06e89b7177a05940b0840d0e2226e414581d702620b2404e827f05ba1594091858f0b2617f41b781a50d6e1ae461e82e504c103ee4de89b703ae16741f0402b91ae037200ec0d5136600ac49c8147027a0a2c098801d137a166407d87fb03de1dd433b8467198e141c0df87110e1e0d4c4808aa5000223f42b08409137103ee4db80fb0e2225aa07dc02b028e04f449c8981097e036469a8b490afe30741d282a310ca31742b98c25186630ec4db861d168e28d40eb80d5003a26f42cc8d73026237646d880c50702183467d896b02ca058407d88051b7e0df469f89b90aee2e041218c991a06339c67741bf927204f433b8cc70a0e119c098828b183e1d8419883c5007e0c140c38185192226e40b0827103a61ba405f840d05ea024418040fb936e0ab40eb85770886124c04f8759081a0f4c55a84a5093a07e4105848e803b03540a3802b027a37646d88b490afe30741d282a318ba031443285730702036469a860d19f630945f18b61137a35cc2cc858f0b2603ec25f8229003a1be45e881010bae034451a8cf11a06246469f8dbf06fa2e6415e401d81aa00ac0a3813d137a16642c7859301f608a461884bf1ae62d846ec8db1169215fc60e83a50546317406288650ae60e0406c8d350c1a33ec6128be31b7e06fc402823d183a0a8c6128c3b16c224e46ec857f074a031443285730702183467d8be3077e17744dc8ce7149e10ec1be8d3f07ca080463c8d03003a0c3c677423d97a204042eb80d1146a33c41be8d03098906fe06a802b028e26f407d8dbf027a16642c78593045212fc6b98b611bb236c45a4857f183a0e941518c5d018a21942b9838101b234d43068cfb184a2f8c6a584e71a9630741518c25186230ec49c8dd90afe0e9406288650ae60e043068cfb17c60efc2ee8ce7047a293c00d801d0f1228041878bcb14d633bc0df82bc847b15fc60e83a5054621942b98cfb19ce293c4dc8d4b184a30ec06283810c1a31f463c88e9168e0f940618cef1a7e07146a985190479139e5e881010bae034451a85bb072d10ee51a8bcb00420c3a0dfc1bf1a7d08f655e80fc845304c414581d712d60ab4388816502c2260421d82dd131a1ab435384750c42028c247823d045219cc2d8843d00790b7615681d70aee110c5d3821b013e103445d811b0cae08ec09d859081f7051c4de85930b1e16646b980d5005604f46ec8b4918ba036469a84bf0afe30741d282a310ca15cc4db861d184a30cc61d8b47146a2d846d880c5070218344dc83e51a7e03ec40288f5193a030c28c82d1048a0c4c16e822e81f726dc6d88dbf01f50b762958dbf138903ee6a580fb057903f66d982dc81f7110c10d8c6d09a603ec07e4147936603540158147127232dc4db87fb03de1dd433b84671372138e098828b0a0a2954209446792721be460f84298e42176a0a3cc5d183a2d241518c2517c626cc5b08cb7136e30c461d838700562d2406c8d3501aa15fc60e83a50546219462e8573146a33ec4c889bd196e30c44db8d731bb236c406283810c1a26e46738cef1a06080469f8146870f0e1c1634413937a1ba4543816118dd051e6df8147082508065b08c1d19320f943c4820118f1102652a89df17710e1e5358b47015706b405543518dba1ce210dc2ad1415051e40288f5193a030c28c854706a100ae06a89b3137226f4221859d08b213cc190892b117a00ec38484290c022ed427789ef054a0adc172850d0a26159c2ab8b9b091e04a4543802b0436051c2c442c98dd21422121c5fd00421e2429783af0cae0b2404b8a9c81b3102423388d701aa25dc49c838701b204f4145879304661c44383870f177e2a9412140d981b226e2267c9b90aba0ba4641836f0699120e46b89390eea07bc45a867710da2c02121c8fd136d07562e686b2820719d40f787750ec1034662e8c1d104a0b1c0688bf517ee090c0ea810288cf15744b089b8882735cc4de84bf1b62151c241440993722d6c2ce89bc81ab03544dd89bd137e16644df856d0bd10e26018846681ab104c20480d51376266c3c9819885772d244d983891901093620f83f5099d089e1bf859d134105ae60e8b490546309461d89b302d6089c1268a15057505ae60e82a3184a30ec5f185d7189624bc0b542bb8e2e0aea0b5c16b01561e8a267c41f09021edc6258c80882726ec4dc89bd06fe167429943e599f6339c1518c2518762d1c6778d0317c632642be85c514d50e2e4db861d186630745a489b30ea22f641c4c9c30c1624bc1268716858730745f187a3058605aa06ac0d5137e078c4dd89bd0b320e221c3c9bd0b3203644dc437b92760bd219cc98d11ae26f413c8597073620ba16ec2dd05cf0b9c1bd40d5881226e406a40d1858e029c50c8a6301a1) (ReplayFast.packedGroup 6 0xec03d800111c2174c55d80d5078a1b3c05089b70bea000c3858939010226cc00e803b00f600041e28307136e1c2c49c802481031ccc0a281d7055a04c44c0895b017e26e2012c5f5137a15dc56f81450f3e2c8439c8757051604c44c08185031a00944dc803f8dd20bd2000c9b3003a00ec03d800301aa26f40008977010207943bf877d0ba619dc55285411032259417e803e8103035400e899b12fa15e44db870b127226f4040801d0f7a007401d80d5133625f42bc870b0bea24e456f81450e720b0415a87cb0d1d02060eb80fa807f26dc2bb809f08862e045348a3f0c6613a2000c9b71366007401d807b0bea266c3858939137a027c221803f0efe1df42e987610cee000448d85070102079400182b901ae26e2040cb910e6e26b44d7875705fa04440b189b901022054018846a807f035400e89bd0076266c3858939136e00fc22185f503ae03ec4db81d7013e26cc3fb87cb0f7a2c14360868f056a1ce40a28adf1846314201fc5790ae21ab201dc01d01aa26cc0a680e71366035400e899b029a00ec55d8b3902621ddc3f8870b0faa238c49c89bd007e020c2fe8bab03de19dc11a8912810726cc06a801d029a00ec01f8dd9137a151c2218be31692266c55d8b3917a2175c3858981026212fc3bb87f10faa0a746df84751b6233ec60e82a3184a15fc1d2886504a22d8411e85ff0bf60f1420286cf1a9602844ca80e501da30c4134826f04da2b7461d82bb049a020c63c8c7d0f4613ec1c08d3513220edc51a88e913a235cc1ba40e7937a266c3bb88671826235c4be898b130e26e43f8870b1272110c145850504862fcc13782770b3228bc11987c109060904399873b026217fc41f8843031a039c3a9852d08ba1eea121c8bd137108f600e870b133624e44d98abb1672260406a81310eee1fc43ea88e308ea26f43998737028a090c48982350d9e1e7400e870b12721fc439b89b301aa26f42a3899b15762ce44c081310eee1f5414e8913046a0c1c437882b0ac226e4374823c848719dc4dc83070dd2051c63a8b030bbd08f65818408846b1c2c4c0829d15760f141828b1b1372191c3c180bf0dd2051c35b81cb02c2061e4788300807f1c2c4cd893915762ce44c081310eee1fc43ea829d11c626f42ce890502ce0ee42638b1b078a2a94312861f060626e411386e9064210245218bce807726cc0a6801d0eee266c385893901aa00ec332852303de1dd45538761053a04c44c08167030e08f4130403b983a2d241518c251366035400e814d046a30c461d8b61137a12fc6d887770fe2266c385893919f615fc1d2886504a22f8c2a386ad131a36fc6a58243029a00744cd80d50eee26cc4de85470d5a1c2c2ce8271053a1f143ee81311302059c0c3803f047a09ec2ff8939051e00ec4dc427b8eee1fc438589390e661b7c3ce86cf0e0909c64d9801d029a1ddc38580d5137a1674221899b12720a1413885ff007626e2138c9b3003a1c2c0a687f10eee266c3ea86670cd2116406a89bd0a8e24e439987370dbe19dc2248aa51236292c47e85070e420a2c0988ac113ee059c27a8b4d0ce60ccc40e830a8487376454986e703b235cc3c985071372339c5e88d3511960a2c09885d7094e0aec126860d04821ccc39d883d092a1adc68882bd18f2090a130c03f0fa5090e3f78d3e84832a4c41a877713361c2c36f879d0ec21124367423d800221b45258409137100ee22c844310222f2401d88a5117a292c3848bb509de0d04425840d13be2b9211ac9bd0eee1fc44cd870b1272110c04f85470aa233143564201936e075c301414d936e00744cd870b01aa26f40a688d7046a00743e4801d029a03544de899b11ae25dc4db8a3b040108d611a877f0efa2d3c3b04235937a266c38588d7136e24e44be857903ae03ea100c97d0af21fdc15c84390b662d74221809f15be046c09d8a0b12ae166a0a6c9b9029a00744db870b127226f40eb81dd936e15dc07d414f936e075c49c86ad0af203ee4db8443013e03ec62f414d803a1f240a681310a0a02fc00e87f70572082c4de414d803a1fdc15c89b713361c2c49c89bd179205340ee856f08b6132c100814e841726dc0eb857704361e5435d4201941626da0a6c0d5003a04c44cd870b12722f244de80d993361ab42bc870b10221fdc15c89b703ae2c4c06c88691496027c10d86590ce62b0a07dc1450aa21cca06cc9b7013e110c3fb82b903ae0a2c10d8235187a19645ae838f07260b945258caf090e101c0a640d789e626dc22c82410ac9031649c86f90bb900764dc80c501ae04f44d980d501f6265c4cc801d01b2138c4de88d7127225dc36986f90dc219dc192830710de189414584430882290c3078b0316d2152c13e84d50e6e24cc3a1872a83a7027c2a887a10f36171a07dc9b7018a04f465b40d7818a035c07d85f5127224344dc85dd121a059c14585a104f609f40ef873705de1d5c1c440d79372035400e80c50b4226f406c80d709f20f840a3c1df03c21ba463a82f481f703142d08167136e0a2c30b40d79366035c2d081670516185a06bc9b7121a16844cc8997121624e436989b90642059c14589770736165c63b827b07462c8c13e860103be15e451c8a870886290c18286ef09aa174406b8797126619443a185d905fa208c37282d30ba9031600e80d501f6051c46b80c510d2))) (q (ReplayFast.packedGroup 6 0x4001818d004a26f42cc80a30b4626e418b844b1a9637645b0880b19ce2d242bf8c1d03620e941518865119636c462e85730d2a12fc0268c31015636fc67786a506ba06d46538d3509e235cc0618909035a0914054846e814700044de89b9062e112c4dd837f08461062012c0a31372053c07389bb10d214140988939137a1c2c001815104de09d42cc81110ac20b3c4db80250aee03ec10580bf01b1053e00089b3031a028c4de84470006115406b89b704de09d40e2814f08ea2aec39483c50d9e02841af8565007a0bc432b414f936606340008003014626f4385845501ae26dc4dc81c502a21664282813101b2053a088c50504ea09dc5dc40a3897e06346ec8b61000226e44058ce7169215fc60e81b1074a0a8c43288cb184a000c5f18db118ba04f42b98695137a164c2c785991b7e028c5e880e7198626ec69a80d1100a183467784f102222d242bf8c1d074a0a8c4328c5d0ae626e405180e71a6a339c6128b61000626f42c7859317c62f4466180d109e233bc0d888cb0d2a18344dd8805031a36fc2cc813d097e3764000880b1b6208a46b98101101e0df2088c38b099235cc17c40a383b226f44dc823d19ce2d242bf8c1d03620e941518865119631742b98695031a3764001813d000226e44de8317088e16640ec84751b7e2d842c9858f03d2201410f8d350c1a35cc37c893911c2238c58584bf101636c44c682350bb6141c098828b005208a43908111186202ac67784f106fa34fc64c84c90146158435381d50bf61ce43c78736847b26dc15681310a0a02fc10540a3826226e418b8b61183a156424780a30b6a12dc50089e3119a095a11ac6f9127217744228849108219dc31d8641103e1d041a8421f994e26e20f4c001088e26e418b8ca71375076600089bd088e26e418b8b0b000616642c7859319ce2d242bf8c1d03620e941518865119631742b98695031a04f425f8dd916c2202c6128be31b62076440281e9031a24e4001813d137a000422389b9062e2c2c2cc86f914e6245c4248835106e14e44db82ad03ae1c844b581a50eb107a65e881310a0a039c0148cc31a6a0444068860d09e233bc6b981e90716132464c8d3f1b7e0df20f4c505131a23f435685610ef61de45558bb883b326e44dd8001088e0c5c65341c58b26163c4dc83171376108c26741b1874a09420d6cb490afe0e9415188650ae6309461d8b4709e233bc12888cb0d2a18345b089b312120af41228d3f0626326411784c90a562f646e888cd17b606b450083d70a310636001859d137903f667789d11a06146464c8c9501f905ae388870b12d5058e0d68c7c82b3117c10f414d836211cc40082bc815702ac4db4047829a011c180400380060cac000414d81fe2d12040cb5d10d22b3a001c6830006151c4de400382d605640008003010226cc4c68869029a058a0b5c9bb01ce26e20b1c163137104462508561022105660408001137a111c00189b9082a0c5c58580290ee60a2c09889bd131a104c3748a870726266c3bb83991606303c3538be4829b266c59c8abb18a903f647a8abd018603f2040c001137a26dc4dc81d714fe1ba43b983930101051e5b58cbb10e215845268a2a822307844ef88e50911039e2ae896081530fa40a689ba814f14140a3404d88960bec56682ad013e0e4c054403b88960bec4db81d70aee2b34156809f072601342684003937a000c4df854f072207a2001c001007600044d98111136e000c0f787fb0aa6119c0008111136e000c3fd89b303de154c05389bd087e1c2c332877710ae26044a78b1b13721e0c3748c870ee5029e27189b8807726ec20d89b8800704444db80011366000c4dc80d702c5000e08889bd0a8e12fc6ec8003169215fc60e83a5054621941288111136e30c45b0808309f60004673869501aa33bc352835d137a151c25f8a3d1bb22f8c4cd89811b7e00ec69a8ce71ae6352c6d88b49136613c40da837513a205340ac8bd116c235cc6a58db1059611cc15e83751a6a34fc4e88a11182a2b442d28cf101cd000e62e8dbf17c62d245e885d70afe30741d282a310ca09444db8c3116c2020c27d8c25187635cc0008a3d1b62029c46c822d19e21a941ae80e70005058e014841281af266c3bb81d881ab30745b08c3117c62d245e885d701aa0a8c6128c3b136e26cc3d180d70f6e06b4161414d84062d54574403b80761332001c3cb000505064cd84550a4d04462bb89bd0a8e00044d98acf055a027c5ae8393015232dc21f809f0aa2075c49c870b133619943fb8bab190a03ec3d081ef11aa205c37d8553198e04c411a40a98aee0bec21f8a0b015201341af86730b1a23940a084b481cf326467384c8800300044df80e70b3226f2073c0010d05035e60e8bd117c62d242eb82bb0546309461d87a307ea05aa06acc8114c60aea055cc1d16920a8c6128c3118762f8c1c389b2810730745a482a3184a30ec2bf83a510ca26cc20f848101562332040c28b195d01ee4db82b90fee110c04f8c4280eb107c386848080770eb45d8402583ca1f240ee401d936e10342bb86e905ea1a7c03a86088007352c0e282cb06e900064d9801d007601ec06a80010e1624e42fa87f10e661b7c55280c505161cdc3ab800301ce04c44c0818d02ce09cc11e813105161ddc4cd8a4b0482028c4dc8c5508b60e7a000c9b3003a) (q (ReplayFast.packedGroup 6 0x2e9406a831d064612bc40887110346108c24286a91242264c45e86eb130e262c4d987fb0d6205244dc8323063a26ec21184430136033c17a8121026a0ba4472811f097a2b6c13184ad0b7215545648b0d078e055419b81c708ae18f20a4c2db05ee231434e87ab0b9e181c3f0872d0869013e5b0804f062a137c2588cef02f2340c0a4833f0b7632641ac818717c502b64dc89bd0aee26ec04f8a3f05fa1414174893908460dfc3c9855110a603541918a29059202b45dd80710f5106a64dd80e71371068e4dd8329006e064a0d0c9bb1372089c4de40b3936e04ec059847d04610656390879683271bc4145837a831b26ec3ef89b882df1414326416d936e00040eb8b62824b1674338406b937226f4020800703ee304c22188bd04ea2fcc133858f0b261f0451785070cf2049404a8363119e01ac3fe8ab4824b09dc1f883328087056c5fd812505ea010c11540ab99f61302029c02502da0bbc0b780248097029c055400d93721ba422188e308ea0acc4d981f70972044400683050646012c0b7871b00a62a944e98ad90ce627fc31c8343079210620c5c193136d061e4018c0b01220eba0bec99b04c905366a5814c82f3352c1f489d082af26fc0ab882e829312fc0a44137936e110c156821b0f2a136a043c137010d055e545882a82a71abc1b68610829314642948abf062204f41734147937a10fc5f341418b3a2f4a07ec28b1a960a0c152814106fe0f9c07e850709fa331c140886f13fd050669a84f113a20fdc08c84fd066504561568bbd00fa2c0a089c87909bd040e5e582f881cb1094149835481b719ec17f40a996920a8c4d9887919162dd45b98b0f0d7e312a046cc3b133900f604c808d007a2f12043c12b128d01661fa80a8800f000c4df81e3000626fc4de8599000626fc2a781ab0a79000e06d80031372021c4de899b10061ba42a380591366000c4dc8007137a036c197814080b3302c053809102621414145815b193e2fec2518c7b052e15842ab855b0ce60c0417a840d05ca0bcc05f8a9700b2050c15588c7013a32e202cc1bb02b626dc02c829f0956065446e85930c7a0fac4b94091851604c425186e9014e103404882f481b7000c06d81e1051632d206dc9b9000626f4401818a819314145ac40879376039c4dc405390062abc54d8aca808b141400a82df08c6081c18f4007800607dc00380031372051c07389bb137a19e4472845f08b2266c526845b08ea04c43bb86ad0af226344c3898b0136110c206811b07a6129402289b3137626f4221840d07b627940a9811b0206266c38082b30dce2dbc2c88925123e1c840ab825b0c62094c12c8113022a100c1ff88b3138e1fa43f14007937214140018131137a19e40648007008b1ba46058bfb1006029c0c34007828e000c4dc89b30ebe26ec4cd89bd0292200c15985470dd207dc3bb80db0d5a15e44c6817d000e0c941918a9b14e6026c49e8a230b21001e15989bd1006151c0fb87770dd2036c3568579131a05f42828045137a200c0a4854703ee05e43bb87010dce1ab4492891f0af226344c582eb0dd2200c1f184430566014c13a85930b1e001c025871b14922b6407283410ce60f4420c40078886103417a88f1083207e404d8437010e0f6c2c886c7027226a40034045940a0114339417d8886040443f8ad881b726f422187010fba2aec3ea817d060e036c367417d88860f140d083050bfe118417a417982de09dc1764053950e172c1a0871a808b0114029833c828f26e400182b30516056c4de828303be07840c541118dd2110c40182b313be23c417a8111185e06a40a34111850607e45928673022105462a484230839053e09481df10b5051e0f08015001a200c1598443164a30bc0fc88f10ce6044418d81a30b71044610882130915040e04a8afb13c9040622187b481fb1574229849081b3152410740d7946a03f2011c0230e92206a06ac42302f102a650a81f2800b30745b0833b184a30ec5a480a9168e1a34002825f1402182a055c28b196902a619d8c25169226cc61d8b470d1a080c24d4025827a230a00ec447041d000e001801d137e16644de401d804a26e40018001136626f4282801d18ea02a44db80d11372039c4d98003004a00044de801d015226dc0eb850518ea26ec0988869015503460418013059102ae2828317087e0b241c98883013a10645048087085a051a054c0e713760a2c28281310b3a166409e89390ff61dd40f786e9037e1c443878409154a2f5200ec9b30006000401289b9027a26f42ce81410bf2039c4dd86f9014626dc0eb8505062e24e42fe802912d60ab40be816106960b240ee8759003a103444186970d3206944f180870e3e1a4a051c9390bfa1b0c55289390205020e21f86e9039d013621889e280770d1c0eb81d0804b028c09880030002063401289bd0b4626e46a58dd916c2339c5a4857f183a06c41d282a310ca232c6d885930b1e166414580a904ee2c3408c84bf007601340738c3101aa34d46df8d73010608b430684f1036a0e32054c0010006063401289bd0b32163c2c985a316c22f8c0518bd1198626e46a58dd91016339c5a4857f183a06c41d282a310ca232c6128db118ba03442b98cef045a1a941ae84bf009a039c0808d35099213c464c8d3f1b7e35cc15e40a3936600040c68025137a028c06b803a8147) (ReplayFast.packedGroup 6 0x2dac1f682eb164d01b6036845305060ae4040830703de0bd408f8145015e1cd404a84d701d902064708939078a17ec3cb8b6516ce0514180811f11e101b60b087c7160501464dc8005026226fc282804f00d602fc47188e108ea00345e88b4900962f8c2eb80e71a6a31d4145893918ba000c3b484bf1b6237640218d4b1b7e2d74437894d114a2a946b983530cee163c2c98cc70102013c49c89bf008621bc03588e30cee331c4dc88a50b26163c47083531ae62a944a68b5d08ea00345e88b49000a012c5f185d701ce34d40538131051615fc154866b0886317400187690a0a1ba44bd84bf1b6237646a58dbf05f601444d180d30f6615cc0368b610152137c116860d19ce13c40da80c312120914189822f0a5637445ed851913a203f408c8b03030a07e410b8be4810302044dc80a702620a2c22185050ff6316c60f806d028a1adc2bb809f055a0eaa040cb61015200dc03dcbed05b900de5a4857f17a20aa433587f504a215cc27d83810c1a33ec4dc89b31862137c51a82cb057a030c69f89090b760914189822f0a5637445ed851913a2357c08c8177030a0d6401b816280db26e44d987fb0d9a198c31b8b1b009101ae0068bd1169226e4002804b17c6175c4df89b3009e141463a857f055219ac128844318ba000c3b486e9008625ec25f8db11bb236fc47e853b174a35cc437886d114a2c041a9858f0b2620dc33b8ce701460c2427f8b6105ea0b74054809b0e7a30c43d984df07b6046c17d8573045a02ac677817719f6293c0a68d030f7203ac64c400d936626fc0278043000a000c03684b916c201ac67d847519ce1be449c8c5d0ed226e428286e912f612fc6d88dd91a962d242bf80e7051604c469a808111c6000c3b4897b001a01ea040c82b010226fc0278043000a000c036876912f60032040c2a3018a0204335830704a22c0c27f8bbf12aa15cc1c0860d1ae6020c4ef82f50506300c15c8af50c9e14bc3ff811301ad020e01884d503221d243cb406b937e013c0218005000601b43b489b912f601ac01489bf11c611d437c89390dd20a2c4ef811100f620ac040830716060bd4141811f0572051421985c70e422124489408191c61be449c83c50cee17ec0ca8cc680f71be449c886f154a19dc2fd8cc70e42306439c406d8df226fc4bd88fd093221bc3b040518a0a029c63a805080d710fc4dc8317008626cc4df81ef000a000c3b4897b0c5a1be4035847511c2238c1e286cd060a17842fb867b134a0b844818437117e230420c8b5d027e20ac3cb87470b9d01ae4d989bf03de25ec47e853b093221b420c82ff0d9a10dc2f089a480a332ac04140498a0a0a2c09889530a16061460f8161012214b2002c9bd0086013c00289bf12ee235c4cd8a93106e20d4270883710de266c41a85d3017624e44bb88d7152e1c2c4dc806b117a09d4024807b01f5012641a88370fe21a8c2a98000800b110c4dc8005027a1dcc1c9838f16060144002813d009201b44dc89bf000a04f445289b30886226c021862d12ee1dcc1c7839316063134066828b18de2b5413e83231486152c05389390df21f9436c85dd15ea18a2036c0cd000101464b589b6809326e42218773071e0e4c581802916d100164df804f1272235c0218977137203740808c5d137e013c49c8ce7169215fc46b80dd17a20aa4335825109fe35cc221804312ee37646df89b910160bec18b80290fbe34d407a88b50a7621b40408c3112aa033c43783530ae61b9c3b086950ef21af4365860d174a00140e488e700da33bc6e686a5029a326426488d900a2147c60580488203048445a853b019e21bc43688a506a6163c2c987610ef21af43658ba5000204cc08083f118f504864db809f02da04564db82ad013e15dc221896b03ae059424984d1041a07e2067c9bf116a21b44dc89b303de0d4c06740f5888626dc04f82ad175a20b206ac50518ea0b22067c7fb11ae24e42fe80b30ec21b7c3ba81310e7e06f463d40ad862e02b2059c9390df21b4c33b86e2815b185c0b28161028d013e4de804f008626fc4dc89b30b3a0c842288a43015a02cc4db809f055a05b45d685eb044613cc22c84ef02ea2a1a059c9b9064216744df8451016626e419089b30b3a290c4df8451088617ac3b9870908b22ed2059c007000222d44cd8a46815b26e4190859d076a0e4c27c802908da1452027c9b9137a16745ad4043937226ec021813d137a108c2664043831a013c0008007137626fc4dc86f1008626ec4dc82271379010e49c88d7137a0374221842306fe15d460580d507ce0c0418e8042809f06344dd89bf137226cc0d08939009e1f6c3fc870b015a1c2c4df80f5019e06641a2829b02f902b63c9810b031e125c4db85070aee027c15680b3176626f2027c04f088626f2027c9b9137e26ec0c6804f019e02b44db40cf936e027c1568bad0aee24e446b89bd0886108c51f80d50f26154417e84af14522a6c42980b1118e0ca41d48070809f06a462e89bb137226f422180d5063a04540c681a1127226fc6738b490afe235c06e8bd1055219ac12884ff0dd6261c4c589bb137226f4211876912f205c42218485132626cc35489210eaa2e9452d83e715a235cc6ec8cfb07d234dc6a58dbf18621ecc2b98381149e1834474804f137626fc0d0818d137a110c3b4897911ae05c44dc893901ba)))) (q (q (ReplayFast.packedGroup 6 0x266c3fc870b004226ec43480310c5a25ec2d683dd076632c463489b70af6262455d82ad0faa1fac4de8505026202fc02289bd055a26e44d98415088e2c1c21b80470b15011649c803d0c460284448889d113232ec2748b6b117e230417589cb0c960104192832105ae1752020c34f0782160c4318301109e03fc077403d927226244dd8869137226cc1e286770bf62c6c5bc802919760204460832105a900a6444888b109900864dc83cd1379000e4dc8021000600a40298000805326fc010813d000a26e44d98a8d137a00f45e981eb1452079402089bb10d218b44bd80291065010654a87d6807b00144de8021027a26e44db8b2b1376108c26640298886224c3074003800626dc01089b9137a04f414580ac800700144df8029007a2cac001403d937226f418b8029137e25dc0028869131a008409e8b23189a05940b08146805326e43ef89ba804326f40108029000201044df8007000a21a445a878d136d00a64dc8041137e0084003800510d222d44db8b4f02d600a40208007000a26fc46b86e7137e21a412389b311261192014c96b02c200a422380d8806326fc4bd8769041100860208005165630cc4db89bf10d201b44bd89b30c5a201462e89b9169215fc282807100f611d46b9893919ce01146ec803d1a6a01bc183844f0ee22d845918021000a010459589b90cf20122010cbe3054603843798573004226e428289bf008225ec4d9862d000a21a4191803111260202010c50900420c7416f864b009d0206522886080df00f469a8041136618b44df897b00da001459589b700e201ec49c80451bb2339c4348d7308ea26e42828c33100a31745a4857f078a0c140418b6100de00144df804100f60f141828b2b009226e2037cbe3054603843798573010200861c0860d19f6293c4db82ad097e36c46df8cef1a0615dc50586e9059231b4463810313d201bc01087950601020e01e8005137e010443489b312f601c449c807b078a2de418288e106a616b433b862d165626dc23a89b90a0a1b346168b1b05fa15dc221809f0592231c1c9888f0f4e0f7c4308b6b014a0bac42c403d808226cc4df8005165601ec23a8083089e26e4028803c810701b44dc807b08ea05bc02089bf000a2cac4db807110d216b44708677078a0d4c182803d12722de418289b905d2108c28289b30d9a30b458d82fd10760624362808f0a1101461918a94807b01b44dc89b7008205bc156850507c628a422182c9118e0e141d8803c808b11d44dc8505000a26fc43489b30b3a0c841cd814100a2059c5da867d120a011459182eb13d210c4274803104562224445835b069101ee0208005165626dc4df88690b5a25ec21c8a6d073605ac3b04071937200140208b2b137e21a44bd89b30c5a01c2027c07b16920efc50287ad0976013a040c07b169226cc39483bf0f5a29ac5ba8b0f140219bc33985eb140901ee5e885d701520232038c9b7003a00a418b809f05920e4c5048b6b13b501b600289bf008221a42d6893711ae1dc433b839b0bde2c02020c041137901ae22780da80a31414211859d06420afc33e874d02ce0c9c07282870c2e05440c0843d0c55007616c802913fa0072020c0411376039c4dc404f966e29aa025c50505d2108c0388b6d16f220a454d40498dd2062a021c9bf131a07f40068939137e1da44c681fd087221cc43a83530ec22f2436581330385010602082ad008626ec4dc85a70f1a05940b08001088e0362020c9b7000a26fc02180411372012c4df898d0516235c4dd8423062e111c0148b0b11fa055c2b081e5009e163c2c9841901b2088402481e6809f05440b08c4c8097000413c80cc80930e841a64043937e00140208b170ed226dc3b7877111ae05ac3b040419372089c4dd40378be2054a006cb5d151d00164de89b3137e001400180370ff2010c098800d136e15dc4dc8505055a010463480bf041501064db809f08862d74452811b04ea04da01bc005001a26fc0018114801b26e400286e9137e010c001897b13661da4006899b0e1604c402087db0ff21fc447786670cd22aec2218cb3154a14ec5d288a50612126436f827704ea09bc13384a3161a0bd4219809b03f2072c4678590801b26fc00280030ed226e4374804312f6003409e88a5117a2c8c1c98b03006e141463a8c6e806f26e428281310df204f445e8393160624e41458053010631ba006c00d17a226fc4d9804f18ba0014001876913721414374804312f618b425f8db11bb2352c6df8b4901ce0a2c0258131014e34d45f185d700d602fc028882b13fe01b4024830703de035456a8b610b1e164c0548d73006d01264df8043009e00144d980030c5a25ec00689b901ce01ac0288769105627fc0368cfb0262141405f88e311c211d45e88b4900962f8c2eb8d3518ea0a2c2bf82a90cd6094449c8c5d097e36c46ec8dbf078a0d4c33b85fb198e1e5c35b8ce709fe01ec098828b137214144d987fb0d9a198c58d804919221bb203dcb6101521fd42b983810c1a35cc03d8b490afe0aa433587f50ae6293c4dc8c3109be33bc0a68d030b7632644ea85c50cc20d62036c9b90262141405f88e1136631d4053804b051624e422186e905f601b44dc831705f6141463a80a702620a2c22186e913661c445c1835306660a0c2c78593060e037c17a811f015e025465183d509d2) (q (ReplayFast.packedGroup 6 0x11e0c1832d055a001c282896f06ca00a44f4850906d204ec04c8b1f138208e2015c577137a000c21f82fb137200e4215831712de0da428280090b3226fc03b897b0522022451680810b26163c61c8bdd03ca224c068816514ba0a0c1ab82a1110a0fbc0238028803326e401c842b062e25bc1b4850506ca001c4db8291065a0ab4284809b167a02c44e0802900e6032a001c9bd137210ac03b80090b3226fc2ce813d003224e4015844300062d74437886d090a05fc1a98b0106460c741e285fb00aa089404d8a60800726f40048599137e1da44dc897b027a23f42d688b51056001c02b89bd001216644df88e108ea006449c8291085600e42ce813d0df2018c1838b031716273c026874900061e5c26a82f506c2053c15c8c4480c71be449c85870cee17ec0ca85da80af015c18389b918360f1418282f5081a026c5304057937226f400382911606150a02ac5db00e21c845378738805726f44db802b1372001c14886810a85012e4dc8505137a001c01c8291085600242cc89bf044a1424581811d060a23e435a402b936e24e44dc803900ee26f4215850500560a4403b89b9137a00242cc89bf0b3a04f400c85fd00aa015c3b6876f0095015e4db8577001204f44de859d0b3226fc49c86f9052210ac01c808912f6015c47186d1122e16bc39381450f020ab45c94057954a0c1444082c880ab01dc02a80190bfa26f44db8009027a16742cc89bf0aee001c4dc8505052216b4028804b1872110c03d809f00ae01941838b0312d5015e4dc803908560f0c18c8581081e046a015c02b18da110c03d809f0aa216041728bfd192e0dcc4284055803217f4004813d137226f42cc89bf0a0a0a442158039011225ec2ce886900de16b4028804b1056227c4498c2d064a0202025c9390df226dc0f2877100fa19dc18285db00e20b2439082b900960694141402b937a110c00c8009027a16742cc89bf127200ac4bd89b90b26163c2bb8c6d04360ab404f80631682041c07b80830ed203140e986ad0f6211d44718b5d154a022c162817f02360c142828479027628a402a823b00ae02dc12584010b7a0ffa041c9bd08860ab4031809f18da15dc4dc842b00f62eb42c8858106462a7c179874e80fb1dbc3b883c50ec101ee04f82ad0aee04ec0914077937626e407389bd13761e4c4dc8039127200242cc89bf0b3a04f446b802b04661aa41f187110a0e0c8c18e8192804b127c5e5802480e31be4214873680df28b44de80090b3226fc4dc82e90df200e4148842b0b3a04f449c85fd0a0a00ac1f98c971022125c42888e111c6193403580c080db26e43e880288013002431a89b8805326e42158039062e301a004ca3b137e00a44cd870b001224e414889bd137210ac01c805300da26fc4cd8a71033101b6036810b092e2b4c026406d917226e2014c9bd137210ac2e580e906460c741c9840d03be130a004c9b703ae002401489bd136e001c036844317420e4c2bb89cc80db006449689b7127232140a282ad0eb100a64de89b7000e22042614009937226f449689b705222a0c4c0882700da00e44de842b02ce26fc00c8009133626dc156893905220c1c0828099137625ec434808907660f74659857909ca2de441b85fb0ac602c40d280290e660b3430d885f05aa0bac46080c080db001c5d04041893e0102029c3250d42172a028c9bf0eda266c4c188fb18d1013e2ce87091289009606189d1004901361bc8215073d009628c8dbf097e0092025c09d0e2501263a2865e808f025c550400b874e002a011c12f003e006c3398022808b200c01f403193a200c2020c0c30081010e0fa82368063030c28c802597b60b44012803108d101064e889090a3200945ed8031070500f649c8b94800326f42a380008047006c00f8022806f179401b403b8a360abc222400f802e058400740319ba2105a012cdd9048900864cd8024803b1fc407c400d83d632aa003c0bd1371001627d838080071f6c55d8264800326fc001899b137a26fc0028001137621a400e8007126e25dc00182cf136e235c3bf877d0e162d3c3b040018006003438589b9137e007400388d7102200143e08199145e20d441b85050ba610e42b0897711da0004365890e800326dc03e89b90846001c145869103ae00ec000814302b6263c4b1858f0b2602e4010825d0a6a0dbc4f940218846302c14581d7131e02e42c7859305c6052c1dd8a9b07f63232006c0050042000c00e80011372001c018800d140500c60af859d12e9008609289b8803b26f40028003004200744df813d13760f742bc803110d22cfc1d985ad04ea09bc01e89b30fb61fe423a89b7137625ec3168869160e024c4dc8531062e26cc55d850502620dc405f82eb009a0c0201ec93913661f6c3b68abb0e161f543f587f908ea15e44db89bb12f618b443489b90a0a32ac098803d017e0c1c3118a9b0142224444c889d016232ec2748b6b117e230417580410b7d00764de89b9000a000c50b8021137e010c4db813d0a0a007449c804508ea09d4655804b008e0ba454d808f0219011e4dc83e2808b285c282842305d21c2c4df876d102210e42a6897b03862eec2388051024e23942a4855f00ee27ec1de401d9372010c00e89b6808700144df8021027a26cc00187db137205f455d8042804326cc00187db137e1db400289b9142e) (ReplayFast.packedGroup 6 0x23a023c06d008d02d603684e0816701b445a40b180da23f2045c06d0115020e0368082815f01b4591408180da0202054c06d15f901de0368076811b01b42db407580da01d2043c06d165101ce036807280f701b459d4071905e01b62a389bc808708744d94033937a01b400082990262010c23a80330ce601c4288851d130226e4057848f007210ac03c85570ab629940654071808601b4019867308ea16e4021806d006619cc23a8139060203244dc4033800200cc0218071015226f403680011372260421580af060e256457e8677033d010e0988001053202a40218c1113721c04373850702b62bda021c00100da26f460880a90e021b9c28380af00f226e401c81310532029c3398043010e02344db800f0d59010e4de8001182202a44dc842b0e021b9c283806d0ce60c0456282e50ac2325c03d8043127a26dc2bb8143022d02be4dc8039000e04c414c815d13da2be4339830116b2117c02e409980020a3403589b880db01b4000809903ca02ba04cc0a7016226dc00789bd000226e421580990ac2011459140b1813a0002057c96d0b6e2a044db40998002026414c807f137200e409882190195002660b83af001102b609e827e815726f450f8c368153000455189b8814f26ec053837f1379029e000810f137101ee4898233092e19fa01ec70b007901ae03589b280cf019c000402d800600b201bc07b006d017e608805e809b163c02640a5801e3152051c28d116d0276001880c8033307400c409b955a1b22001c003000102660018000812f02fc4df4045808a26fa02cc059137d014602889be80c7018c4df400f801e26fa01bc037137d02562f189be812702cc4df4021804226fa048c169137d023e0e689be811b1a2c4df408b969a26fa044ca93137d020e26e89be810317344df407d91c226fa03dca8d137d01de3bc89be80eb1dec4df407391ae26fa038c8e3137d01864de840d00c101be2ae82e902f606ca036c547137901ae21580c680cf03c407985b480cb2cc44df405f937e235c023405b80b6017c065404580da21bc03283c5060a00044de89b9008a0784034406590de28ec0328067027a01bc4368a8500d620dc580406f80da26dc0eb899e80db26f4033813d00ca0004437886d16ba0d4c03689b900de00044de8939060a20dc2fd86e905ea00a40068055136d01be1e2881102fd01ae007806a80db26f400081e100d101ae2e6883080d301e40fc406793722292032c00116ba0cd457189b880c704f44cd8b56809704c414589b90946012c00389de80bb26e421582f5153600bc08e4051801e014202cc777001e20aa02bc28d063501462e6882a809b10bc14a404b9372000c1468c1b0a861ebc0b2800705e900664f58018808f26fc00786fa808726fc0078c40806302d4602402d93be2b9c17a4029851a2c0c2a1400997960022007c9bd000200a4007804314ba00b42bc803113720004001813102b60a3452f89cf085606ec0db819d032e069c180807f0196086408484d90b95010e02189bd0dd226e2021c9bd0002000c4ef800f10060bd43d785790052056c15880430a0a26e2021c04308ee0fca021c0010c8a252c4e789b8806300040ad81b9139e26e2014c001001e200c4de89b91536010a00ec9bd085606ba007c001137a26e414686e9008e00c4000893900521be402586f9006226e44de86e9127200040218b03001e1354472400f80020a3401c842b1716141458189cf09aa1d244ef82f5001e300c0a288130e760c941ca801c80971e5c02a872100a604f437340478a862c0c021c1e100f20e4c1274031800204c44dc8505007226f4374842b12720a3453d84751292253446b80bf00861be4023894d129211d44dc89bd0dd2000449c802914f61be401b804b060e070458189cf0e921e5c26a803106c2003c15c8a3680971be447189390cee0f1402a82890ded011e1fe886b07862ddc58189cf0e9201743cb839f060217ec26a81fb10ba00c2021c001026226e428289bd0dd20a342a180a7183622dc581840d00f2093a01bcabb167100c600189df0a4900a600088b91371006660e841f00b201d2004c49f0061000e4de80090b3226fc4dc842b00ee25ec14880390112000c18b802b00322cac3b482fb087e27fc5168505010200dc4de89b900060c5c0048599137e10ac03b802b027a006401c896f06d625ec3b489ff05f623f423a80290ce612a45038357026a297420689a2806f0fe41ea806900ce032a015cb5d134500664dc829100321be43888542803326dc0018009137a00ac00c8183065a001c4f48036803300ac4db89b9137a000c18b8039052201dc215850512de0fcc00c80d105f615dc2518a5d08fe11ec1ab84b280330a444de89b9085600e40448a2d001216644df83170a0a25bc1b3836912f602044db85930b1e22b400c804b03da00dc0398248803326f40048599137e25ec4db85930b1e30e45ee857703ca006201bc9b9007210ac18b896f0a0a26dc14885930b1e00a401b812d0ad2326c0c24037936e14c409d8ac904d6010a015c9b7137226f40018317007210ac00485930b1e011c4db8077001204f44de85990b5a26e40018317052210ac01c8089137e25ec0288a2d0a0a25bc04083f305d62ebc17d843f0aee00ac23a88e10f4e00a403683f9012e1f9401b86871542161403588ff0335))) (q (ReplayFast.packedGroup 5 0x545aa8c31183a00845f183a707b226dc062803518ba15cc15383cf002604f4071838119f60c3432786f9127200b40368ce71b7e293c00d8001085604f400e80690b96009c031401b8002005425e801b003e134c0978db11ae604f405c828d136e003c2ac85610aba155c0578d3503ca01dc03a808100c602b433b8083054a0adc246837701162f2c4108d4b0081004e37c8015017226dc05989b9009a26dc41b8021127217ec37c805513720c1401a801301790136026847500fa01442b08558809b24e405c89b7001e01c40588bc900ee01d42b0876108b22e6a01ac015017226dc02f80b7014a016423a8561025e12f424589b88043005405c89b7004202cc0978035014a016423a8561097a122c4dc4035800200544db80b9004202cc097800f02b6015c0f2808f015e158425e848b13710086000813d016e00842268aaf005226e2016c0010ab614040264029800226f41c7831d17d1005600a80b7027a26e400089bd088602ac45e8069071e2b5200ac0bb00521be401789bd00c202ec01486f9136e24e400a88370bf6015200ac0bb136e029c0308029002a1be449c800f010229dc01689b7001e02e40408065060e01442b080a7002a26e405985ff0bfa141401a402d805a23fc02a402d800202ec4db80b9005226e437480510ac2003c0408065060e00b42158095064a260401c8b031026273a017c1ff03e201f43b0402d800210ac146807f171600bc01640358002110c12a80a7136e003c53b84750dd2019c2da833d0c2a03b401a826b01421e940a2814f08410056000801500c202ec01486f9136e24e40298a73015217ec02a4015800202ec01489b701720704028856100a60254283809b000226dc05380b90166003c03a807108ea26e403386e9060e0a344ef80150252025c035803715a9026e0008443137210ac19185c2805326f400089b7017204c414689b9000e012c2828039085600a42b08b8b00f202c404b868880c301844dc40158002110c206809b002a102a030c001137a1d9c4018001137a10ac030831d013502f6374809a8177000445c89b8813700044ef806905e9005e000859d08860a3c20687cd0822277c10240138002004c00b81df0135009625f8dbf0a5e193c5e58025027a010205cc0a7008901b65388000806701b4019400980da0022044c06d011102de0368c1080fb01b403e409780da025a022c06d00890166036805880a301b4028406580da019202fc06d00bd018e0368062801f01b4007403780da00da02ac06d00aa26fa04ac06d012900960368024808301b4020409380da024a010c06d004102460368090814b01b4052408f80da) (q (ReplayFast.packedGroup 4 0x2c1d380b71a9636c40eb809d000a004c013870b127200f42fe87f7175601240118009005226e2004c0010036029c6b980071a9636c44dc8ce70042004452786951a6a0092002cb610436027c156839d10ca00140078ce70042293c69a8009047e2f1a007c9bd0002004c2ce8014800f001c0538003137a009c0098001016e260409881d7051a021c007808d014a0e6435388a7091e12ec2c0804b004e26f401b8098800f004c01389bd000200ac019870b1272260400681d711020ab43ac8145190a082c003805c8057004c4de8b4e802b0054631402991720002013c013137a00044408ab7000e2c0a010c013000626f4000828d03ae02145cb8881084e26e40378a9b00b6076a00fc61d002500760018c1c803733ec0098001137a15dc17d8003051a075c04e803b13720dac21583170c6a00b40158673027a006c00b8a9f0a620da41b3812f02762c1c453861908ea158405882008037056400940178002004c440803e802b26f40b98175002d004e05389bd002a004c000800302560a344dc80071836128c01c850505ea277c0c280790061004e4dc8001002604f401089b7006a1be449c802900360c1441b85fb16220154000842b0642013a00dc0010856004c05c89b7001e006c03d80af03ca01d4031809309da013a00dc0010006) (ReplayFast.packedGroup 3 0xc005800713720c9441b800516ba0002003c009000e00ba001c00700060224013400580060024002400b8e16009a004c0b7004d00060bf8000800b001405a8026800701cc0014007805226e2002c00300f6029a001c027000600cc4de801300021d94001c0031302004c00089bd0262003405180171371000e00980270aee1c2c49c8005000632142fe814517561c7400980a7004e02dc0eb804518be024402340038006007c00e80a7004e0efc5f183a7016e2d841ce88650032107c02189b1008a30cc01b8046800b00044de801d004e006c6b98013000e15dc25f8dbf17c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840040090000000800000000000000000a0008000000820200084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840040090000000800000000000000000a0008000000820200084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840040090000000800000000000000000a0008000000820200084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 45, 53, 59, 87, 101, 103, 175, 204, 207, 218, 230, 235] 0x840040090000000800000000000000000a0008000000820200084000000 hsat ?_ (by rfl)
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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

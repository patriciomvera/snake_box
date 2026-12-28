import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3b472865)) (.fork (leaf 0x1da1b42682d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc4581300)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2d44a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xfbdf025c)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4768e9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xe619431843) (leaf 0x111e1c268)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x123816)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1622b41882d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x107607262)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13623445883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12a8a4)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x11a804)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11ee36270)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d239c728a9)) (.fork (leaf 0xee1d439833) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcbd9031e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x114197) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x101dfc260)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe65c5250)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c668cb)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11762726c)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ea1d432855) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12589a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x20238440861)) (.fork (leaf 0x14227c4c821) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x10ce12422)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x85)) (.fork (leaf 0x10d18f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf3de0258)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x126645274)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x10c16f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xc7d8830e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x15222414809)) (.fork (leaf 0x16e27c4b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe35bf37c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac578ab)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x114621440)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21d439865) (leaf 0x141852))) (.fork (.fork (leaf 0xd212423809) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xda19426845)) (.fork (leaf 0x17e27c4b81f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x109e0c416)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x149862))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12b8a6)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb7d68236)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x122e3e272)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c54869)) (.fork (leaf 0xf61dc39863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x122814)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf616c1d81b)) (.fork (leaf 0x17627c4d893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x103e003fe)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18628c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x129822)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de3ac738e3)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdd5b324a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1348b8)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x6704e)) (.fork (leaf 0x1a224446889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf7de825a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc0d7a2f2)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12a64d276)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c718a7)) (.fork (leaf 0xde1ac2782f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc658523e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x14620c11803)) (.fork (leaf 0x10e195) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfcdf23e2)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3cc59873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1622bc568ab)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11361f26a)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd55a3246)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xf61cc1d833)) (.fork (leaf 0x13e26c4b81f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x108e0a264)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x112a23)) (.fork (leaf 0x19623c45883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee5d5254)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb5d64234)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1398c2)) (leaf 0x1141df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xcdd94242)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722644a889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x102dfe3fa)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14622c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe75c7250)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6b8d3)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x118e2a26c)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x10e1ed)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdc5b124a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023c440871)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10de14426)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x4f01e)) (.fork (leaf 0x14224447889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf5de4258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11d88a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x128649276)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021c437831) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc9d8c240)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e27c4b817) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xffdf83ee)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf61ac2d83b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe45c1380)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x115623444)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xea1cc32855) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd8daa248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xde1ac2784b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x2023fc60881)) (.fork (leaf 0x15e27c4888f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf1ddc256)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x124e42274)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1e61ec39863) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x620bc1682b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x105e04262)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15226444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea5cd252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x138840)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021e434859) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x2b5))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x110e1a268)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2102202402803004)) (.fork (leaf 0x13625c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12e8ac)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12c651278)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc2782f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x11f80e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfc5f13e0)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12781e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x63e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13583a)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd45a1246)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4781f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x132834)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x148860))) (.fork (.fork (leaf 0xae15429843) (leaf 0xed5d3254)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb4d62234)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11fe38270)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61d439863) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x121892)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722644b889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1025fd3f8)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2022043c841) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe6dc6250)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba36c6a8d3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21dc39837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdbdb024a)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844f821) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10d613424)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x87)) (.fork (leaf 0x11318f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf4de2258)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbdd742e6)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x13b846)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021c437869) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x120810)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61cc3583b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe3dc037e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x17a2ec5a8b3)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x114e22442)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1d439865) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xbe15c27847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10a60d418)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2444788b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf0dda256)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb8d6a236)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x13a844)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1e61dc39863) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd0d9a244)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xda19416825)) (.fork (leaf 0x17627c4d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1318b2)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15224444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe95cb252)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11be3026e)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021e43b839) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12689c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea3545a895)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x110619268)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x73066)) (.fork (leaf 0x1a22c448889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf8dea25a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11e80c)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13c8c8)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc758723e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfe5f525e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e638c59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac568ab)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xda19431845) (leaf 0x113e2043e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd5da4346)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x20230440841)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10960b414)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10ea1b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeedd63aa)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb6d66234)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x121e3c272)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 17 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23a473869)) (.fork (leaf 0xea1cc29833) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca12422843) (leaf 0xced96242)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b22e44c889) (leaf 0x150870))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1035ff3fc)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe7dc8250)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c728e3)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdcdb224a)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x10e615428)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x5d03a)) (.fork (leaf 0x1a224447889) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12d8aa)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbfd782ee)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12964b276)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xcad8e240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xde13c1780f)) (.fork (leaf 0x10d197) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x130830)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14585a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1288a0)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba354668c5)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1368bc)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21d432855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd9dac248)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10c611266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x20238460881)) (.fork (leaf 0x15e27c4780f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12c828)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x125643484)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1e61ec39833) (leaf 0x1408d0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd259d338)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x106605262)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1922a444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeb5cf252)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb2d5e2ba)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11de34270)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de39c5786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11161b268)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2402803004003004)) (.fork (leaf 0x1a62cc49883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfb5ef25c)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc357f2fc)) (leaf 0x3603c0600b11582a048030)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12d653278)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 5 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da39462865)) (.fork (leaf 0xe21bc3584f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc4d82302)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44c895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfbdf03de)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4768b1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe0dba24c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xe619431823) (leaf 0x111e1c436)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xae12423843) (leaf 0x123896)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4d897) (leaf 0x152874))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10760740c)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15623445883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xecdd2254)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb4561234)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11f637270)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x121812)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xbe15c0f817)) (.fork (leaf 0x13225c4a889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1025fd260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe65c5388)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3ac668cb)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11762744c)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc39857) (leaf 0x142854))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdb5af24a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda1ac32863)) (.fork (leaf 0x14227c48821) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x7)) (.fork (leaf 0x11218f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf45e1258)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbd5732e4)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x126e46274)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021c43786d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x10b13f) (leaf 0xc8589310)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19222424809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xff5f725e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe3dc024e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1722dc5a8b3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x114e2226a)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21d439855) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa212422809) (leaf 0x124898)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xea1942a845)) (.fork (leaf 0x1be27c4b81f) (leaf 0x154878))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10a60d264)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19a2b44888d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf05d9256)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb8569236)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12363f272)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 32 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1e61ec3b873) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x122894)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1b627c4d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x131832)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13224444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1298a2)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc738e3)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021e43b869) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdd5b3364)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10fe18268)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x6a054)) (.fork (leaf 0x16228448889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf85e925a)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc157b2f4)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13c848)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc6d8623e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x18620c21803)) (.fork (leaf 0x16e2644b893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12f82e)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x144858))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x17a2ec568ab)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219431825) (leaf 0x113e2026a)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x13e26c4781f) (leaf 0x153876))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10960b264)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19626c45883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xee5d53a8)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb6565234)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12163b272)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xea1cc31833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xce595242)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b22644a889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1035ff260)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe75c738c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x13783e)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1121ed)) (.fork (leaf 0xfe1dc39837) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b1360)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023e440879)) (.fork (leaf 0x16a2a4528a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10e615266)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x5a034)) (.fork (leaf 0x16224447889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12d82a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbf57723a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x128e4a276)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021c434831) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xca58d240)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x128820)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13683c)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd95ab248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15587a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x133836)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023f470881)) (.fork (leaf 0x15e27c4788b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf25dd256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xba56d236)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x125643274)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1e61ec39853) (leaf 0x140850))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x105e04406)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19226444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xeadce252)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb255d2b8)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1388c0)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021e434839) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b7))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110e1a432)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x610a212422843084)) (.fork (leaf 0x1a626c49883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xfadee25c)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc357f23c)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12ce52278)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11f88e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12620c09803)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfcdf225c)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12789e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1358ba)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd4da2246)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x13e26c4b88f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1328b4)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15623c45883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xeddd4254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb5563234)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x139842)) (leaf 0x3bc3f8700df1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e23a473869)) (.fork (leaf 0xf61d439853) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcd593242)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22644b889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x102dfe260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x12622c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xea19422825) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xf21dc2b837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdbdb035e)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xf61cc35863)) (.fork (leaf 0x1c22844f821) (leaf 0x1568fc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10de14266)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x4e01c)) (.fork (leaf 0x12223c46889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf55e3258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11d80a)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13b8c6)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021c437851) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x120890)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xffdf825e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc5a8b3)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11562326a)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1d439855) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd85a9248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xa213c2684b)) (.fork (leaf 0x1be27c4781f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10ae0e264)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023fc7e881)) (.fork (leaf 0x15e2444788b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf15db256)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13a8c4)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 18 5 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1e61dc39833) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd159b244)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x15a29416825)) (.fork (leaf 0x1b627c4d88b) (leaf 0x151872))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x105603262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe9dcc252)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xb155b2b4)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11c63126e)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1021e43a869) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdedb624c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1111a5) (leaf 0x2b3))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x110619430)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x79072)) (.fork (leaf 0x12e25449883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf95eb25a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11e88c)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x12be50278)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc758730c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1322240c809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfedf625e)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1ec3583b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x17e2ec578ab)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11462126a)) (leaf 0x1ba36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xba15426845)) (.fork (leaf 0x13e25c4781f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x109e0c264)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x19a2444688b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12b826)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x11b806)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x12263d272)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61d439833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcf597242)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x103e00260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea3545a875)) (.fork (leaf 0x18624c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe7dc838e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3ac728e3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdcdb2362)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x134838)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x6604c)) (.fork (leaf 0x16224446889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf75e725a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc05792f0)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x129e4c276)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10210418821) (leaf 0xcb58f240)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xba1540e815)) (.fork (leaf 0x111197) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1308b0)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xd219422825) (leaf 0x116e2626c)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfa1d432855) (leaf 0x13f677282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12581a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xf61cc2d853)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12c8a8)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbc5712e0)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x125e44274)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1e61cc31833) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd2d9e33a)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x106e06262)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12a824)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb355f2bc)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11e635270)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x114a27)) (.fork (leaf 0xfa1ec3986b) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe05b924c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2bb))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11161b434)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x640a813024043084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xfb5ef3dc)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc3d802fe)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12de54278)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ae2cf884e89d30ed44a983b689cf0bdc1ba41db83b623b225cc4b911e5075e0eb88ec89bf1a6433c44dd8de6211a154c2a911e107860f088ec8997111c47b44c984ce09841ae406780ce1414479426b84e209aa263c5830ba913161c7856d0b4615a2261c38f035e16142b444c183c225240ed44bf862a0c441b444bd8f761efc48144b78ef612da171c7af0f52240a170c2e105c60d7225dc8f511661b4c414880e89730b343af84b78efe0dd2135c26b06b912d62ef89850bb112ce07780f106d112c6457844a895f11b422144ad8e5e1ccc1b244ab888612a616e82db06b90b36479875b059a1d7a253c8e706a2018c06444a585aa0b4c1ae437386ce0dcc39687a289470ab41598368894335d46c2441988322f4a24fc41917a1127620c8bce893310645e6449188322f2a06fc0df15d1123e06f8ae6891b037c572448781be2b8a242c0df15c10f661ec8ada88fb0f6456c447b87b22b5a23cc3d915a911de1ec8ad287d30fa455e447587d22aea239c3e9157111c61f48ab688df0fa455a446b8842296a233c42114b111762108a568883108452a443f881e28e220ac415145110f620a8a26882f105c50d4423882e28621fbca0b08460fdc4fe443b884627e221cc8e50dad10de47086cc886b239426f443380f610be1b580e0885715f42ee4429871a140439c84fe884b2f945f38249849223c220ccbc700022f22209c6570cb2196c32e837508231c8c3938902880308242c3864a804b038401280e687e7018c02f405191de0a14028828c87d32ac41c78ab287b32b3c2c48ad0879f2afc49b8ac082832bac0a08aec81bf2b741cc8ade81af035c543400b80162a5c54383cf0016106c2108a9701be292c52d8a6d00162a6453a8a7e879f297c4978a6081bf2a1c52089251485002e21280df0842297420d8a4f083228fc20a8a2f07d20f641f9840108220f3c0058d831b0226fa005c00b13990f3e1e789da882310444f24401880227ca1f9c3f314050f661ec8a1287d3104c51040df8842106c2078415082e29c45398a5f14c2296c5258a4d148228ec5148a1b01be0fdc1f489fb13fa27dc4f581cf13d1037e5058a0501bd109653a8a828847108c4f3837713d1108e1f489ea884329441c98a528837103c20c8a3c881f106c210840f07ee0fa45068a0f140e27ec4fe89f713d6071c4f44421882e287220dc4151455106620c84170826287a20cc4151459105e50a8003142d1056511838d1449104e1ec840f14210f661f983d914010fce20083f313e11006208840113c5104620884131b0235fc4de44138016272a208c3cf13b1103e1ec83f713fd0f661f983d913dd0fce20083f313c11006200840f1afe35f44dd440f80162722200c3cf13ad0fde1ec83e913d90f661f983d913bd0fce1f983f71afa35ec4dc43f78016271a1f9c3cf13a90fa61ec89dd07d20fcc6bc8d7713690fce00589c287d30f3c4e843d987b20fa46bd8d79136d0fa600589c487b3274c1e7c8e3139d002e46f89c0801300244b7800a879b00244b6800a874b00244b5800a874700244b4800a873f00244b0800a800f00244a6800a800b00144898006873300144888006872700144878006800700144868006800300044858002871f00044848002871b0004483800286ef0004482800286eb239447088fe86d3238c46f88fc86cb238447288fa86bb237c47188f886b7002c46e8008869f002c46d80088683002c46c80088677002c46b8008866f234c00543359106002a197c88100150c963e7800a863b1f3400542f98f96002a17bc6ed000d0bae374800685a31b9c00342cd8dca001a15bc6e3000d0a06370800684df1b7c003426d8db6001a12ec6b70005096e35a800284b31acc00142578d62000a12ac6af0005094e356800a84a31654003424f8b26001a126c591000d092e2c78006846b163400342298b16001a112c52d000d088e29580068443149c003421f8a4a001a10ec523000d086e27e8002843313e4001421789ee000a10ac4f5000d084e2788006842313bc003420589da001a100c4eb000d07ae273800683cf132400141d1898a000a0e7c4c10005071e25f8002837b001c25e80048373001c25d8004836f001c25c8004836b001c25b80048367001c25a80048363001c2598004834b000c2588000833f000c2578000832b000c2568000831f000c2558000831b000c25480008317000c2538000831312840044187893e00220bbc49d001105ae23d800882cf11e4004416588ee00220aac4730011052620c8008825b105c004412b882a0022094c4130011049e1bb8008824b0dd4004412384ba0012087c25b0009043612c80048217095c002410984aa0012083c2530009041612880048203093c00240fd849a001206cc24b0009034e111800081670874004408f84320022046c12d0009022e0958004811304a4002408782160002042c08d0009020e04580048103021c002407f810a001202ec0810009016603f800480af0174000405580ae0012029c055000901460298004809f0144002404d809e0012012c04d0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x4fc33846218bc618823cbc8ed0d321aba311c0010c45156e1c6809300ea017a27cc8f708b2156a226c8f7058e116427c894908991e0627c88f68ec70e3403c805e8ec30e3403182c900bd06be0d181ae880307fc20042df91ee0b7c257475f8a7a1834214475d81060164183475b80ba02141834759861a248c183463d8f3e25f43d241dd91da159449e81dc8c7723ac31e89750c751d56083810f0769111e47b844d1292111a296c52d01d102461c980908897112c47b4443888623da3a7c44d11ed18e631c88ea8c6f18dc47542ed85da23ca35cc0010d711d3640788f48e97205c47a4749902223d23a3c3a511951d0e40688f48e7f205447a449b879a126a066c0cd11cd19ee33d88ec8cef19dc476452f872614ba39ec76111e51cde3ae88f2844f0004113451b80fa239428d47318ebe23ca393c39f0fa51c6e38d88ee8e331c644774111871e0442177c2ef11e50bc617888f285eb0bd44794379873e0de2391c38d00bd034606888e68193032447340cb8196239a067c0cf11cd0a1614288ee883b0ddc0134283850623ba12fc00504bd0e8e1d1841c80b7000c02d4569871e15a2151c2a311e10a2e14588ee850f0a1c47747118e2223ba389c71311dd1c5e1e688d08cfb1c5c47742ab855623c2150c2a111e1002600488d48cf319f44764445888a23da33ac1dd11d9077e0ef88ec8983130447644ff871a13fa309c67911d911ce33a88ec88bb0e3c30985810ad1105e2398417154a2a7454d88e701ed105e22e88e714ea29e420b8a5f0136298238ac1ff03c51c364768677131e19ea383c27504f60d72381c79d13421e8a2f5cb1d0bd62c7a1bfc37f06b91c062f1842a854b23c415082a5048a1bb602a83688dd721d4374c84b1346210a337c66f1411116e22d8d488dcf116c6a3445d88ba2a422dec5bd146918ce3198a448dc723ac28186e28dcb1c5447746e391d6196c31c46e191ea348c43b8d248dbf30ec15a8c3c8dbb2dbc32f8b708db7322c3c08c8c86df08241b7855901c51b5e4778285020e0a1a366c5f903360dd400283688d8f2eb41048baa8d6f2df45b7894b16e11ad63c28902883f12a420f830285130a2447740c791ce032449480c68d671ec43d688ef04ca0a12358c6990ce91abe29c86748817102c478428d91de0a34356c91705111aae057849703c51aa617187a28d4b1df43bc89028a0b141447380d1122e033234ec23b08b20ec2348c409026a0f8a33fc6f709a21c4a104c69d11da0822338c8ed03d215920ecc8ed03d20764266c1ad03560d72233c3e7033a056a21fc5870ba9108643a84c6854f0a9c478441b8b7216ec1b2440f86f60fac1d843e986ee13321ecc5b50b5a0d921e7c8eb0c7a260431c43138afe1964326430f8e721cd41b240df81ca248c07540d786260c3c48040d598760afc61e40b18f4226943ce400b879e19c406f83d9082a2b341f48467087e002c207841b08422ab454d8aaf14be29d406a8a5f153628c405888e681ab28e452680d714be2a6c52080d481af296c5248a5914de29fc06b8a92887f10fc5348a7514f9119e53a846714fe2a540058aae8ce3050457b43cf96122c1c33883cf15f119c620a8ac908fa123c23ac14115e9105623a867108ba2a5420a8467150119c6555845d151e2a1c5548a9d12662a6a22ec41514ea29f220bc3f714c910561fb843f14d50fde22e86710cfe105420b866f07ed19fe2de8a368ce318cc523466f940a012c50340079772001c5dd466d97e600145fa466798021bf4601466399720db465d46619a320ff468d445b91ee351422d8d428c7f35941e68d6688d735b40048d6e88cf10fc537846b0c66106c525443f88ce18fc2de843e8c7f18cc52445bd946223ac519806711cd0506575814111da16f457646358b0e1a543284633948201f4521462d87260da2311c24704ea089a310c57d0bb5187e22d844c8c3b33f41df8cfe8c37131c1b246158eb223ca2ecc5d504521762308c07306d1183e6458c8d062e1e2c47946078336055a2efc84513222132224c44911ed040618181010611174e09f83f102b517463ef87e106c90146477828d00a20ee41d8810f01160da22e7c68911ce00dc06545cd87da0df41d845c9813a02841ae45c7870e0e141ae45c38e421cac1ba45a98eb623ca2d1ccfd104633fa2cec7890f1a0dd22ccc8430fda23d22cbc7890f0a1e341ba85f312050ff61fe886111dd10de47788f3059a1d6c11e84368b2b23b410181310981164e2e2815d1276055a27cc2c709f1012e02588f0805300a447345918dde0d922c7c58711e916362ee89730bb5162e3f587e906c915de15288f08aeb2c8c59c45738d8a0dd22b3c76311e515960ec88ec8ac70f144804561840603aa2afcd2d074634ba2aec94503b1139e11084e68ab70dec226431799160c5c646454799fa33fc417883106e9150e10580ea8a830dd436287628a771a8435280e48a5b2484072452b8b3e2122294cc5f18e9149e662839f198d14266a785088a4b080c072452386f6111228cc8f108120a92278c4f11ab114262788d5685e70bcc4794507903a206c481436d86da23c227ec81311e906be0d788eb09f7196432944f988b2111a27bc60b0ad113be46284ee85e70bc44a982f289eb17942ee44f38bca17a448144f19aa60e946aa44ef8b0e1922276c5a71095) (ReplayFast.packedGroup 6 0x40e280836481ff2a7454d80ff02060da2485c56906c9242610180e0920f197448149059906325247fc0610e4523f6023889e91f704ac48048f98a2a1922474c875087d23964318cd911c2238e6728cf51a0923863ee866309e21b9c23a8509091d16562ca88ec91bf21e4004459583d2165246ec1a304a225e40d748db8cb60dd246cc27904e6133246bc85f0b3e21d4423467d969e2d8a269c8ef09a6217c372899d0cf9235628084fe8a8323b40eb893b0ce9133e26783e884a315ec32c8650846b094411a865084271c4c109871a897323cc25c84b70a061502469c4b706ea1b1439e48d187da1a42467c40307c523362db8670835f15ec0d748af8b0e145c462864888c322bc23088f28147027c051835c919723bc1f88037050923261b285ab07d115fe2bf86509147068c451459b8d0a166c340416182b624d40b048bd91e608e418882f491771b5c445815a8b5716bc2d58364917304ec1ae47ed86c6026419e45a58b4a16841b2428b8fda23d2143c28712a20a2a441c8f30a0222b447986c9110513ee2bf84fa916f1f643ed836491631a142d386809153143432d88a58ca6261c32748a3814a1ee240fc81f10420dd2450c5a710b2213a1bfc37d06fd227e01580a30266107244ec11902bd226e47b846d088622660d481a706b9225e1198226912b05f40c084be912704c409b8472912307a40f9867a911f08c41ae81170706069c090c121022122360ab893902b1222e0be818106d1222605783630679221e477823b07f60a123dcc1fd03d204c40f147b58dae0a1c0ac805502260da20a5c02d02961072365c53109fd0d5e1ab87b911e50d4e37d879c84b7096c3d8835311e5096e3da88ee84ab095412d874284af097412b8742847b08f436588ee910b325464b831718fe318c636488391e61eb42d4488191da166c34286788e4323b42d7853f08e50ad639082b511dd21fe47380d1123e032a434ccdf19e5219666f8cee893b3354658849c8faf323c64f47d398d232023e8cc6918f51f3e6208c568f9b001c61547cb982a30aa333cc151861124624886668f8f2dd45c547c596ea2e423dbc66f16bd1ece5a58b5e8db32d2c5b24485890a2ce20a0c14116291b1e57e8b148cdb0504587447b95fa2c3a220c4410fae31f2220c4410fa631aa220c4250fa23162212c4250d8e310a212c0070cda30b2003c425088211ec0038bdc884b109460b44418d9e11043e78ba28d9f1b3c3e68b8c8d9f1b343e58b768d9b19bc3e28b608cdf19bc3d98b4c8cdf12143378b3a890b11dc2428b2488ef050423b8b1087e70e3400984a507e50506237814115fd009e007800d06ee0114264802683430db43e3405f871a027403181a100bd19862f881930d9913de2d587db071e160c2b784f6879b1a2c1e687b710ca22ac468463f90fe1b62272c87f09c9147e464851e8bff2334367455f919a17fa21dc8cd10d10fde1fb8a8b08761984551446f87ee11bc31f8a8c88b7157c22d47df8abe1f7a3eec7dd0fbd21de67d8d0a90e333e4685486b99f63422431ccf91a11218666d8cea9073336c6744829995216f2412cc891935208e6438c9a903b322464c481b990e326240bcc5f18ed20566308c74902730dc626481198723132407cc39189d203624c8c2088332e5c20c47ff973210623facb6d17011fce5b58b808fe32db45c147ef96822d5a3f3cb4316b1002e0058b308fcb002c59743f78fca0fdc53347e594c629ea235cd5d08d5123e6ad846a88fb35746b044759ab6358220ac415163110f620a8b16801710540058b1a882f10f458044158fca11d4247847d082e105456547e5887a2c123f1c43d160511ae6af846a89e33544278445b9a82116a3efcd3f08b51b9e69d86e68abf345c2af47dd9a2a157a319cd130c65198e68886328b7b32dc2de449f996a127a293ccb30a4e198c65f45278a4e332a3ebcc670fa731543e8cc3f0d8f30a4336c425182512665f18498891b2f84246448797be121a333cbdb08f5109600386670cda2f642128be88cdb19b45fb46678cce301220ccba9083111e65d3847888e32e94238449197421102003c7cf0922001c5cf86c7175d001e0038bbc8f9f2e243e6cb730f972d743e2cb490f672cdc337cb21090b2c3423bc14115f511be550843a828319840a0848508ee2b0c54f846e828305045774661951218fe5318a76884727dc21144a193ea108a235c4a108d618fc6b5446b88d635ca250c4a10cc218fc6b4466188d635c22afc55f1a561984690455f8abe34d2319c6331a52198468f46338abe34ca2dec5bd0cc6330a2dec527199d127e24f86631981127e2938ccc893b12743318cbc893b149c6644499893212742128bf0893b19b45ff44998cce3032246c48d093210945f744998cda2ff2246c6671815121e243848d084a2fb2246c66d17f5121e3338c0888f711ec243842517d5121e3368bf888f7199c6034419883211ec3638bb688f7001c5e24479893e11e43638bb488f3001c5e14471893a11c43638bb288e3001c5e04441893211043638bb08883001c5df443d887a123420b8ac708f510f60a08af2887710ec243847908e22b1221dc14115e1108e22086330b7a10f4211843b0cdd1e2e6578cad0f1632b41a98cae8f171ec447945978f16165a255c8f708da12aa35acc8b191a183c35a47a991da))) (q (ReplayFast.packedGroup 6 0x16e43f588429307193c4c1864c88c311844754a3583fe039a519c139027a0d72066c0cd11cd28c643a83d9108512b625688d4945f04341b44a2d96b61b745b18b7888df239c53a846e91c708fc4714a2b8f5a23ba514c7410e8a0d92495c6f90e821e7a27fc7450a2a13fa06dc8e7012e036c43f414f829e0034138802d144d1ade5bf86b716b62d8a0ebc1df1256075a44bc247058a225a513c35d0b921072512c0a9143d288e5c381d51709137e26f88ec8ac733f467f861d0ac528860f4815a943f01dc3914a1d812602541ae4a05878e23d41b4882f1409286e1a68900943308fc6724a1780f60c1a344c6850d1204ec5064a158a7e14f41b2495591e608e448f492981c224a407142f184b61eb417846ad84921d62028c8ef07d6099425186ad00a10c1e1848955060d247e47982f5123e0bba4a6c6d512990e7e1cf89028a33012428c4a1384b61e7a508c03f0a59283e398806780ce239a506c3f1140d27e64fc88ec941715dc154840b04921d0a504c00306420da2503c03702b12816001837494071b5435c4a0191de0d4446549ff90ea1bcc4d049fd8dde1ae24fac9f511d927ee104865093f31a5439049f781e2239a4fac695110127ce08d815c93e31a14344815a80bb039402e80e0804b27bc012810106d10bae38d821305d60dd24f7c0ef00e2039a040c0c90102032a1f2c3e5119d27b647b81a3095d26de16180a506c226da4f5cb1d163e064c0cd8368938b0dac03d8302931723bc11d83eb050902260ac808902b5249607980f51201248e09183688b371a642cd476180f21d82291c8f708b2148a472c02f0dc304f40ac446f88de26e2196c25b06da0cb43d244df8a72137a336c39906e91216370898a8847249458588e7084629d4336857512da12121abc6e106ae27146258c5d188a2392470c6e111c120a61ab8828893b27141ab849c8a4f0d5c29347e3924a1f8a248c78b0921001e492878b1246001c61844878f16121a246c78b091920363c5880c887b249421e4417924a105a0a0c923124a050220ac92508291f3649189250f161f323dbc92512461eda366c92512461b32220c9230f1624942204425924624943c5842518ad27a649189250cd91b3e49289230d9d279e4928923090911de492892308ed11be492892308dd0fde492892307ed19be49289230cde2d923f7c00b0fdd1f9e00587e68fbb1b843ee445b8dc2116a3efc6e10fbd18ce37086328cc71b843314861938a218241cc9c51071127e1ab849e8b7b0d5c65585bc93cb271466b423f938a336211ec23d047e23ca4f1c8e701e200c4068404f82b2013c0af4147828a051c1ae46b18d6223b20a6c14d029e0d7212ac85110aa240a0f3c6170c321a5447a858704aa0d942d581e7087d0de64eb83791201033e0f4813f02b1033606789150199267639b899d0e6120fe04c80e6864720fc33b431b86360c8c48049e19096277e43a88f480cf019c47549dd91da04e433849db91e6319418b898093b323b40ff80970ce9275e15782b11201275661388f11892312c4e9c6df185e303c60c49d1938a0d5c66e8c2711e2306c6178c4b18ba31c46418c95194a127c66c8ce5139a338466b85271942324463f8c6d18b6273e6228c470dbe303c3e549cd8dc233dc4c488770fbe198c4e5c4f10dce142446949938c96264c32449c9892e11ca250c6970c3212824e3c41b1085182630488ea8fcb215c426400b924a1f94005896b1615002e21e800a938b33441458cd2924b2afc08d8ac09247108c473478b92462494479435791ce1e2c1ab88ee91a7358c23546e591a623ca33fc5330a2213fa268c097027a26ca15bc8ef09a219fc15b86e493870d0c444496d8bd62be245ec13d135500ee47985030f1a1852014c03b0052107244ec17d1139165647680970b291d764b688bd06d11d6e3ae875b01a127061b283d9137926fe1b687c1061926f629b84db07d126ee35d86d10d7126e654e80f715350a06140873e936f0d0c19e40a7814e02943cf49b58a6614dc1b2491391e6244c47748f99242161c47c83d8898b0d942c58585098924ce47787ad126526ce02289ab805610724d3c8ef0e3e214c38d49a190be13aa47fc06d11fd0a061408742889f118c228844e933723b40f4813f03b5265e046836891cb316c6398c8311c92446488871a93230ae41b4406b80d623fa4c7c0630ab526362f18374931733dc43b88e11313341c6768cf08d7b1af435c498591d6196c281897c88bf117c24d498198da25fe63f8c9092fb23ac31b897f0c711286288864887ef29d41fb4423894200e42114977988a25c660c8c2e92df04c44b1496d91e6019418a82f292d72c740c28b1e92d3322c1938c8c92c70da4445803102c125862be873f049e17724adcce119e1245e21f8587122d254e58e85f9163d253e5a38b4e849b15ec2ee824d0ca52536124830c928b15ec328824d0bb924fe0158160927b087c1ba493b81d204042594937926e194a2cecc8b0b3a323249bc221043a1cc2111c567044616a2499c23d042524c613c827306b924be58e85f1163d24965ea823f17ad0d5e6568357195d248e5ea823d17ad24862c38875087e245e10085dc91cb20944428829194a20e424f88e4920f195c48349138d8a1c6c1758566922325c438c490f8a02162a486c6c504de159a2bfc6590afd) (q (ReplayFast.packedGroup 6 0xff442c8a06937f1f045a48089095226fa5abc4d5099d2d363d987c58f8a11c25a5c04b0b1217525a4c03716752d0e4ab82829677045c59cc3fb02b12cde34b860111612cd647786f30bbd044e0898110966723bc1fd8282966307a41fe889d12dd2cbe47a8d4b118e35323f3cb2b167e1f9a35bcb690d6d146628c88f0965b125c33b4121822e0482595cb330c122cd2592c8f708b20b3c2224b2391ee0b642368af0964330ec15a8c3c95e323dc578844280a7014c1b44b1b9a0231fc6788c9115c52c6650c8cf4962f23dc1bd8b1591ee11b43c0452b90be14aa588c5b10dd522e60a188b8961f1f1c24842c984762c3a02fc0790592017a587c45907711d8e1ae85c909521d8a493c30b124e0c32586c8e700ca0d440664b0983fe04fc0f48097092a078a583c88b160b04640ae4b0394be2a1c4dc8476960323c4204826505412bfe53b884294c311bc52fca5f01362982562cb5116c62b1257ec46d058e20e257dc7ad15ef0c3c31e4af593ca30ca4fec74113f92bce37886f706c92bc64b2844895df182c30683648c2b23cc30a89a50e6d2bb647987ad0acd2bae28b8776909321d43ea884891431be4450499f8b7215a2457c4fd133e1cfa02ac6a1115d0136026805505111b8601586e08cdb0c843c4866c95d300e401b8718945f239c0788a2e95cf11c45bc8b8e95cb241c3294ae3948e3382570c8ed03fe07a426088f695bf045c1d8408385da020c17a4add8be2175a238c78b08e112463c5849088f31e2c23c47ff8f161ffa20cc78b08311f363c587cc884b1e2c212466d8cda0da2073c09701ee039a121c243044d121667688f50a4e33d4242887719c2238466e85a31a092b6e018819b14412b6622b849a8a1b1a842c3850d13252b5e03d8a34945f239c018887e937f0db44df8a2f11c70c3403f8302902b306461a8ad5101e317440a8c711036320c4148c9510c629ac47188e095ab30d44ea4ad38ada27ca568c0491211033e01b80ce8fc31f842b748d398da3214412882910c61f7427888d30a121b9c3318d0519ea28645358c95110a2b3e36d8c78929f2df435b86dd129d2b3602480de95970ff43fb828b07612b262be85ed0bb92b1e126897912892b165bd8b450f6526b647a8743135a1d32561c60113e92b0635085870ca92afe67e8cff10620df255ecc3b187a03544c84abb82360ec255cc25b0f5a232a55bc5e50bd212f2060c0c1018a0a1255ac6a50e4d2ace20783eb1563022c1dc491b89b6252a155c06f01d50a9e47882ab12360a9a557c6830d1e19e2556c85310de213a2e1cc3b0b8630f2555c5850ad12aa629e841a954f28141e5884a954b01ec1b18302954704f40134aa18d8a1e0c39e4a9f916a1974326478b973a07cc5cd44158f1610544a18b12882b10545954943963a2c7c4a18b0a8597314c62882cb0e7623ca1beccfd06fa33fa54ec695015e23b2086c8f1048a0c3408682a88817102c39f433f867a0d1c19f8900953323bc1f5823105092a5e37a84ce952b1bcc3ea887510ae213a549c143121914d64738351006e031a1f9ca1d07e514c6298853506c92a460c1817f12012a3e2668a5902212a3657c86c7164e2ca44b58b0b08f52a2e47680a503d21576476855d03b52a2647987b10e612a1646080089507231c3a14a818d7e0c3c35c4a7f858e035c18543e787ce233a53ec001099a23da53dc3d90ba9299e6488c930db631e43e849d991ea161c43a874292971a8421f492d814a239a430cc450dbe23c20efc8ed0aca24b40ef47f58d2e11ca3f8c7f50fe22dbc5b88b6712962d6a41cca5908b2111a394c1a313b116f661d8c3d0dbe1ca4477423f8b7a08fa243c5bd107111c62388486887b10f4595478b882a2cb211fc23f10c1149e11f8ce68933149c6478ca2891b12343c584991845298e2468c1e93cb123460e45278a4e279224fcca7093d17ce18b88f30b3a17dc2f986b4940b21d447a41f383e6239a2e8c5d114cd1f5e0cf87d69387063c0c586fb146112b60ca84ac85870b0c4e1496192c223d246ec60911b926ce0cf8a62921b02544d948cd921a23ca451c5b111991b2e24b88a284e3183428086ca829709c40a543f3801a0fca262c1a509890df61e48a04858b0df416282330c45075e0eb88ec933b267447948bd814222f22d0c60b0ada16842b44287850e23ba363c7e30d8d295e3028a5694f308240ff899294ef1bec37c836494e703a449680e294e304b44804a6f844e0d72536c8f70b8e1112535cca5093d29a61458444808f011c20e4a6786ca0f642c086030adf15bc2b44a6585020dd2531c18f0e5e1b543eb471791561c5a52ec6d312420dd252dc4c506c929661c0838306b9295e28084fe94ab0d9c19e44c5832a063430184c494a702a4056835c8137026c473491981ce24640744a518ba2177a414c8291071293e47686950df616c45224a4d8de623ba15ec5a311e90aee15d82bd1201292e23b89e70aea25ac58540eb81ce246c0754a499922291e4f28ca10a4d2916521847294370124292437994360de24c6c5e71319290e30c861706c903fe010801f01fe239a15ecc3b057a30f23ebc5d10d861ae215dcc3d18760aec47842bd857a23c224ec7d7093928fe39d8a3e948302c451fc2c711e528f637c841a8b231bd42c84a3b91ee11144ae844a947314fc29e858a946f) (ReplayFast.packedGroup 6 0x2d7c47583cb051a01442d888f707ae0a5c156829901821e7c37d86f915de1c840d186b108e608243c3472185320a5c23685b10f3e1e8c37d86f915de1c8414c8293056600dc2d883cb07aa0f5c34c850b112222f44df472180f62c2439089288f0f01ec49440c1813614e429680c08e430824239444b889623c230bc1891249112e02888eb0d0a239c1e583d5051a16c447b88f5052e0a64225805111d614e459b444b80f624a410481ff0c2619e404d853f147218242254569907a159651c879e88cb23d4462858711e228145ba89ad0c2e079c36a8a150f3d030625980c10111112e1e583d5051a23bc1e883d707a6281414b82ad053214b407984b301821c544408aef11422acc225845508c9128626b8a9688431eb42d883d707a628142108b0903d2078c2c38917118a1282210c7ad0b62108430589950c26285451c86bf0daa27f2210c4730e4219e429e8a390aca0d942c184210ad217741258631040212e22d0c5830b411b963d686f30f4d170645588a7120515c6298850a8acb1bc404545138a2609c2285c6990d62265430944f38f9a10943c584eb8dbe303a250c20914f218042878251079f1b944ba84b8858723d4462858700aa128426d86171415014647688f700a2239c1ea83d1058623c2168c65b126d0b0e0d584d1172109be0d58b2b153612a2028c3d511ce014455c88ed03d223dc1e883d707a6075c2b28a3b04de1bcc053426f87aa239c47788cb06b211441e583d711de29c401b808f144108662b8880483831f2c3c5408b8d7e280a028c051081223c2028c8ed11ee239c1e883d707a60b442cf82c308c223b447a88e707a20f2c1ea83d304121e1c30488eb098a23a44568a4b12ea012c1dc808b03821bcc53b88f1051a19fc028829700e203bc53941c1940a0f541e583d111ce23d447b88ed07a60b0c2cf8787034608242c385dd11d6229c4558baf08c222b41dc812b1496022c474804b12ea245c0e086090e02062410c858711d6082432d83cf0ca607e42e0850b0bd213ac5d8879e84330dd4002882f04de2eb40fc84b30bd208643d288c1118e0db4279844d14e623c4550807100a10b460eb81ab133602842e484a90c4623c2137c8f50e7e0b4427e88c704de113439e478788c228ea161c2c3081223c22f4c2d906c6055419f42c391da239c1e982c3012e266a136c26f04da159a2f2c7870e8d0b0e47a8bab106e20f42c38ba90b3e23b447b88e707a20f541eb83d3140a082438088e9122e1774475898506ea17942f480970ce20b0c10c88c1118e22d4171844d0f3e0b340e8890e843323d441e858711ee239c1e883cb07aa29e45d7879f04322ec60e8858a975f06ac3d6825b11de0a140168b9111e10b0e16c82c311120d241a28912975b136c2c585010cfd2eae5d488ed11ce0f441e98a05130a2eac104809713352eae47a85870b3e1c0448b85dd06ea17942f482811182231c45a82e305a211345a08566975323b447383d707a6182404b867085a30b4413684fc974f23d44628a5d13b12e96301860506c9040e4dd8103059929c61e583d511de29c41464ba391de0d141424b71896614b25b7cb6f0cbe2dc25cfc8f50da62e7a368c69b00111af636886bc974316042b44b9f905e1d32505c3650b16282a257c2d9095d2e7634a8680973723b42d386769733249406f4b978df617425c8c6e70999102e47a89170b0e0c740d088c112c2102c273864894132c2c5044977984e23c44778c110dbe25da3f0c5ad0b021f825c6c4cd08852dd61ea83d107960f4c34885b111ea28145ba8587118a1a5448b86490a1e207a504c9e914112e2e4b483691713322c1908c8c927b251431a8281127a1922504c57512da27424e7cc2711e2306c61789ce823f322c646896914121672089c11f02252e0e36185a88be317c42fc837497031dcc277474391ea1d0c1b24b7f8236057a5acc65b0cb21b925a0c2f704de13f2597c82f06e92cae54d8623099911762b5845c953723bc017841d05320a2207fc31718c5013654d80ff009a0da2413c8270e951b9e25486228a131b9c2844a7188ca23c2092c285051204945384465880e275a225c8f708a211942254a5f88a211544804a4b88c222b41d84a0b8daa276240ac10f141511be52f846e85970b2c597881491a72cbc4694485965e12124e8cb2b14be292a4e6cb2f13990d5e1658b2f06ad238659782cb13a1108e52f8b2b08451f3e59788e08f170b2c3e740079656297c3c58006902f0b2c40b4529859614a20a0ca5f02811f3652f8b2b0f991ede52f8b2b0f6d1b3652f8b2b0d9911061658b2b14be1e2c22049e994be27a2367ca5f16561b3a4f3ca5f1656279a23bca5f08ed0fde52f83f68aeb2cac2ba466f9656297c33747ef96561fba005cb2b00162d045ac44f1965e13c2284cb2f0a112dee1658c5a967f2cac59f4b3d96562cf2569c2cb18b91d0e2c585850e8505662b6811b15a602cc0ac4abb88c2111a1e7c3cf15752dde47b845108c61d3a5baca0511ea161c3ea88ae96e723dc3a7894708892db634c84db14f52dae30481a30e19236e32c88da96cb00bc0134b61822e044255dc6390c76118455d48fb876a23ec0b2c3b102ca0ed25afc8ef068a232a0aac8f708a21d3c0aa83b8884b2cac1658a5f184e10924e5cb2f0fbe272a5aecb7b168e1eca503c85711de)))) (q (q (ReplayFast.packedGroup 6 0x18f412d828311e12ece2db88f711da2ecc24b8bb511cd2ece4778c11170e23ac36e8af9082e105459f8b4516a62d6c5b38b7d172611e44f285b71a721f9c3f88419101a23b46768d0d193a2ecc59e8b4f145a2e3c2388c1915aa30d4569880f102e2ee45dd85b7072a2edc4734bbb99ba17a44bb8b7a977333f41c588e7176f07a459c4bb591da02943384bb388de2a325d8c02b11cd2ebe6178a9a975b026c0ea847297571eb4379879e967300dc59c4ba982f22c2a5cbc27909a12e461ec86e896ff07e40f04b75972611e25b5cc7311a50c9e193866c96bf0a5c14688e696bb23bc01b8ba296971be43cd8a4e964f2c9c59e428385060a124d7c847135e210a595c1930b252b9605089be959723b43cf809b03fe13024c2c2dd13092ae6038832706092ace3308b1e9543140433f4a9b988a2dea54bc03714410a0e148828294e3258c259811094272e8c5098284949711ec2ba433386da0ccc3d24a0b8df61be42db88f50d2a161c4908a430bba18e40c988c70946238c16e82db095228cc1c78a15149d1c8637d86f914861c84527442d911610b454849bf91de099c54d49a18a02174233fc6050cfd10a6302842884bf0ab412f48e199ba27545698c7118f2320c412882919da23d44e788e116f6322c64689690bd21e3455f498580ee0c0a49ec26f19fd0b2e3e282ca926f15d45a8490f8dd2237e5658846900733f42f44801900620042d448cf8aea1eca465c4bf0b7d22860f388428e4b0d8447845bd987630f42de8725120520fe6458c8d12d219b241ec49711ed20562488a470f961e2c07f4805983630ba336c78d0cd9186e1ec861a8ff71ecc58747ed988a2dec63642b998760ae461e47e5939e2dea3e6c91708151b9e4788245055a0aa21c9cb1d163e27ac1c985f08d9f31e45b3894f172611e44f28b6316f220446198b8f189211c45698c19102e30bc1ab461196a2184231cc93d11e918465ad8a2d16c62d722f4cc7918e6147a2dfc30d061209143084579971e11c22b7c57516a22d8a2b4c247060500d6477803505660a2228fcc83104a22144148a6b10c6286467a85079a0a198c4e544fb848a0aa2271c3fd10951196123822680db0c6c036830a889f1f543f2425591ea1f544c388c104a9112e4bb8b7a84ab215447a82550a0e22d439f442d88c6238a210c6cf0921102e4b08a64815702ac03b80e0869f230446f433b8ff6159a137c3c707920da207fcc6f18fe299c07f8c9080a3014420488f08433114452f8a91029707bc0ad41218b0a15ba088c0711231010e02180950295040e31c863703e62dfa060c6c910ae0862043c56b0af2267a02bc1a70241014602888f711ea239c1e883cb07aa0f5c1e98a050b6203043d686f3152a23ac137809b0a7214fc51c86010222015c08883d707aa0f4447388f70352069c19d88f080af1a542c388e9122e23c402589ab010e233c203836b0c46015c0aa804b124a11541d883b90e9e046446388150965015e074807d00ae264c329835d118e187c46d838f09f2040a043c42d0952021c1d8433b921a0496373835c82230f4c1eb83d507960f4447388f511ee014406086f30b622814475826f013614e429f8a390a7a049419d80510d2a23dc50283d307960f4447a80510182239c13785390b622a541eb83d5013623c403d88cf06d6243425581170762059408884551696112a19dc69511d228ec2308459084223c434a87ad11ea18042c382d10096177448b8407069e0dac46789ab05b2113c311833f03de065c079815f067603a21a7c7a5086a138c272851f0f92146c20584fb0ae62bb219dc11700ee0d72137c8f511ee014406087ad140a0f4c1e588eb0de616c447383d507ae1b943cf836d05b2180419d826f11ce23d447b805101820f4c1e583d111d60cec3d686f30f3e0b6430086e506da16c454a83d507ae2dac0d1879708e6082403d80990fda20fc07980c313e2052447884070bd109be34a858711d22e7423985dd00961a1c0e181cd04de0cf407089ef01be01f4061865313e2196c330433b87a20f4c3d686f30f3e0b6430086e506da16c41e583d507ae113c34a889108e6029c0f1818903f20cfc46788f084df161c3798bad0f7a1f0c2a68aad15c9049637985b1140a26843428a390c022e72060c0510b6223dc1e883cb07aa0f5c34a88eb0c02049413780c111e109be23988f1039a09ba092c125018223c2092c8f500a20f544738a0507a60f4447b86950b62245c2c385dd11d616fc5af8ab90ad223bc4658359006e280430083cb051a0f5c448879f11e22834044815b0df61be4203811b0946065c0928aab0726118c1b285f109621f32060c0510a7a23d41ea88e7140a0f4406086950b62245c2c385dd11d616fc5af8ab90ad223bc4658359069a00dc500860107960f5c203833b0df229dc5cb8aab0236056447d433b91ea16c434a88e90096281448b853f0a7210d427287c909c210ec2b486010b0e17741e5884f0f4a0cd419d88f50b621a54474804b140a245c29f8539086a13943e4853d0ad2180445684650ba2102c36185668677219c19d834f115606841688ac7174d1f3628082cc8b7f180434a85b10d0a13144588a1514721be442785bf0d7a236c31d472195562852358c2d9068a029419e40c1818223c2225c52d0c2e24a2060c44b11ce23bc01b83d51572) (q (ReplayFast.packedGroup 6 0x30642948ad3025205246178c7111f62c746228c83023211042798b7b104a22145c580ff10912336475855d0d6201344738a0511da23dc24b80a5119a08242a08aa311e1233647a88ed11ee161c4668aa311e1233647688f511ee125c16c828b0f5a27b45348b2515c218fc230865111b61b1446689cd0acd2126243849f1091273617b874c8abb239c358804d140a157430489cd11da125c47b49cd976a16dc374455d8d62239c0268a65140a23b44e681e9014a15742db86f31085227e46c889f0a95299635888ed139a239c47b80a514ca08242a08aa311e1299647588e70d6223b44e688f7140a299455188f094cb23d42c388f515c218fc328865b14c92b8647681e9014a2ed40ee85b7122d2a8e46c8b970a95299647a857f14c92a2e2c586e8946b23d42d886950b0e18e2505c8a90afe0dd24e6c49711ed18fe463852191ee0b6457844398a42092431f843893031c7438c430980fa0c22424c499090920f61cc8abc8d63013447a86b1175628e4588481590ae1f54425462d99fa33fc2a383c9078e18b2408c66102c1200642b88488e4323b40eb84c101421332358c8ed009a1bcc3d688f5140a2eac31e87a5089e026c1b6872100f607fc51a88010b6e1ac2400c599108e0ff447388f703d203cc07a846d0e522b2c0bb8483027204f447d84a902320092390c8f511d623dc02687ad0de618f4473859513722e1c5a28a8707ee2a3459e8b4f145a2e3c2388d390dba2d6c502844f193a343404746b191ce2b82047caf9082e10543f38b3f16a61fc420c83f7151a2cf45a786b7172611e42468a63184e30cc40789d515a6205c4788b0b19ba33b447a8c7914ea108c3d987c70922273c4708b7b18c631cc2f48317190633f467f881b110a0f1c417882914d60e4c50c84f3011d015e09780568cdb082c07045a391ee068c24b8af08a0f04e409e8811146510a62428b7b1302291a0bfc3c7077104b667a89cd10ee338466e85a30a0d013602688f0811f273407f8ae2809b23bc473804d068a00dc1fd8282809b23c447783fb011e239c01b88f5140a0a0c3d8817f102a023c4758601085205fc3578a87140a23d447788e7006e0fec14187b106a201343ea8801135e0484358404d99ba0d6464e8b8514ea34e447b86dd19da2d1468686fd051a2d7c01a812d05260a64026846d00f60c1449482090312082c0fd847312420c6c51c87210cda1d6c33c48158f3e28e4421475b8c5e18c439846af8d2e1aba358c50114ed05fe2d8808e829705fc0a5467f8a4e33d2214c8ef11ce23dc214883d0c2e23c2214c8ef11ce00dc47b88eb011e180447a8a050852026c29e86731472212c42183fd0dfa0a34478829705262a8c2a5875b102910a633f808f11d619ac334842911e119fe04788eb0c022e742d8808e8c2f0d8413186b0865f33f467f882d065e240a214c8ef07f6239c01b88f70c02281414183590f621e8c3cf836d0dfa0a340968293053222f42a5875b102a0e34280867f0852296403e8a3b14e624a42288616902b1bec1fd81e9006e23dc47a8a770b160e3c55584a902362bc45db815708da04c4505475b8dfa239c47783fb051a0a6445e854b052607a401b81d303aa022459d84a309521d6c47f8431102926fe08b835c811f23b447b808f092e23bc478836104c61ac447349a189220e4c46787c68d3b23bc01b83fb145e0d4434e82c91666020408c810f06d1152e0d681ab099a2964408408f91de23c436f8c2718222e1c57c8417082a2cfc5a28b5308de2a3459e8b4f0d6e2e4c23c89e51866312456987e70fe21064406881311ce0fec01b828306a2318c294825b14ea32740478d3911ee23ac36e8ced11ea2814686859513722c2c2a58a8708461b645bc8b8f08e225dc5bd8a8b140a23d404788ef07f623c447380370506096c47b85950a962a1c476809706a229d464e8d39170e23ac36e8ced168a343437e828d053226fc37c86fb134220024dfccdd137e0132545c9af19ba23842f4849119fa33fc3e3882f078e294e1c986cc937f07fc219454b9296155c2a587a290031f54400884a8243180c09043b582320f241d7c3b512ca0eba430cc1111de23c461386df0381023e47b88ed011e16dc47888ef07f606ac0d684c910c20b6c1c0846490c306ac2668a53137d205647780370dfa0a34478829915ca289c408c4a908c90e5600081d883c333d424f8a18811f0e542db88f711da23bc473803703d2025c3388161167607840bb84830292023c47888ef006e0fec47b89bf050612a41a68a5f1202118c2654803823223ea026cc1115f2105c20a87e7167e2d4c3f88419101a0fdc5468b3d169e1adc5c9847913ca23bc47886df1022309c6198c4915a6205c1fd8c7916b628b45c7847112ee2dec63985e9190633f467f8825110a0f1c1e4882914d6013450c89d1139a1ecc67087c710290e562db88f711da0e5424b8bb511cd0e562db839515c2239a1cacc9d18222e1c57c8417082a2cfc5a28b5315162a1c1fb8a8d167a2d3c35b8b9308f227942db8d390fce1fc420c880d11da23ac36e88ef19da34345ad8a2d171e11c460c8ad5186a2b4c407881711ce29d44dc89d10f661f1c248866710c22dec5db8395071633744014ae191da025c5704a8b8b6e23dc4768bb31772125c54588e6977323ac4778aa107f6239c01b85ad14ee) (ReplayFast.packedGroup 6 0x1eb464e88f7170e013457c8417082a2cfc3f38a0512921e9431e80a70eca2a1c53a846f11e226e44e88a8d167a2d545a887f10d6e10645c98479091a0cbc23681ff15962c542198139027a0a742548465088e1d8c2308a0e865f309c5c38611171e11c45318c33101e27545698817065e23aa248c8eb168a2d4c3f8841909222a1c39483f716b62a345b38b3d129e2d3c5c98a2d08f22e3c246847114c623b44738097137207a437987ad193a1e942118c271866203c4ea8ad3102e0cba283c04d06761bcc3d6850687ff23b405788f705b20a2c34e8067143e0ffc478469d91da02bc47b849705b20a2c46288eb14d21504592846114f21dac398453391ee23d447388c513b21dd447888f50b0e23b405284971546150453c88ea89231f044da87a2865f1dbc3b888f50b0e1d345ad87730f7e1eec66e86f31a7223dc5c388ed19da343453c89930dba130434985b7108e2d141fe885b10a61ecc19784bd0f8e20b424883b9139e11645bd8c6316d5141e3d287710ede276219dc8eb11ee23bc47688e70676185c478433b809a1b6c6088b8715f2105c20a87e7167e11bc5468b3d16aa1fc420c880d11ce14cc4dc8a75150e27445a886b7172611e44f288ed03d223dc19d87290c222e3c2388c19186a203c56a8ad3102e1a746318c71103a1b745ad8c9d1a7234344bb8b7b18da321464a8a6b047e12145238c910fa6218424887c7168a1eca19dc8ed11ce14cc04b8c9d11de00dc19d81ff07f623ec478433b91ee30445c38af9082e105459f846f151a2cf45aa89b914ea2a1c4e88b510d6e2e4c23c89e511da025c3f387f1083220340f4804d0c221da45c7847118322b5461a8ad3101e205c34e8c6318e21c941ec88f118c623b447b848302ee025c477803703d234e4676804d1a1a0cec66e83fb05060d344bb8b7b11a6158c07981f901d6130403b85068e4b23d42c388c511da0e3428a8a79098223c4283ca33027223bc26483810a0d1a7647a8587118a23b404b81e9140a1a74477803703d2025c25383510e4a23c234ec4c114f21dd44ec89ad05161a72392c1390b6e23bc14184c907fa141c1458aa68a6723bc473803711e214cc37c87250c7914ce47788f5006e23c402687c1140a14cc1ec83fb05061ec43d286fb14ee162c3b34ac18df226ca3b3c8f5118a145c35086031582258432d8ba6867723d450288ad0faa26bc4258a7707fa160c1418767115e1ec419d453391de14cc3d1825b07f60a0a3b4c8f5118a1b543f489d88ecf1d9c3b489ac95c7231428b86a112ff161c4c9491592fe127a1cbc397073a05760af891502b92b865468b3c94cb311c5bd45cf91ce00dc2e78a64954b082433c4a65819607a433c4617892e185a4f6c1e902722d224e6c53d14ed26162d88b9c926b1b745bc48fb88660a6414e82888e4b096c1fd828287ff23b424b83fe8bd3275456988f118f217a41ab8b7b16420ae44d089ce8d630dac4c244418df61be42e843ff976a2774220435991de00dc1ac83ff05051356362878915d91106498850683bb0ee449a83b2825302b45b2404d91ee1ac426a872511ce110450288f5009a0774379844f068e23c416c846d154a01ec1b1829f12520624094889f85162c42392c4d511ea01340ee84410d6223ac16c86f3140a28dc39248038a061e344ce455d8236055a138c27108361572392c5b116220a2c3f489ed0ae110a6409852916b62d9c36e8b7d19ba33b447a8c79169e28b45ca847913ca30cc6248ad318e2320c41288290d9e2e3c67e8cff08e220c41e48c19023e30bc64a8c4514d610a226ac04d0d62239c0ee844105b2281447a86f3068e23ac3008a370e4a135440187e906c60a2c5bb889f11e2233604c840d080a247449280e50a4a082450a8472913f16c40ee434787f211541a3480391ea013458881dc8a63080c0f14347868e07c424d44d58e4a23d4475804d0882239c35882d90de628140ee8a370c021a5c138880305161fa42c58b770a62106c44984731122211c04c88f107fa0ddc16c86f306c21034202891d113e18fc0f1816903ee28840af833f0072045c13983e906ba135447f8a0b000a2cc2401c1dd140a01342d886e88e4b23d4475804d0882239c35886f3140a077451b844f0b622c4442383fd100623c447a85b1140a1a5421f804b12421fa43008725119a0a2c2c386950c020b645518a690a4218fc22a81870c9218d403e88db14e600140b348cd942a11ca401c7e90b0e09c45b6858a8abb18043fa416781e603d440184b282530d8423682d9013201ec5528a1702020a7c29680f301ea12cc08c88fb0252249452f816707651106358844111ee125c0ee855d11d5212649280e48feb14c43fa455d8c0223d43f587e90b621a5450a8472888307740268b1111e90df64758cfd19fe187441883c5078e0f244928a71123207cc48a807106fa222c32d89f30c7509c6288827083bb239c35888f515f2105c20a87e7167e2d145a987f111d631e45028d0d11da2e1c05281e9083229d42378a8d167a2d3c35b8b9308f212342ae828b0faa23dc69c8cdd05b2125c5bb89ed16b628b436e8b8f08e2298c46686090c0a29a42908bb50a820774592863f0b1611540c385b704122ea4631843f0e4a161c02584db13262a1c4788c2700fa26e40fc8617186603a415d8c0f101e275407880f5124a))) (q (q (ReplayFast.packedGroup 6 0xbac2b3492b9922127a298c0970a61243e04c8a54865f1a64197490b94c630ca41ecc93093d205e41e85c28ab706a42ad465983e22b622bdc57b0cb2205a47dc4a9143d23562e3812491a71a542d784db087d23262d5890a917f1f0c54248b792f2194a112c2250442192c32986190c121122459c587122e17742f68374914318644508a82915f309c4788c1b0f4630bc60786df15352286124864900fa0c2a31dc60111b618ea424c6d9126920e60f78b388fb7024c3ed482d8a7e14f450a88b70d86280a247c587050111d623a848e8d9f23c461386df0d9d20ae2be874c902f194c4bc82508bdf28b42bc45ed8bda17bc481480d8096176a401c5030a1e14ba298c1e9026214c23ffc3f708f51fee624868e8597318c16541e183c234123fac8eb168a1b743fd47e787a601323f0cc0f0f451f6e03b80e88a3f1a6c28f47d7990a32523e3cb1d032e2c7a3d1c66714ca309c3e547718f5a2bb439ec9750e791d9e3e085390f451d965598b1c8ec726843e5472994661302384c01700262a3a1f9c013002a0fca382c6ef034a2a02043c7eb0c16021a0a7c011001e053a246c7ff0919106620c848c8def1ffc40644f18832203223ec4f108f911d627884748d5f2b4c40b469b95a631ca347cad318e110f621e8b3e882b105459f4479972a11e2312cb291679186646388f48433115410c460d8fea23b2081c97d020515c641c88f68a5b29dc4e0450b900623ca26ac4d511e50d3e351834e8a0f1abc47644d78a1623b2256c1a3161110d6478836d009215da1ffc72911d90f0e0c787d6868f1ce455040578706015a19cc481068d04863ed8120853b180c3f04165958623b2094c04b086903fe07f89da80f3162c03c40bb827a04a203cc3650ba20ebc301811b155501360268a0511ea0a7405d816500f10b0e01880f1030200f402d427187820f0c25941658de628e429f853d146e141a03cc8eb11e201e4202840d123a23d43b388f70faa1fa43f5828b053a02ec5d588e7009a28143008271068e1a7404c836705860ce420d858b0aca211c1bb83fd07fe0b84097811702be05940b4884887ff0d9c0aa88cc84e30a7430088f100f21014206891d11ea1d9c47b87d50fd21fac14580bb1756239c0268a05092e1204138809906ce0b0c19c841b1392211c10483fd01ca0fa607980f5124a059c52f83c103b90ce60c5876485871bdc3b28af2848316c43b1407980f223aa113c6190a2a1a54277412b81e2284203cc29d0b6223d43b388f70faa1fa43f5828b11e202ec5d588e7009a2814256858b15e60ddc267884707fa0b0c113804d053a239c05d8bab11e21d9c14588f50faa23dc2d887eb095a2bcc2c584cf140a211c1fe82c310a6216c1bb87e9092e15c412089950c261a3c34d86a511ea1d9c47b829d01762eac24b89950c260824478836711ce02644af848102ee2814423885310b61f54145804d0f5a0ce43d384bd074a229c1f48459121e077408b812b124a14b4075829f00f229ba1f4c8b3133a12e4312860c848323dc24b88f10ae20d9c04c848102ee159459689c90d061a6c35284d6844f0ffc1f48b2306ce026447b81a9034e251c170893106ba1d3c3d6822708c212e414f824107322dc21f4c5b10d320fa226bc6830f5a1e9c25e83a51166229c26b899d097218a4306c82b0e8d135e22c81dd0256249443f852d0072012c46442c38b6223d450282c30da223143008695087e026403e850f128a2724025836706ea0d1c07080e9000a06260c48166895b0a74306804d0316145425642c391ea0b0c4a543e996ae1dc45b684db12ea15f41f484b70e121c1439e44cf89ae133a3b8c4db16ae0fa42ec87090971184647a88c50c211d9e47a829d162202ea3b2c51509591c9612082268acb07cc0f48676817723c447788f501760fec14e872511ce00dc14187b1068a1592392c0bb11ea0a7402688eb0fd628e452b8a7689bf145446a41e7826604bc1ae417b9366106a0bcc93d19f902ee47588f103ce239c0b7817902f605cc14e88ef006e16c450283fb10861c94510815b13e21bf426f80c501760a2414b80e48e572e142bc46d1918a1a544bf46398d2a0ed63008680853322fc36841e791ee239c14e88f5009a18e451c809b11ea16c447783fb006e281442189e10dfa0a2447885390df20ab414b8299142a160c45781e70a5a12cc3fe83b48c7323c447a88ef07f6239c01b804d05061ec41a2879f0df618e42c58a5711d518e647788e707f600dc1418345009a1ec43cf8639140a013414e88ef11ce00dc14183450e561ec43d187c10dfa0a2414c809703fe10ca31cc8ef068a1ec43cf892b149d079e2d888f5118a1a5449081e70c711d8e34a860108e51cae47a88c50e551cc65bc87c48d57068c0ff86aa8e5723d42d886951242228451a429d91ee239c14e85948e231c644d187108e4b23bc502884307f61bf4142469d8f821b92308c961174d14ce1ec84c10a2a29e2127c24f0e99141e579808b06c90ffe47b845916e60ffc1d844918f1630ec61e80d50e5618b2238c5750db111be1c9857487ff045c252433b8f5a1bcc3d2432f89b6175214ec33b11ea013414e853311ce23dc47685870f5a0ffc55188f0853b23dc19d8b8711da23d40268af9082e105459f87e7140a1eb447381e90a0e0a2c3ea87eb0fd2124447681e90de6) (ReplayFast.packedGroup 6 0x1fcc53a8b6708ee1ecc5be86250dee2b1423c87c513ca30646198ad5185e203c3578125116a230446388070b7a33fc54d81890a3e125c64e41899a7223dc221835715463272092c8eb19ba21f434a843f0096245c2c386350c920a0446d807d193a001449480e906720622067c8c30e7200d439a85ab11ea21f41ea83d70796239c09280cf006e1a5421f804b0b0e177429f89f911a623c42b28adb01120dac37384b306d201c453940cf878e046c06789b514190496473803507960f5c1ea83d107a623d443e869511861ce439a85ab087e012c47b89a50e7623bc3798a9511d623c420384030792231c221874f08aa0e7c3cb8473142a0dac48683e9071e1f6c09243c991de1a5447a8917087e18d411a88db106e162c3628946873f22f42a540d58fee1c4a047c79908e500d646188f711da0f2424b8d390e5a1ce447a89c9092a32746868b8710fa2be420b8b0b16262d6c4758b450dba270401a86a1150e0fdc23d8625169e28b42bc8078806b23ac36e8b5b15f2105c20a8b4516a62d9c5be800b0fe62e1c5ba848d11ea23dc1e488ed092a125c46187350e7221f44e4843f184e035447886df1026012c2c385dd122e270466e8d390e5a31e41fd8c9d1a1a120c0bb873b19da2c2c589836b006a0a2c3f5858b14ee136c4238a87066a0fdc23d8625169e28b42bc8a6318663124357808f116a23044638807089a111c67f8c630a3e23843fa878b183215d46088b1d0f8e216c0a485f5073e297a047c8eb11e20dac2c386490ca201f446d8a73000a059c473407991ce26e4047403591ea10fc47886df184e012c48b89c119ba31e4686858719da08d442189c31722231c37e807918221b9c01a89e50c5a30cc62486af0a3e1fd460c8579145a2d3c593839313d620bc471824909f912462ce8ac90d690f261e488f704120354478848591da02ec21488ed0a82025c47343c981aa23dc47683c9193a23c430b88e68793230c47a887d11da2e1c4e488f701aa0f24478843f0e5a1cec05d848509b611ba242c0bb11d61b745ad8af9082e10545a28b5316ce2df400587f316ea12346868b0b16262a1c1fb847b0c4a2d3c24288eb06d602ec47a887d087e012c48b8587102a0fec2148af1118e11a411a86490ca20a2c534807d11b61154539800502ce239a242cc1111ea21f448b86dd1a72161c6768b5b08522bc446382350ca21f5432d8cdd0a8e1b3a214c1ab085111be39c873b11ea0c3c2c5838f046a18645788429835a13242a543c991da0f2410489cf11cd0f26476813f118623dc39d89c911ea21f421f804b07a20f5447388bd11e2188c04b81d8878f1ce4187858b1741035647b89c9170e23b447a887d118623bc60780d5092a125c3748d0d193a1f543f58d390e5a0c3c1e388eb0dba2d6c57c8417082a2d145a98b6716fa2dd44f2800b0fe613c463c8cdd1a720a2c67688f516162c4c21f84db11e2309c5438c3307ee203c23d8625169e28b42bc8c1913aa30bc35782810c32201c2268cff18c6147c4708a9b0f162c8415c846e878f239c4758b4515f2105c5858b130d422a1c1fb847b0c4a2d3c51685790dba230c3968b5b1372023a140c9170b0e19243288945043e151c2e18280846b23d42c389170207192411a865081ab256447888eb11de230c47b873b139223b447a887d0b0e1cd439c89a50de603543c88799069e28c42cc88470b16216c4298377125a133c13984cd0c7e1504104843f0ca2071c46d89070d8a260206acc9d139223d443e895911de205466e88c30e5a34e468688f1181e2e1c47586dd16b62be420b8415168a2d4c5b38b7d16ea279400587f309e22c2c58980d50d422a1c1fb847b0c4a2d3c516857918322b5461a880f0d5e047a06acc9d12b2230c4788c0f170e2d6c57c8417082a002c47586dd0fe613c45a28b5311ee272447688f510fa161c5858b13122e177406a8a6108f5035647a887d11de205466e872d1a72343460788eb0dba2d6c5b38b7d16ea27945a2873b0b0e33b43128b4f145a15e460c8ad5186a203c3578103027a309c61785e90c5a151c06a865b0852194463186190ae206b45784103981e23ac36e8b5b16ce2df45ba89e5168a2d3c516857918322b5461a880f0d5e23d443e88ef102a33743968d391a1a161c6768c27185e17a467e862d0a8e03540cd865b0a0610a43288c630c321d4c2268389020509ce1398464823f303c60c8c7911d61b745a288ef19da23d45ad8c27185e17a467e8cff106220bc1e483c7023e0e4c40d857510521e2c3e588af0d36320c4428a6b090a291c24880fe92b323c44ac88ed027e230c47b873b139223d443e83d111ce188c0f48721041210fc02588bd099a077a4e7c0971335272646185b50b5a0c3a054c8ed035a02a42a04235843e08d24e0c441135d26d634a81f30cf126ce00288da8ec71d8c64881bd036a16724d6c209153a15024d1cc1b0aea1e2a4d0cb4f145902ae055835c9187014402647f591e2309c36f8bae8bef12dc2fb86a480131efc46186a300110a0654d851e846b1cfc140823506e91e2e5ad87f48ec732445338b890ec61e2a23ec03102ad11ae23e846a92ff1bcc423469d8a721a724bec07101d125e626685308e33045c25444d589aa142c1ba457b8d2a18042bd41eb83d61c624bbc6dd0f89257e23c848c928f071c389493d8446)) (q (ReplayFast.packedGroup 6 0x15940fb8c0f13ca002c3f9848d184e30cc40786af003626e464e8ced1a1a2474617821909062e14239818904121e2c49487a300e205e428f4219806a23c447a8409140a033c09381670faa013447b8a390e6a1ce420d85650036211c1fe889d134a1e841b68cdd0e5a31e40368c9d1a7233b46868405123a05dc1f4828106da0df410c81788503147c54d82b9157a08645384253806203c402d421b880a05dc5c28a2309060fa450d4219975a01c41b741f7913a247401b8b4902b605a4494807100ee128c4b184c909f5075601b83fb026206fc0ea844704320d3406541e18516210a0c4caf914ea27420c3c74b130e13f2093c7e7009b28140678127009a0ff41fd88ef0b6225fa0bac739083625fa0b3c7350e72271a0aac669108501b639a873908361662026c8e700da049c01a88f111ea1f5420688f7009a1cec50280cf0e5a1cd439c841b0dd226bc47783590dfa1bec53b8795006e0a345218aab0aca0a5c1578293055a05d2036c8f7009a1cec067803511d6180403688ef006e23c448e840d06b20a0c47a872d0e6a1ce41a6841b06d6055437e86fb14ee1e5414686e70b1616142b2829302ea267a0aac8f1009a1cec03688ef006e0a0c50280cf0e72049c39a841b069a00d447a8359081a23ac3008a370b3228540aa85651522056c0b3889282eb10b42ae406d940a033c0268739024e1cd420d803511ee23ac30081750e5a0d8c19c86f30b321cec0aa88f500da28dc46688f082eb327401a88f711d61b745ad8af9082e105409386f3140a033c02687390e6a106c2cc8b4516a62d9c5be86e90e5a31e469c89b900161fcc3008cdd1a1a25ac47a8ced029228e454380b10aca0fdc1b686c7164e2d3c5168479091a05d450280cf009a1ce40938735083600d447b88eb0c021ba447a8a390b160ddc478816708e610a42984175981e2794478891d080a103434a84731126025c1018a7500362274292805d13a22e2c0bc83e90f66115424d83550595059e34a80ce80db23dc026873b024e1bcc50280cf0c02052419c8697006a1cd439c853908361ba404c889111261664047858b113a05541bb8b5711e21014206836104e6133431f81e3141605d40fb800516c20cfc4b7835d053601b20a4c6970e6a1ce44d28539117e1bcc20d86e90f4225fc2c587bd10b6214c5ab88eb120e180434086831206229c45a8651141620242f24127806a1024478412591ce29d4581411f8c121502067c03511ee239c2ca401b8036006400e8962817f31243574051961e1b74475404d80a2013203cc8eb0f6e1b745874035806a01e430088ea8153237c4214079970e23ac36e8b5b15f2105c5a28b0b162623d443e88c3006a086c39a83d90c060c3c48d8a8707ee11ec3128b4f145a15e405488f707a61cb405f88ed092e327469c8d0d00f102fe1e9821b11ea21f44e088ea815300d4054860111d502a647588f510fa230c01a821b0e6a0f64301830f1236049453b859911861cec01a8609088a23dc57c841716162c4c47a887d043604945c388eb168a1b745ad841516a62d9c5be8b7500161fcc2468d0d0e5a23c4613818908b2318c66e8d39150e0fdc23d8625169e28b42bc8a631866203c4ea8529015208244d68c9d090a047a054c8c30e7600d4304844511ee2be420b8b0b162623d443e821b024a2e1c4758b450dba2d6c20a8b5316ce2df45ba800b0fe61234686872d18f21cd41ec860314ee0c3c4788c270886231c0c4845918c62a1c1fb847b0c4a2d3c516857914c630cc4ea868f101e14a4641882508aa3374231818706d60ddc69c88ed0b0e33b453d89170bba264c025807d019e29cc09c80a9193a1e4413980af069e211c1ae8541143e0cd40fc82bb017e31e443e8263053623bc607830b10b630640938491185e158c64a8a9b090e31b44318c7f0f9e1d8c0f040bf911202fc47340a991da00d446188eb019e04e439d8609088a23dc57c841716162c4c47a887d043604945c38b450dba2d6c20a8b5316ce2df45ba800b0fe61234686872d11e2309c221818908b2318c1fb847b0c4a2d3c516857914c630cc407852913aa115466e818706d634e4676811f07f6059c22a836b184e23ac36e8b45170e23b45ad829b09920c2c054812703f2158c52f85e9029230bc58e89a282cf1b9c0b388e683131cd41ec89c0824b049430088ea824b23b409f80cf91da18240ef81e911cd00d647a80cf10fa00d434a88c30e721cd42d58d0d1a721cb457c841716162c4c5ad88eb168a1b744e08a6108f618945a78a2d024a2e143cb808f0af22a1c64e8078824b04944618739006a1cd42d580cf0d2a239c01b88f510fa27041fd843f009623dc0c4817709062eb40e981c9176e288408d8149078e1bec469859907d2037a0c4c8c30e7200d439a85ab019e1a5447381e911ee049447a887d087e23c430b89c107f6012c48b873b03120ddc37d853f11a610a4058836d012e1664129418991ee23d41e3818908dd094e47b86950b0e28ec2218455118e11a431a864911b601f4002816701d1062608d88e4824b23d4067887d006a1a5446187390e6a16ac61388f11a1a161c2ee8d3911ee1cb463c873b19da2be420b8b0b16262d6c20a800b11de303c588897f102a0a2c51c858b07fa216c66e8473130a234c4758b4504a62a1c36e88e716a60dac4dc80970846) (ReplayFast.packedGroup 6 0x2c7420a841715f2250458f448587fa219a1bbc69706ed0f1e1e388ea831b0634242429384c60a4a12cc25911e519664da88ec8c771cb441643c993ce0f22023c011008d14964f385248b4b18ec47540c1915a0302295c37b0516277c29545418fb21502216c13f08590a0e13b8282822b003c08a416784ca059a1aac3550cb1137e39984de8ab71a7c45f429990f60a62120c24111d9022e397808a879b169447642d585aa156a129c0650799027616e81ad013a23fa0f8c1f104a519a645b865088bf0b6c22f40e184120382165c36d059509e613c88fc815702ac476464d84f62a4a289c7330a25063e0c7870482b7056c570464b803a00644f546238046007c4f5415f8ee223ca027c3b7009e057a030c8e701de0184066461f955e23b2309c6190c3d05a647685a702d118360b488ec8c0723c437e8167149917a61bd88d0809f013c4cb45e58e5a1a722d2c613132a11ca237c46f108d168e42b803711dd018e0318a248ab7018c2ad457791ee0b642d14563920e1804452455d802e0044254846d0605154642b85de8a972c9c2f58ae088531f5421445418d82280a298c2491389052647788f102920ab41464525879215e2207c231081d147e6498a468a33082c083451780ca0332148c707052113ee1f68ade89bb03bc4be43f380ee0fca24dc8ed0d061a3433d44918966173a242c583119105be0f9853482db05bc0b682a0890311b44e2425386aa094a23bc4dd08df26c44224413845e11ba1bec37d0e3a104a237c4c908c9117e1c28622887f239c1a88080885b16dc214c87510950fe647685c90a8206b41e843e994ee2bda1ebc35d0992011a0a3c6031741011e0a3804685e31bcc3d088e700ca0bc21eacb4f16d2253a1e8c8ed03d21ca2177c05900fe0bba1e6c31500e203bc04843cb87fa217c0af43c994c21f8c5898b2716a219bc49a88ea84430d0c487421d843a08844ce43c78d9a25da1e0c0cf08f104460778110877701d433643b58472222a1d1ca87137227a21cfc8f30e72220a1a4c34911cd0dde300889281c301f42a880e080a705840448052864b12fc48f42d7897e2254582425387f2117a08ec2d704ca23ac13b88ef11ce1bf43d6839f0c7a1e7c34283cd11ea0a0c04d860106ee1afc12985a7064a0624300804906da047403e85870d2a2294324833706f90e7e16b87390e6a169447586850c0218e41bbc36b0a72012429e809b0b4a285408e838f06ed0df6483871f08250aae29c82aa820b0414151437780ee1c1a16bc2d711ed03f607280fd09650afe15f899086df12cc03e80ea86c70eec1e0892486b312cc1b4806901d50d5e55883b081fb03f428c411d921204721a7c04914362a9407242e18aee03f607e82a085af23ac16b849502c90b5e1bd88d08597092415042b991ce0a5c49442ab8d2e0ed2153c539166d09ce16b8272853714a440d429786da0d9c0584293868a0b84487429195260d72068c0f701a10a0e37e826514561e9208ecaa501c1045608a811d0e110a0629e8a5684bb1f0429c870284b312e425b873c84a72444477421b841215fa10cc3bd074507de3d686f30f49075629f853d142a0c3c53b86b883130124105813682ef1a3433c41758c96266432641738a2e12dc36988c50eed05c6234890082d31a14577867682cf0fc4348415b8d8e17ac593410781de0aaa06cc0d9020e0a8a0a4c0d9020e0a9a09bc36b0f0d049e1b0833c819f2d145a7884911d502ae33b897b0cf100d601a88ea80db2de423c404d88362a2a01ac8e7024e1ce40368a77006a23c447a80cf04b2106c30087eb1556046c02688f70de623bc1fd872d0f2a1cec37e817706b200dc146856506d60abc14982ad085a055a036c8eb015623bc1fd806d015623c4477826316ba239a055ca05019e00d447888f5081223dc026806d092e180451b81270e7605241b0891d081228140b88133026e04bc421828b04ba09cc30680aa829305241fe884d04ba05d20a4c8e700da23c41b08a05019e00d447a8409089e013447b84970902180451b8127080a247439d81770292210c04c828b04ba09cc30683e90fb62b3410481690cf227c40f9802b137e057a0a4c5bb061d01b601a81730292239c477803511e2102402688f7140a033c09387350e72106c42383fd134a23d40b38a390f420db43ea806d0c02101439d817706b2159401b83e903ee0a0c0ad8507069a2a4423181d4829300d450280cf009a23dc093873b11e2102469c8b450e6a1ce44d2806d11ea059c51c8a37061e1cb463c87d519ba309c20d884707fa1e841b68377193a1b745ad8af9082e10545a98b6716fa002c3f98ced1a1a24744b588e702922a1c4dc83f70d8e2c9c5a78a2d08f2123410d85790432298c0b8812f127230cc4948189101e275403880770f161abc1ae88af08ca147c148825302f108665a2803512d62be450280cf11ee23c4204812711ea052454383f70d8e2c9c5a78a2d009a01b40b387d5134a28e43d0836d0e6a1ce420d884707fa239c10d85790dba2d6c20b841516a62d9c5be84790c02159461381f7181e27946198c1913aa1b745ad8af9082e10545a28b5316ce2df401a896b140a033c47b88f10812049c47a8149150e0fdc3638b27169e28b423c872d02ce1f544d2804d14721e841b687350e72106c42383fd1a7231e466e88e70c02))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc3f144c796aa2d4435b415b898e105c20a800b168a2d4c3f886f707aa29840ad45fb96b61b742fd428d846e0a32427c00b16aa1fc20b1c3fb02c5131e2638af914c21f8c20a800b11d62d145a987f10dee0f542a586850c02261453a85390d9b2a1c4dc8140898f29843f1841500162e1c27887f1168a2d4a205ca77109d02ae0f981e90155014636680508403131c2c185dd0402102a45bc5cd052122be29e8a1514ee280a424c84911e1227627d8290877701241dd47118e2223ba346c68d0ac50ed61f6815c825f045c0978adf076a0572188c31111e5225e33d84b286230c444aa417d917205f2084c24502120c1244ac64d07ad224e04b81ff020d0c9647982c7064921165c688f68a5f180434188448a07140c32d877f0a5d222651f88f68f97299461387ca8ee30d1448743d786d615a20cfc157032617720c5c19f0316065447685b1142a1dc2017c35d005e0f5a443c8c515d5220e20a8a610fc521f64768a430a0d0cf62c388f4815f0d9c05782cf067911ce04d880308e5219e4368853109d213664587851919203e61388f1004e204c27589e48637067418d4797962a23ca2acc5570ab217523acc0f1007e03b2395c5b50df626f237ac4cd092a1ea2324c30b0eb201f430c86488d83050c476457991d223d22adcb0b0bd62142268c3d516e9132e224896709950d361a685ce884728243d9432d88da0b1c46541cd8b6221d442741bb8aba22620b6c5b11529043654388e71372108a031c32d01990156163835d099a018a013c80f184e30ca007caf9001e2a1c1fb8ae10d82009c4b581250ae9009e0078a8707ee2b8436088e71372108a007c00f14c22b8430487330346050a007ca6115c21ccc3978579170a07340e188f10c1223d4360836b0b0e23ac34c88a911ce2be42d888750f2e18244738a6115c21b04399800f11d62d145a7884d11e223d43978579170a072c0dd80550a72261434388750ab616c434c80270dfa2364264884711de0ff4429801b0cf6043405887a104b629043ae40278c12239c5308ae10d821ccc00788eb168a2d3c42688f1004e23d43978579170a072c0dd80550b620dac268872b0952091c0b6889708ca058447988ef00720d1c58886f50b151e5e58588e90bba11ec0258575163a01c4330410d8aa61ef42b1405586d62be4383829105b6091c42488f510ea16c402a869911a62484474879700960432424c04908120a823cbc8f50d42161c30c858f020614442c5456986ba12a42b4455d86d601ec123855c8b67298423d400f801e005c39544e380920d9c494407181de01c4076402791ea009a1edc8750b62138a0a1c5b10f2d009e4338027012a239a013c84910ce009c2d983db05162c440a189ab11cd21263998a6115c116ce02288f0804f21f4433860911de00bc42488f1004e02ec2d9879690931ccc5308ae087b71bf4145884907b620aa43ecaf9150e0fdc57086c111ce26e453a89d08d63092435888f090cf0e04433473391da2e1c399857890cf1cac5308ae08e571334433872a90f713741b4410d821a0a84471840913d62c2c525486791321cba428cb13164d11e65ba84790e662e12426c1ad035228b439546c191d62d1406785790d82068c5c2484991da2e1c2bc873314c22b82322c8f301ae247a321c6430c8a17522b3ca770b1620aa064c8f30ace1ec406446ed81961b5c376447d87da066c23e40818196020402944af91ee124c44c84ae8e9323d43a489b10e9917ee5b38b7c8aa31bcc2a845a390ae168a2facb1d163e17d42fd8902908b1a34340444f8de6113a276c85909d91c9637e8265135d1bd637a89bc8b47168c1fe872511dd20c61fe83f1109519561ba88db0a1e1952392cb43106108ae115872490630ff42d18284905f21bc428884a905b1e844d4879e824316e4090482b8b6221d4421474b90be1d2a40fc8ef06a200dc443481987d610241f14807846609ca401c09711cd1fde2c58aaa8feb08b439247c593a22d143d98a6102b6033c4758b6f0f89090e116824284df1164137817f09d21f9e08c836882ff08e40bf475d91e611643ae47d986d2222c0188a20891f123c47a41ed83da078a3e7c6dd161d1e8e01085168f17026404d879c8f0f29641ae84a908cb08c4232456d823615b459c47718d2a291210fc651043e19223b1c61915e113661ba898d040a176a25ac4d90bce12d23b0c83110551d4e46d84b710060dd2045c7e901151d2e379873a8e7b08241018920808f1a1451c8984805b028401680468c1b1be437d860c8e77169c2374187830e23d2376c0810dda0a1a138c27112491cce0d1872f91d62d144d0472991ce03bc586471f82622a5a389c1ff0f0d1c26396833a83b7082434a81da8b1f18642c789928e0b1eac48344ef89de143c4628587158e245c1ba881f0da62062374c8c504691b3e47b88e708b21b3c374864d11e11ba61638495099a0fcc53646cf858a23c2360cb5b0dba2d32348c8f7099a148a1bfc7070d2105f61ae837f16c1058e0be811902c5173611985cc8d731d841ae40c98e6e019c064469f90ea1c02338c8ed146619c234ec20904060f322b9c5b1085102e62cf8428816b02d405c82ec843b23cc2b3821d0ae5088616782208a2f239c259851706d105c623181708cf704640be815c8cdf2a2411e82848cdb00bc044443d887a) (q (ReplayFast.packedGroup 6 0x1f4473875f0262180437985b116221a5423b8a390b1622941fe84a11366225a096c60f109a0c1a07fc0ff11de23d437985ec81ff23d46138af9082e2a1c1fb84150bf62e145ba896b024a24dc2f7890b0aea203c47886dd16b634e463c86df017e33b45a288cf161e306c3f28c2f0d36320c411888501fe1bcc2f640ff9a1a31e443080ff093e08fc0968a47193a2d2c2f642b385660b0a2f6c82b14720902183c5ed0be509a6134863880e701cc18a83068d7300b44798351058e0f2408a875c8d0709e4403805711321ae2020c4a300820da231cc03707f608c45d141b38b6218e20b1c1e9006e058a0bbc68302ed02064738345006e0fec5a480a30101008e01180210ee106c60d881b30b8506e60dc81bd0b8502de05b8160840b1b6447741eb840a07aa16bc8f3058e0d4401b83fb05ea006c16b48ff858e12fc183417b947a05ea35cc0a30d7123f6477803706a208ec40f89571665239631989cb1a7105d6300850f0cb605d22a5cb5b0a96059457c4591861e1642471c1fd03d2200c0d181e288e311c438748e18f9631b2293cb130a4d237e462857e849f241c33442298452093a3dcc1a310061ee2019c8ef04c60acc0194479826a11e2017c057005d233630585b90cf1005e36e806c802b0b1c00b83810029232e02b83c9002200ba2f4c277092617a2091c12303b9232654d869a8cef026c4018676810b021417940e181c2260a347c90b0d1d1cbe60c872e918f24dc23848078702201a397c6ab0e5d230e1c18ade909f09ac1f142f591e608ec22c82f4904b1594446481990062e121dcca5907710f7614585b707ba210a3fbc3fd07da177a347c7fb13a61a3a3f7c72d09710a3e11d828e89af306c61387e5185e31b434d8c85104a121c64a8c970db631e463f433191da14e426b431b87da19ea0c0cb1d163e1f1c18d89ea80b71bf41b683310f3901060c0804100b5114e2318453088d1fae2fd8b4707a91f8e4018a1a8b1f30642c745f7809617da23cc37b08f11f66182895d06151f361b2841b15551ece1018acc8f4f0dec3c041ed890607b23cbc8dd0ca9199e60d86668f0f124c3ce421990e62a120c8c1910431170e2e188ef0dbe23c23b8cabd11e11d862a186ae8ab7137c2ad8af880670d1401946c796161b1a397c68f0a87309c617407580ea012425980930a850ab6156849511ed1cae47783eb0d790ab615681a311ed1c560228432855b200c09f871503d2239a146c8ef055a0a32144c8ef13ae0a2235ec8ef055a08dc14445918b221af41b2457791ee11b42bb460787da181a327c1a3162d189624a837b07c5172e37d87f714ed05d632785cb02e9099e47a874d04ce2cba26fc4df164e18944a185b28e3723b42d884d68e1f23ac36e8ae68e1718044fa403380660a1a293c96b164d04b6293812c8de31ef43d587a6863f25ac467431991160c6418f8a908ddf2d1402845f7809217522d7c77d0bda17da197c5af065d1ba624980b0885f012421746d98d921eb438d425f846e097a1d9c3b712a20eca164c2c906ae248a366cb6300d90fde1fb8b270c4a250c3ff46c7917e2c4c312855b15f21ffa358c503126e17ac57c44d18fde13422bac575082a1fc42fd88c2869b0d344734141917e0502347cc4b0d1d1a6e625869a8d5f312c357402794c6009a355ca63186919264f280268b1f279461a443d887a2d4a2bcc43d16a9002e21e800a882b10545aa4575882a002a2abc9d10db1152e4e887b28a0727445a844df94c21b1a265ca610fc50fde1fb86c6898f1f3447a4201840223d2246c9270c9111ee09887d8808f180402344138dd223d2057c497015d005600a841288f3099440c43c989921e1a1e3c3c9078d06360d2818c88cb098c3b844198daa1ac2130c26108c9099e3b088f4805b099c01643c188da163a196c9cf11d90a4e28785028287132c47b408b8de2022a08ac1450229043630284de819f29843f18415019e25ac0a18af915c2213c196810d1006033c0868143052623dc0ad8c110782068c3dc84950de616c447a8b1108de1fac145870f0e562bec3cb43c1828629843f1841515c22d5442785fb0e5e257a196c1250aea131c1e0848c852729843f1841515c22d5442788f70d9617ec397895e82870a9c0868a7514c21f8c20a88f702b63044366854b16aa050c2fd84ad0e9623d20a1c8f7019e043453a8a610fc61054366854b109e080c04b813103d2056c608848d08f2078c24a874b11e9043653a80dd0c0216c428340dd970a29843f18415150e1b344dc854b109e10643008b75098e27444fa8af8819f29843f1841516162c4c2a5884f01ba033c47840dd970a10645ba84c7021a18040a140cf94c21f8c20a8b0b1626152c5aa884f118e23dc37786ab03d200dc4018a610fc610545858b130a962d54427815b182212b414980cf0de616c434c80b10aae15e2067c8f3145e21fc5a280dd07aa033c37985b1105a1c2c23788f4819f257c067832d0c4615d459b847a819f29843f18b0b1626152c06748c78bf61cbc4af447b95f211ea377ca610fc610545858b130a96213c08684c7019e257a355ca610fc610545858b130a96213c29c810d098e033c4af4293817607a424b86ab02720a4a2a0c6ef0e821502268c7f109a1220e4418b87109e2d5420c8b75168a0f52461cb75083113462688418917f) (ReplayFast.packedGroup 6 0xc061dd88f7060212540b242d79492338416b89890cc60a8c1a0846a8603006c4788049077623cc27c836b060224a21efc96b10a10f4e151846a877723d43a588f111fa23ca1bfcc7f03621fb205ac96b01690d563cd860c868b0ae468284750cc60a8a1a0c45b063333b4438430799c20b5a17ccc9109310bd64328d0285db286443542d7943233da164cc85192d0b0e64188228583320c64b400b80161fca15fc00b0fe10ae669c87dc854b34e43ef42a39a721422147c79d05f21e7a143c3410d1909e62c587cc801b003447d4275919a23b2138c7790b5d05de300817682c704c40b1426b858e114a0cac37b11ed06360ca818c80bb11fc02e40ff81fe23b20c8c3f50321093e1158556845f1a3c478422b89be140a102c70b03dd05c6343885b0e2d00f6078803d01bd050653a85028243048c4aa40b78466226205ac141164d027e04f827911e60b3c1a1805708b229640518931045608cc05a808305da222c05b40af845e168a021c04311ea048400d80af02e223d43ea882a815f0a0453b4043808623dc4798343040a1bf447880af169508160b888f50faa20aa0fec529103907c61fd828e83df2be426f4171808605c447841b38d0a2e6a021c04302da23d20bdc601049d05be24a87b8820f102441687a501360db41dd8707018d03f629c809b020d031e1b680fc808716c447a812111de180400d804314ee273414084ff0aca23cc0338534808723d40218875135d010e02188f480b314fc51488ae808723bc47882650812006c09a803707e20124090804303e627c40b788f30e5a0a0453b81490c76222c3ce882d0f82096c063805902f61a7415c4043803623c402181b311de00dc1328351131506ce0f888f28087006c47b88f1024206cc477860100860994500822f03de1a5433c41b391e60a0453b863b036505be34281f311de0d440b78065117507c6140817a83df12544bc41ed8f8214e42898a770dd1061629c87c10b7221042dd8a290f3905c62f488f6828b0b2417a40f591de0fec35e80f4805b2d6c36e86cc8037006c016837b11ed045616282908037006c01688e711ee125447888d104ea09ec4bc40f5960e0da2069c8ef0126287413580d30509037660889708037059400d405d87de0d5200dc0ff0035010625f87d88037006c47988f7005a01744738135063607c416384f908d203d447788f502da00b4473801b11e623dc1bd805d026a0b1c1f684590622225c120809b11e201241b587db022204bc1bf401b803600b447b805d08f223c200dc01b11e100be47b82c709f1006e016805d11ee0dec301813511ce0c6c60788ef13722be454383f7048229d4281809b0dba23d45c28409009206241b584dd0bde28e460c8b450a962c3c3f0801b19ba1b2442b812103aa081412481148037239c4dc8af9150e0fdc017824114ea140c5c281890bde306420b84150d6e2dd4355804101ba19243b08307193a29ac11f88f511ee00b402e81351472026c1b5804909ba0c6c3008ced18f2286467a88770b6221d434a833d0cb2006c0bc8b8b1a0a23946808cf119c2291c6488c7f18da318c16384f9097e228208ac2bf054503d64798459058e0b5c1a8823b03de1d7432282c1058503ce57c8a8707ee2d145a78b85024a11c202ec05d06d623c202ec05d0136090202ec8e7005a0f7c1e98111026a0c6c1f688f11092091c0248245054a222c3ed815d022e0a42017c02d11ee17a4478402d91e200bc07988e711ea23dc02e802c81e70594017405d8faa21d4276402d8e9623bc40184c5054e1ecc024836b040603bc07880f301ea24a403e8077005a1ae41e4875f028a04540d58a770966128c0f6873b048a08dc1fe82a3081a10141388a5f077100be47a805d11e205c401788f311ee11b447388fd089a0a2c588417180ba23c4473818901ff16c419840c58f7a1eac3d0404198f205c201cc8ef07f60a3433d80370082128c4b180c5050d00be07f853900ba23c447b81851006239c365803905b60b744448bab005e23ba01cc8f501fe14e434b860111e2239c4488377068e00e40fe81550df21bec53b858b0ada1f320fec03911ee0614478805d01fe14e41bb88e711c6122c40186970c02224401b81a303fa07b423688cb02c6006c0b0809d063216fa01cc0ff030a239c1a388ef0de600e20c2c0ff0a721c6a0aac36d06c202c207fc8f100ba0624473405d91ea03fc02e88f111ce0554479834511f9055607f813111ce0174300834702aa017447380ff068e1bcc01c415591de0fec5db871f023606140aa43458de61a5c47b85b110ea00e42cc8511078211320aac5390d2e16c443a8587130a172c0aa85e109b6162a01cc1310d2e16c443a8587162211bc51b87e90b160ff429684db007217840c28a2082e322140b88c82860f31e4411881b19060c5c631872e837f21d424741718a861a6a07fc05d0c021b02040c8e711de00dc1fd808104c60d1436b405d91ea0c1c478836b009203fc401890900ee080c02e87e3037e239c47981e903e205c20dfc8f7060e23c41b5804901fe200c4848077040601743f18483037e239c0b8c8f711e61164163813101e603d4188888b112e05841fa802b02e215c2183c8f101fe0dac0248803121223dc098807711ce127c18388ee893f07a405d8b4907910c1e47880ff06d61f8c02488031212))) (q (q (ReplayFast.packedGroup 6 0x1bcc23b401b99da2c6200cc8f70042006447883ed003600743e0872d0506102409a837b0c4a17a446881ed030a182c283401d8042006400d88f7003a082c01688f1026a0474024831b07da015c32680330092082c39687ad0de6041a019c8ef04ca00dc01c828d01de01bc07e807501c6223c3598372805b008447b85e911e100760108043003623d447b837b00321cb4300802d006604d41f6867b11e21024024805b11e2012401084090086006447a802d00660fb409a801b118a0a0430088f706f61cb401b816704ca052c23f84950912013404d8bab003a180437c86fb108229dc13c85650ad900763c58297142620b41658435160209f43d782b1055e275c0698a5f074a045c00e8689076621b41918826809b008400d88f511ee0064478837b02ce00b401983ed026a00dc13282b3081219ec026814901ea12cc02c80430042006447a803307da04d433d88f104ca102402681490966006c47b837b02ce122401b814b05660a0430086f90df6210453b8279071e046c2b689f303e6060c1a7806306be0d6452f840f0521016602c836d123201f4368405987da1cb43c387a514721ec43598a9900c208f4148838f00b1016e47786f301161c245d58a1515520db43dd87bf013628e42c28aab10ce046c02d84b3069e1a1c332817a80b703643aa8105075d0136478802104ca006400d88f511ee0dec0b38049081200b401983ed026a19ec300872d0f5a1bcc045870917560ccc55480c7086a0b84104827f092100ce08e88f0805b23dc01085e911e1008600c801b00421f0429c802d01621be437d8aef0e5a144c51e86fd0ece1ec42f288ef00660064010802d00361f0429c80b10df21bec577859a80670fec01b80ab111a0464376880310f900b600c801b0042179447785390c020a9c34b8377112209a404088f08043006c00c872d0066007c01088f1009201a40168519112601bc1058075013602544948bab052e0dcc02d88ef0df21bec3d88aef02d20fec01b828504620d740f38b4903e61c32016c069193a23c40248b6f150e22fc4dc8d0d0036006436d804319ba2d6c300896b11ea01344778c1111fa033c36f8c6300d6026c4018819036608146138af901e61054409812502822d142258c190bf614a4467802d18da1aac587822f0fae218426b8a6b0fa60b5a035c03302220dac4784069806623c404c8367022100ce019818911e1019661e81b10dfe096201ec4e108761212019c01b003223d4300828111e20124019804d11de0fec01b8069147a00f42e5811b111a07cc032867700c610ba034c8f511e20124019806906da019449482030bd901a600c80b1147220aa032c01b11ea01f4368404d918a0a04300872d0de6022c3848bab08360db43dd87bf013628e450a846f10ce161442d890701c205ea019c8f511e2006400d82810c020134477803307f600dc131828d06d204640b180650f3628f41aa882480cb23d4478804d11de00cc1fd8263051a0da40b185ec809b006c462801905021804379808b083611bc42d8853009a1eec3df8793120e1a7429784e30b821a94481807d0e8e2a7c404880b10850136379801900360a04045841b08de214c42d88c50c021cb4372853f142a013413c858510e601a4104806500c501a600c87ad06ce026402486010036138c072807d01ee260c32b837d156a241a032c6270cd1018e10482030cf100f637d86f90502296a00cc019032a23d4479801911e223f41458b10803323dc01e88f111e623f400d8063003205bc2f4825d0e8a1d042d58330807b006c03187c10a7223cc47888fd0de623dc22c803d00ca01ac034806511e6018c29c801b0f820c0447888fd0de623dc01e80190686027c042406b862a0bc2034c019003623dc03288f300c614e43e088f111fa1bcc01e845900d204cc02b88f308b20d0c04182331132028c03581e680d30c54178406580860c04479801b11ea23dc22c80630a721f0447888fd0de600f4066806504ba1d143a0841b08de0ff40348063026203fa034c67b08f603fa032c8f311ee23c4341801880c700640c488f0803323d400d8ae3003100f61678a40803b180400d879d051e12f4143849b00fa200c5684019860223c402188f7003a0fb4326801911e6116401080cd025e129200cc8f700860c04478801d11e623f409a83ed0de6006c47a88c5009205d402e831b08b21804259807f0a7e14f404d8a39007a00641a0809311fa04d41f686f300320d041a5806506e2018c3a08a2904f20e3c08d88b709d205741d8806915220b9c0b58090812703a4090806905a60b9444e407f860223dc478801d0bd223cc47e86f30036017422c882d04b608e400c834101260b1c03f403d91ea006c462860106020da44458003006227cc13c8741137600f410d837480ff23cc03283ed026a012404182f3046601fc19583290522045c0ae8a9106e2083c4944239826a0c6c1f6847b0481048651c809b118a0394074820900fa0bbc4c9823d0b0a016200ec8f311e223dc22c801d060223cc47888fd0de6048447a867b07fa16c4237401d8776007411c8324877723cc47e86f3009223d400d84b30da217b403e88030ac1048647988f111fa1bcc47a81310bd903364798239024102164798065010a03321a0c01f0f450c0615388f711e60b1c30086850602082410185a70cf1) (ReplayFast.packedGroup 6 0x410489ef098216dc09c813d08de01541fe823307620d5c5a281510ee219f458e8ae7119e163c58780bf0cce20a40a4810701ca050453a8424800323dc22684690c3204bc0168b0b01ae2a1c47786f311ea235c57c87ff181e1b745ad800b170e13c40c486c70fd62dd4324858710ea33b422c82c719ba025c18b8c79193a0f0403e80850c1218141f984450906010400087e914662a0c3fb80f90e7e0494124817f057629fc3ec8c2707260efc57a856f03ba02fc57382e918ca0982020c8f510ea116453d83d9009611bc07484dd07fa03c4492826f01b21d3408c8249008102165858a870ffe1b745ad800b09e2062436387eb16ea19242c389b9062e31e464e857f010a087c2e18765157e15bc573858f017e20a4431816f08d60a8c0bb8b1914d6041c464866714ea01e206bc02d11ea21d447b809711de1bcc0f480d7089a0f741c183810982015401580da81af1a8447a858710ea18641e085110a92153c2a98a7b04ae1c0a034c8f7058e125432682b880bb23bc1b5809711ee0b1c47a88750b0e2a5422785b7092a1ea402e864d133618240d581ad00d207641038707048e0f9c06b42f5950e1b1c58583a301fb03f44b6856e85e7108c4dc408584a602144f74083805a2c2c041403f807e2e62178c8ef11e61b243d688ad10ae1bcc40080c10b5a0b9e2da82e685df215c0f487d5085a0bba0c8c19112490bbe01688750faa161c2a088c5012e077c16981db0c1213ba060c7d501810b9e187893c85cb07a409f87a903b62372170c7ad0fdd020e5c38b75168a020a16bc03f0a75079e2cf887503cd05263e78148818f137406389ee85a716dc29942cf970e2b9c5a2867c8597161c477885f098a0ada08fc8c50b0e143c0798a79023d0b161a3891b0b150b0e32d833d027e07a43d481db0c1206b40d58653043e1c1c03e8619121a0f5a15fc23d0d8a117c1ba87210412245a15bc8ef0de61eb415f86c5056e0c3c15e42bf86ea136426942bd91de0bac0af42b9858a1a42159c02d03d21a7c04b81da85631a4c27a42698f9e09aa0c1c2a304d2060a157c9eb08490a9658d80388533044c1b442978af20afa0cac1950af106260c4857884c30c5c63c8971045e0982147c8c70e1d031643a80c483cb29ac0f242878f7e0a62142c5a10acd0a0e2ff84e083cb08fc0f2427f83fe02b2130c1070fda098213ec905046b218c5358b1902de05dc151846a81cb337418b8c7901ca08d213cc28b11ee068c58a426194d631fc11f8a4903cb0794130426b8cce2382130ccdd008508ae1c082db04c105ae535804282c7058c567816a840b20f458c820510e208ac17c426999da0bd2131c07b085e2034219401b99ba24ac176816f08ea0a8c00d817684bb23142c3860904121cf43cb423598fe08d2127c1ab035a0f2211ccc7f14d608d65248043860e0c640b7804308d508ae6458c8d12d205bc3c6847503632afc0d8421b9096211c37d858a842b06bc1e08af0841f051c421856b14ed051e0a38afe81eb03d44a5420b8d4222a428686090c7d0816183831902de11d4021c2a3008633b44ad420390ea1f5421487fd09f9079e31089730e01038e46487ed03ce038c0df41f9862e058a0f8c0070fd907b6680818283cf0c5c0fe406b98fe218c495806a837f20a453581be8367038c0d941e58cfe21c40b7846b05460af40bb41b394d606cc23541bf96320bb40bd817707a506ce58c81b182ee0a8a003c3c700a2306c0034063836a06f4031419589960f7c04841898d8e22fc29341859a0e0a92021cd070085060e683863282f7341415241779a0a010a0bacce110d105ce60d86aa82df343415c416b8d5e0b0a0b4c529058502fe05f881a82cf02fc40e41638d5e20720a5c22b0d6d05263e5869a82831f2c63740b589e623c202cc0b500b103be30080ee82232674088406992ce01a209aca4304f1049609288ec82671a544d640b987da02e202bc05711ed004e18f8422801b004c006402190ba0082098c17711d904be13588f6816b02d4358400990f20022096c23b08b20fec46180bb094904960f28b7e824323cc4568b82823b128c0f841118cde1cda05ac0b50121040e47a858711821a8c081410b87b2162c22e8364820f31e418b890481af08240fc80d70919041634a88f50faa16c407d409f8996137c20a822b0d6e2dd439787fb013e149207ec22b16c503ee47a8875046903e60df88f481ef0f0429040f58a9e0f0202cc4710bd62dbc57c805881e7143c32d898281df23142c386950ca9039663c83171229030641080c081c70c5c3eb40e1864e253206cc3f507620edc08583bd06d1035610a8710819b33f467f861d02f20f1407c80cc815b02b438a40d38b161baa00ec59f0039033607d8900818f08242fb40c587b2246a05cc3fb07fa2cd2055c59d025a10aa051c5b110a621bc4bf409f804606e41c9409993d6108204ac57d15b9024e3fc80d48123132c2ad402d805a23da042c65f13f5020e21e85fa81032a1c4dc824e80ff0314483407587120e2c3704069870a0e1c03488ec80df27b41e4406b963234341a240698b920762031c7c10e5a05ca030c8590171016e35387c3043101661278ae680af120c22b8448809b1cb412c40498a9a155432940439a1a198a01ccd050c6500ce29b8352805b00642ca40218f5e1a2c38b401d90be)) (q (ReplayFast.packedGroup 6 0x11b40d18af10906122c1ec887501a60784062844708a2025c0ff807b06d6120409b80eb004a0a5414f819080d323bc02e86f30086019423681a3000223cc3d6833b014e18f41b68ad703fe01ec478855d03d20f44260838d05ba00342db88f5004a02f443a821b02320ff4595858704c5017602181a308da125457882db05ba05340eb81fe808723dc03488ef0086337400888f480870004034805d11e61ce439a807f15f22d1447a8c0f170e00b458586dd16b6002c278843d0bf62dd432483d911de1bcc0328c790002318c4798c9d10ea28c41628a8713721b1c33e8ae70e5e05a44148a75008501d6631872f00ea05a40df407f91de1bcc46b88f480eb318c397897118c623cc48282c106fe167202ec02d000201a447788f31756017466e8c9d18c6019463c8c0f170e2c2c36e8b5b001613c43d686f30c7a2a1c0c486c70fd62dd43248075059e1cbc0b4882915f226e45a28a75008501d646b88f480872c2c2118b0f04d631fc1648a6b0086292428f896917120abc3e8406991ea019400088f300d201fc39a873900ea23c41cc802d07b20fb443a8587027e07a424a809703be0dac32681db035606b408586f511aa17742fb80c5045a2b6c43d407591e20004479807f0e721cd447a807519ba01940348c63181e327401683d9170e2c2c36e8b5b001613c424a813f010619240f48c79012e0cb40ef82c30e7a003c2e1854719da1674397858f02ce24144148a6b10c62c640bd846b054600e4680895b149231fc3f68c2712e101fe47a88ef0de604fc0f4849500ca000447987ad014e1ea40ed8609035606b403f81af0afe01f430c889511e101fe24a88ef000223cc3d686f3014e266c19d836d11ea019443a807f107620dc429885b0e7a23c424a802d03d204fc0ed85870bba1ea40d681ab0c1223cc161864d0522091c15f84a90206057c2cb848c80ff23bc47987ad0de6029c47884950f5206b40d588ef11e61eb4161864d11aa08f415e407591de1bcc47987ad152a22b43648857053a03041734069805a21d42c3813f092a23cc477859f10be131415982b7012e0b0c478406591ee23d4477800111e6309c478872d0db62e1c3d68c63181e32740168b0b00d20044379870919ba235c04880a70c7a1eec3df8af90af20a5c54381e909e226e403a889303fe13042db846f14ea052c5ba8af50c92027c0fe882900ca06dc49788170109019642d88f30db6318c585806500fe021203ac8ef000223cc3d6872d00d21bcc31e89b9181e2e1c0168b0b01220a5c27888f511ae07a4543857915f21c243df87bb014e004466e808b184e1b6c6318c9d16b61fac36e8587118a2dd41698af50c9211bc42d8a75013e0bd40fe8ae710520224497807481131b7447987ad0e5a1bcc31e8a870db6318c64e807904d61f5c535804314921f4c5a28424810b14944b887ed0fae29ac0218a490fa61bbc0e0407f91e601d64a985f5114e12e2034c49511ea23bc00088f311e200b42c388c5012e07a409f864d13361ea40ed8a7914fa21d428a872d0e122eac53d876d03a21d0a02ec8ef0de623cc3d6839f0aa2215c04981cf14a1000647a800100d20174477400191de000403488f50de623143008635050e16c436780a3162211bc51c885b0e0a20b2039c04713fd01a647788f711ea01a40398875089e07a43798459012e07fc16a83ff09820f4424584830b6e0f7411981dd015204640a9887f06c612ca039c8f7095901a647888f5005a21d447786f3181e2e1c58586dd16b6002c278800115c62a1c0c486c70fd62dd43248097137223142c388f7193a07a4034844f11ae337457c8ced0ed229d451782d305ea11bc0f08ae707fa214c42d8073181e199c5878b45084501ce1b5807300122b8c04b88c50b0e1eec3b9876f120e10043a489ef04dd01ce3848c6500e618b40bc873d13dd01ce2c78b0b0e5e038c0fc8023037220a41c988630f6e05bc13481b280d307a40168875012e23142c38459092a193419683ed0f520b9417787690dea082430481ad05a608cc4908655173e0ee202fc091161627a407e401190ea113a000c8f5002223bc000805d91ee068c327889f162900464788011000207fc02f80ad00af2bf447b401191ee23c416380010c9e23bc47a82790dd616b437989c315f6235c2ef83fd0b6e11b403982c708b20c440f4846d0346017c2b8878115e2015c00880a100561b8424583d102c202241c881f506d206643224001800223c2020ca7505e9000647786f3005a00042d886950c02200c47a88750b0e245c47485dd0096010401680010b621a5447a88e90096200c47b82c7092a148c15c81cb04f62ec420e4041905623dc46b80a308de078451c83fd10b611340f48619078218d410f807d0cbe236c00280410de6016c03f404186d6094c51789290cc20da40e2811902b9000602e8cdd06d6025c607802d16161b745ad800b170e13c447786f3062e31e464e88f711ea33b443a806901ae2a1c36381890fd62dd432488d703d2000414583dd07060e043fb8055008a01d401584dd19fa02243b88b450cfa2b9c2c780bf1052218c0b7846b054605dc58c8a6b020e23243338b0f14ea0bca000c02d1616035c54388ef0de623d446b8af90ffe07a460786dd16b6002c5c384f103121b1c3f58b750c9223dc22c8cdd012e26e418b8c79193a) (ReplayFast.packedGroup 6 0x2a1c4dc8a75084500965738b0f004e001c01c88f510ea33b463c8c63193a113c608872f04d605a463f82c903ca147c43087d0800f001c01288f3006623d2012c8f5002e0094003800113da23c447b822b002602ec1b5835d013a01dc02689ea804b23cc012800711ea00ce3e0872d068e00b4350803900c600cc2c5805d034a1be436a8a0307d21d5c443405d8b1623142c3887507b22e94490820f0ca900960168b0b002e2be40128b45082e21445c385b3051d0096003802d002e000436e8039168a23d447886df0b0e21d46768c7916162be420b88510af21a8466e8b8711ee0f542688b75004e00945ad805d161e16cc467405d98c605cc3fd805d0fda309c402402588da27b411585c907f600dc0f480bb06d607fc03d84a9079204042608759013a0da42db8119033d008647b81a308da19c416e8af0802700b443a86a111ee025c05d824f0952228c07a8af0801b0b844794007802e2be436e8b87168a001c5738a750101001e47b8013129200b45c38001002e2d14003809707f627b401b81e915f223cc01c88f50ed221d42c388c505a623c436f80bb06d612a41e480c7071a01dc0068067004200b42c38875012e0dac06381e911ee07fc23682630e26039c02585f70526190c320866102ae046c2e5863703c22aea010c0210eca143c1498a7901cd00866768b0b150e062436384d107aa2dd401388f30db61ffc4dc86dd18c62d6c4678b0f02e61fec0fe8a7500d9004e00b800711ee07a41ff809700020fec4f68037005a23d43b488750b0e231408f82d311e202ec1b5822b049e12a41e480c707f22bc41048a790e7a0bfc17e85dd0bee1dd413386610fb6097c0ab80f10fcd001e00088f7002e2d1463c802d150e1b1c4dc83fb13da00dc57c86dd00722e1c47a8ced0b0e004c47886df01760dac25483c9071a027403b802516b619f40268ae713d6001a009c02d11ea161c01c887519da31e4585801715f22a1c3ff81890d8e025c4dc800113da33740f486dd18c623cc5c388f7193a0ffc4418b5b0bf60b3c5ba8027168a23c436f80bb06d608ac12783c907f2228c03b82090e7a17dc07480f10c5a20fc53a829b002620a458781730ff6007401081f0809b12a411b82450202107c18584310245009643a809703d207fc23687130982009402585b70232176c595821a800f2c2c0c486c709a20f545ba80270ffe337463188cf161e05cc3fd805d0fda29d4003402199da23d463c8cdd193a192c31189530c5a2e2c13e401d993a07f43eb804c802f23d401688f300c2017c43a8017001223c4010859f0039017e43a859f0d42018c0f3894b096a15143a9401d805a161c15888c503fe1cb404b836b026e01ec13185f701ce179c2f182710c8e1d4c36984bb156e1dda00bcb5b11e6018436d89b9007200b436e8c63170e2c2c47a8ced15c600740348a87182215e453a805f02b617ec5738017004e1cbc0fe8083161e2d142114083993a304447986db18c609ac3eb81e5149221843e9406d91e61b6c6318c9d000e1fb43eb81e514921f4c61380b480c31b745c3806115ce23cc47a8039005a167c2f58b0b098a01a403f806d168a231a03fc875068e0b1457f406d94ea0e8a034c58710ea167c3638a87058a16342e2884a80c300e4034806111e901a666e88f1184e31e400086df007200b46318b87161623d4676801d1822056c4b888130fda01743978b75012215e45a283d480bb31fc63188f3193a05a4164882914d6079458c8a4910e2322c646896902de1e340d8846a809b20a411a4043809a23ca01cc8f1000223dc1158097007100d61188034807302ec37a40118d8a1e0c0af400191ea23c447b8011005a010c01c88ef0de6000447987ad105628e43f48bab105a222439c807e802323d4607802d16161b745ad800b0072010c53a819501221fac37b86950c02200c2d888ef0de6000447987ad18c6327400888d71056248443a8a3908de23a466e8af9058a20b4058885b0096309c2d98a8718f20db426e89b901fa01b43248049053620a45a287c50e5e25c4482808304710126055859d1182094201cc2ad11de1bcc47a8c0f005a2c2c36e8b5b00160004479805d0e5a2d1421e85fb0dee010c47b88f100d229d4048867d00da19241f6813f15f20cf463c87350e7216ac444837b10061a54300849518c623bc64e816d124223a443a8cdd0096177456d862d107e0a6c41480390d2a14e429f866b026a0dac08d84dd02ba198410f86130dc500e634080b102aa00e446980490c4e04d201ccc27168a1cb463c8c9d150e13744dc87c50e5e25c44828a6b05da020c63f8a49060e05ec23582a300723404676895a81071fb44708023013101a602188ef00e623d202ec8ef0de6017447a406591de084c12c405d805a010c34a88ef000223cc3d687a50f3e19cc4788c270b0e303c58586dd16b6002c53a819501221fac37b863d07462a1c4dc80fd00da1924335853f06da200c3008c63193a2d1400987310e5e163c4b88163170231e40b6807314722484474887519ba073405c8129018e1774414813f10b6139402e8adb0f9224140bc8a6b05da21d44908c7919da040c07d8b19034222d40bd835b08d616f415187ed054901766458c8d0b3a1e2412585a4808723dc016804300ca01a444488f111de0174379800111e61cd439c88f500ff)))) (q (q (ReplayFast.packedGroup 6 0x23644db8c630c2e303c5c3802d1616068c36e8b5b001613c45a2843d0bf62dd432481ad014a08241e8838105b21fd447988ef0d4223d40f481db0b6e09cc11e800918f22a1c36387330e5e05a44cd82f119ba0d844f789eb16ee26e412386930d4633b409383490c120ce4379803b08d2004c3cc873908de235c069885310b62be426786b50ffe241446784870035004e1788cdd047a23cc2c3887518c61b746078b0b0446004c1658a7519162be42108425120a09ac3e88487008500ee016858710ea23cc47781e90002029418683030076004c03e87910f321ce454f846f01a6214c42d84cf12060dd43c2871d0c2a1c9c574806701a1006e587826b18fe006c30e803f0c59011e47981a30c121cb4462808b11ba23e425c4021873212cc16b8368802723cc47784d5127a057c0f5885310b6165c2ed400580aa23cc0108057000202940f48675041200b445188f510ea18fc2c389930bba00140db81bd0afe25841148605058a1fa421c851a800b23dc000802100aa23cc01688f10c2e0b6405288a303d219d410488f50a4211a4231863f0b0e264c03e88750bba23a4025892106720d8402f809d0e46001400080a503d219d4104802d1146008447888f70c2e23bc37987a900ae015447a892111e6167463c8c63181e2e1c58586dd16b6002c278805f008e17ec5ba8649053618fc2c3899300fa2d1404e852108d223a4025880119ba33b419c83611372082c54380e90d8e033433e8a7515ce108c3978b0f0025001626382cb06ea1984162800501d212cc49280bd02320fd40ab405f8002008401688f111ee185c47782d90de6029445187a903d219d4104805700aa23d431f8587132601f443a85dd11d2012c47987ad176a04f44ee83610ce224c452c824704e6049c51d87d9047a0e841d384610076131c16280c701d21984061859308dd015600080a5176a04f44ee88f711e2201c02a4021800202944ee802080af00b400080a511ee228c0f486750412017c02b88f311e2185c47782d90e5a1eb447a8875023e1d8c49085870bba131c07b8a690ed61dd423082290439017e00080a513ba0082021cc7f04090026462800111ee23c446c82210f5a1cb430480a5005a057c3bc877d0ef60974004839906de0c4a004c0090de60194021885310b62484349890280af04cc59288f5051621d408f8610808f2d1421e40458c3200d61cc85d9049a012c03e893a802b046459540138cce2384482848700d5003632d821f0076229430c8308800f23cc0de81b50b3a06e463189050fae31e43f6800d01b900060008007006a004c15388f711e227b400a401391e200d402b802d000e16c447a8097000200d41a888f70c021a54022804703d200dc05d8729145e173c253805f002604b411d845914b20fec0a2405f8d2a16c41a88573015e018a022c04511ee125416382b8808b01140a7405d8a7e14f451c8284806b017401a81ff000e00b400088f311ea23c4401803710ea16c41b5807b0eb2161c02f85390d320cbc2c685590bee175405880710a9e1bf437c875f0dce2bbc16285cb04360da4418811b1655017e0ff88750b621a54026405d806a0ab2026c1370b0e17da023c6950c0222c429e853f098a159a01cc62b022100d60168007006a000401b8039006a004c479403991e20a7447988ad0b62180447a81050faa21d42b988c1116a20ac1ed89c3105e270439289cd061e1d7c10b852f0d52044418e8254802700b400385b10d2a180400088f50b0e21d42ee803911e2004c1408009082619a410d8a391066195c32e833505c620b2009c0bb13da00b42d8869511d2012c1fd8097006e07a447b836b00de01dc04e801303a60724026805301d9004e47b80bb00de027403b89ed0952017c1b5802d0b621a54474804b10ea161c2ee803703d218040098af1125218640e2821f102100d647988f511ee0dec0038803027e00041f88495006e07a401686950c02161c2d8887511d21774025814f0072174c4f68467032e12a45bb803503c628ec103845514be24941a6403586f612540d684cd006a213a01cc8750b621a5430088b1098a011c2e2853d0815001e01c800700ba01844784063946600dc0f488750faa205447487251062012c3da8a2680c323d443a88f5089e23f2019c7ed0065015e47b82c70346263c13f805680bb23dc00083fb000e116411d88c300ba23c400ac0150b920fec01b81e906a210fc253806f099228cc336811c80bb001c47a88f708b200e402e405f8176093a02ec59f10ea00041fd803703d208ec1a8809700ba207c59986fd03c207741ab8a2f021e145a02ec6f311ad00ce63f8a490065008647b846d03462bc416d8020806731fc66e8169059220a40b540218b92008200bc8f30a0a032c12d8120800f23d404b88f3002e1cb401c802d0012001c4568001006e07a447b88750b0e23143ea8ac105a610a4418882f10aa27044d78501021a1bf43c78111059a1dfc3bc877d0d4a1a4c4594017805a00e400388f3002e0a7401988f10072001c4798017068e110414e81e90b6e16d452883e9140e096c1d685a2806701fc47a40258b6e0e541ec4017968a2e1c0168b0b150e062436383d516ea1344000801713da001c36e803911ee23d42c3802511ea025c0f4846d03fe13042db813d040612a429888f0804b2d6c33e8025005a) (q (ReplayFast.packedGroup 6 0x23dc01d847f09120f8400088ed003203fc47888ef006e002c0098a75193a0fac132828d0dbe1b6c5858a87031226e40068c63019e30445c2800700020592003caf9029600545a28b750e5e163c016864902ce050c2308451184e003c00388ef006e0ea41d588390511001e66e8007105229ac010805110c21f4c5248307063233b44ad818508d60a8c0f68cfd07360e741cb828901662ce201dc8f7005a11b4578402d91de23c447b864d034e06a41e4402998fe292418383190fa212740ba8185030611aa012c0010d2a23b2011c2a308d500861b58b1d163e188c3e38181033a12cc1bc401b800223b430080031101003e3ff805912e2003a00ac00111da006458583a313722a1c5c28b4500b1004e2498464801f1fb41348023001d001e4b88c63000e1f5c3f682690046294a007c1b914a5003647e88f0801723c447e88f28007000434a88ec80030004001849711ed002608c84e9011a0f2a002c80504d613ac3f64003800223dc16c800911e6001401680030b6223dc47881e90002029447a887500161bcc3d6800d0c2e0d842bb860111d224842c380730096177400787990e7214bc009800911e6003c39a8739005a000c2d888f510ea001400088f10016161c2ee807306c223dc05288d3058a034c09a80b904ee04fc1bd83e507c6046c5bb840702ba065c19f4013818e2e5c00980150c320f0431a821f0a36236c330851d0d8a269c2af89450bf900564b280a50886211446c81c30396090c139812701be0e840618052801f23d400488f3005a000447880030b62002c0068577000a2484300836110ea23dc052800f172e004c2308015008a15fa00ac8f30b0e0d843d684d505a212341ba8249048e1b14266815f01ee18fc2738748802716c4474804b0b0e0d8400981ad0386133452c8929048e1d3c17d848c802718fc53480fa801f16c447486f310ea016c29c82ab058a1bc43728687155a15342b1400d801223cc00587ad11ea001401680030b621cb400680010aed00362bd86d11242143c1e7400b91ee0004478861711dd002600185b111ee23c400080090de623d443a8459136e09dc46c81e10889002600088f111ee185c47740058d2a000e47b88f100020294016861705b223bc0028609034606b446c89b7024e23cc1a488f510ea161c001800b11560034005802d0002029447b88f106c2185c477800511b226dc16c8127069223d40018009034621d40d681ab0c121bcc0f482150afe01f430c86130ad214ac015813d135605840258094801b00343c887390e6a1d4410c83d914f6012c45e8a590c26087c32884c706fa162c0e38710801b002c230800311ee00140d1800111e223644db80a511ea00b42c3887505b2049c1a4861711de1bcc006801b02be0894175883516820dd40f585d704220352006c00b005a000405288f711e20d8430b88ef000a23644db82d9024e0d2447a80030012068c2c388f3035a18244748921009622f42668a59048e09cc309823d1326087c0af807d06ea1e243ec400b805a000405288f711e20d8430b88ef000a23644db82d9024e0d2447a80030012068c479858710ea06b40d58609002a1ce439a8a7b009622f400988f7000a068c0168001014a23c41b0861711de23644db82d9024e0d2447a80030012161c30481ad11e6005439c88750e6a29ec02588bd14b21334139823d001a1fd412383d9152a33742ee892118f233b46078b8716161b745ad800b09e22d1421e85fb16ea192463181e905960dd42ce8af9001e0a6c3978905090e008447888f7000a06b400088d9136e23cc0528739005a23d42c3800310ea1cd453d804b117a29642668273047a0b645bb824707b2049c1a4861711de1bcc1b0891b058a0aa415080d3061e02e415a8403080e04fc2618ae902b20cfa010ca87018e26e424687ff0eca19843c488cf0c2a29d45878067084a09ac4f187d118fe0da41028119027e0ed200ac00311ee00140d188f50b0e000405288f105b223640938349136e23cc304861711de1bcc1b082d1002a16dc2da85ad004223cc47782cd1226140441a85908043006c0af85a9004200b400a85b70b3e000c47b800511ea161c43a8001014a23c416c88d9024e0d244db88f30c2e23bc37981e90b5207ac28085d7004a17e449f40218a020dd41ec80250b1615fc0c780290c32038200dc00111e223dc00281ad00362e5c52c401b800223c447b8005035a06ac11e827306ba2e5a00ac8f7000a068c01688f50b0e000c00080a511e20b6446c8127069226dc30482d106c2185c477800910ea06b40d588e91242012c45e84cd14b2091c139823d02be004c1ba84d504da0bdc18686190e99004e10a857f00fa18642b440098346161c47986090e5a23140458669008e23e44ba8b58800723dc00288f1000223640d682d906c2029410486a107a227bc1c087f50042000447888f7000a23644db8c630c2e303c5c3802d1616068c36e8b5b001613c45a2843d0bf62dd432481ad014a08241e8838105b21fd447988ef0d4223d40f481db0b6e09cc11e800918f22a1c36387330e5e05a44cd82f119ba0d844f789eb16ee1a4c351858710ea049c1a483390de6004c23088ab114e1d3c234801b047a23bc001893303d610441b483fd0bb62ba400a401b8b3a241424388d715f21ffc467801a8027000447888f7000a) (ReplayFast.packedGroup 5 0x5c00983cd0a7a14fc1f688f1003a23cc3d6864d037623d451c887506f611b425884ab071e04ec08b8b61142a16440ae85890d7e177411185f0803f2a5447a401586f60004236801311e60b5416384590f4e0c443048679110207cc1f68015003e046402785cd1171008e67e862d073a11f2010c3210531007600b82d500f611b4009864d0aba0dac44a81bb0b8e22e408988ff003700041e68331013604aa00ac01511e5005e00088ed0b62005c479872d000e1eb4009800111da23d414386f302e2022c1e68a151472182c556818d0cf2187c352875a802f0b5423687a7034e045447840158966182422c8001079a19e404d81f3145e21fc192802b016d004e000869511d9003e613822e800f23dc00088ed003223d443a86950b62161c2ee88e9122e180407f816513f2062c33c8687001e000447685b111de059430086950cf207cc47880070c9a0b7416d84a911722d22007c9c104360cd401e8128801b031c1b4400b82f607b4011400791ee00044768019031618044fc86950b620f3433c80ff11ea21d449088e91472003c00a800111da00645858c11000e059457c8b8503de15e42fd8b750dba03fc5ad86010b6229d44dc82f515ce163c54388f510ea003c631800b11e623bc34a83cd147220c44908587019e192433c8687031627e432c88f108e600dc1328013001a327463c836b009205a4063890514d608fc00d88f30b0e1a5430084f7115a11042e8830f07861b0c00b8249019227dc193848c8037337439589eb00f2199c4708029168a109200ac567028e270441581a5025218bc31887950f1e0a0c21b400f91fa23c2006c8df0e5a19a425b86290071002e5c28a75013d001e00088ed000e16c447a800d11e20dac00780010482000447688ef019e23c436f800b11ea001c0068c2710261b6c00c80ff06d62c2c5438189137221d42d88c6318222e1404d805d0a7a14fc51c812b15f2159c53a882b09ee160c0a5879b19ba031c5ba817915ea00543fd89710fda33b400e400f98f233b400d88ef0dbe00044768019161603fc54381891372318c0678c11170a026c02e853d0a7e28e40958af9184e159c53a882b1026003c27b808702961e6c4b48cdd16ea32740bc801500e9006e01283cc801f000447688ef019e1b7c4098019161603fc5438189137230445c2805d0a7a14fc51c8af90ace29d441584f702961e6c5ba8c9d15ea00543fd89710065001e47b88ef07d6001c00088ed01fe23d443a85b1001611b41bd88f104ca08ac2408249003600dc32681bb004a0f340268a39041a07ec44d814307c211fc2288289047a0e9c0ea8a0d03e609d2003c8f708da))) (q (q (ReplayFast.packedGroup 4 0x24145358b190632002c4ad8a4918fe309c00240158062066c0b04013800223b4003816d11e9002600088ed0032000c47a88f100260fb41bd800d06d618044fc8587058e1a5400385b10de603fc0c588750cb211cc063858b145e073413780fb030e1864356802f097e0f840044013800223b447a816d000d003600088ed0032000c34a8601000e15ec47a8587118a089c33480f311da1a5430085b11242297433c89f901de189c2c581350d7627f2001c00111da00342d8800711ea2c4451c80030799003600088ed0b62005c03d846d0026001c00088ed079a14fc478855d06d6006c00f837b11ea28e4006801513fe18243058aef162e0c3c35f818f0c9a00940af824908320f841828ab900420d72006c00111da004c1e688f1002e006429e853f11ea28e443a837b06d6026c07f807b08da220400e864d11e606ec1f6800d11121cd418782df0c36160c0c683e10096177408d893b03260572006c01711e20004476801900262204326855d000e0f3400f837b11ea12bc0dd801d11e619e443a836b0036026c07f807b08da07dc01283e100520b7421384a902fa13ec089858902120032014c8f30f5a1a1c37988f514722ab443a846d0902285c0a1824908c2063c2858a1504021604043818d066e17742cb875a804b00044768019000e) (ReplayFast.packedGroup 3 0x33b4008849307c2327441480150c5a00145878b4505e5001664e800f120a29ac58c83190016256c5248c7f184e0012008c00111da001c00488f30f5a05c400188f5003216c4300818b13f2162c34a80fb116a1bcc556813110ea248408189030c32003402488f108e603fc19e836b018e17745c289b902ca2be458581ef0af229d4543814b16ea1964326801319ba31e436e8b5b002e18641bd8007001223cc3d6800d000223b400c80030d2a180416c808f006a184c168801106e9005e00b837b02f2008c01886070e321d3a00bc017161e2d14179401782ca2be420b8b8503de15d40138c63053632744148ced001e)) (q (ReplayFast.packedGroup 2 0x180400185b1031627e406988f48007000c36e8b5b000223b400c8b85000a2b9c4dc80ff008100160098cdd000e002447987ad18c6003463c800111da0064001816515f2105c34a86010dba2d6c5858b85137223c419e85b101fe07bc0b88659150e29d42bc857502962dd401388f510ea24842ee80490536) (ReplayFast.packedGroup 0 0x8f711d6239c003800111da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404080008004000008080001000000000000060008000000010200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404080008004000008080001000000000000060008000000010200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404080008004000008080001000000000000060008000000010200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 87, 101, 102, 156, 175, 183, 206, 219, 235, 242, 250] 0x404080008004000008080001000000000000060008000000010200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j13.mp hpred)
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

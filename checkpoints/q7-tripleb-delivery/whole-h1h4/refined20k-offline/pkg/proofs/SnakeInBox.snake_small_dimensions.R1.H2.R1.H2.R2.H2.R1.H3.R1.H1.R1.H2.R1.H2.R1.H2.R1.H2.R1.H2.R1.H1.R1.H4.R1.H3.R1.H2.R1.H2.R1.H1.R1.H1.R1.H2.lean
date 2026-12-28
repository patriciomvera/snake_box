import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3544a855)) (.fork (leaf 0xde1b43584b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f478881)) (.fork (leaf 0x1de2bc5382f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbbd702de)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e638c69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142854))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd9dac248)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xcad8e240)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x18622c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1de39c678c7)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1288a0)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x73066)) (.fork (leaf 0x1e22c457891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc357f2fc)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43b875) (leaf 0x11161b434))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdfdb824c)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b23544c859)) (.fork (leaf 0xe618c29833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd259d338)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19626c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc558a7) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xeb5cf252)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c698c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x4e01c)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x340580a012223846010) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbfd782ee)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f821) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xdcdb224a)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b899)) (.fork (leaf 0xea1cc31833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22644a889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xced96242)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19226444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63cc6d8d3)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d22a452889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe7dc8250)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc758723e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689288))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe37a)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63dc79873)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd5da4346)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c71867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12b826)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac2582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbdd742e6)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdbdb024a)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1c23646b899)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec59893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x121892)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d239471865)) (.fork (leaf 0x13224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ba36c6a8d3)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe6dc6250)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee35c69897)) (.fork (leaf 0xda1ac2682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2d4598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11f80e)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x2023846c8a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2ec5583b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x146685508))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12781e)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde1ac1782b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd45a1246)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e2444788b) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xed5d3254)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x5b036)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13625c49883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11e80c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc39867) (leaf 0x110619430))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45a899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c629c51883) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x12689c)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc31833) (leaf 0x105603262))) (.fork (.fork (leaf 0x107145) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2d452895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023c4778e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x140850))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xd0d9a244)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239462865)) (.fork (leaf 0x15623445883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xe95cb252)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1de1bc35867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x18620c21803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x120810)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xe3dc037e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21d439855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd7da8248)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de39c718a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb8d6a236)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf15db256)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3184b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e478881)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbcd722e2)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a839) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12589a)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c6a899)) (.fork (leaf 0x108a0f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xcbd9031e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3a4728e3)) (.fork (leaf 0x18624c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1a233c668cb)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe65c5250)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1da1b435865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x79072)) (.fork (leaf 0x1e22c457831) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc4581300)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a869) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5589b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe05b9370)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63746d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0x132834))) (.fork (.fork (leaf 0x101147) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x123816)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11a804)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12a8a4)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5602c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13625449883) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xc0d7a2f2)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14e29451883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xdd5b324a)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439853) (leaf 0x131832))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722d452895) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x122814)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3a472865)) (.fork (leaf 0x11e23445883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc728e3)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22c454889) (leaf 0x14685c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x129822)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc7d8830e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ce39471863)) (.fork (leaf 0x1021fc3783f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x107151) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf37c)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x124818)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf05d9256)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a228448889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11d88a)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf21dc39867) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45b899) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xdc5b124a)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021c437831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2cc52895) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1422644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xcdd94242)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da39471865)) (.fork (leaf 0x19224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1be36c6b8d3)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622a452889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe75c7250)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 12 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe21bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2644b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc658523e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f43a85d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10e1a5) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe25bd24e)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e29c4b837) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be2844f81f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd55a3246)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c718c7)) (.fork (leaf 0x15e27c4888f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xee5d53a8)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b43582d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x6a054)) (.fork (leaf 0x1822c457891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a625c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc2d7e23c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1dc33837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45a839) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c62cc51883) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdf5b724c)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b235464859)) (.fork (leaf 0x1e61dc39853) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce12423843) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4d893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd1d9c244)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea39462865)) (.fork (leaf 0x15623c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1762bc5588b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xea5cd252)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc598a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc9d8c240)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e639c718c3)) (.fork (leaf 0x12622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1f62ec598ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe45c1380)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb613425843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd8daa248)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x12223c46889) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc70881)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf25dd256)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3184b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023f460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbc5712e0)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12581a)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xcb58f240)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x10d1e3)) (.fork (leaf 0x14624c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee39c6b8c7)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xe5dc4250)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be35c69897)) (.fork (leaf 0xda1ac3282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7506a)) (.fork (leaf 0x1622bc48831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2644a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc3d802fe)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021e43b869) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe05b924c)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc31853) (leaf 0x107607262))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xd2d9e33a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb355f2bc)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc5588f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12a824)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c69897)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x4f01e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x12e25449883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc05792f0)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a839) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f821) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xdcdb2362)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23646b859)) (.fork (leaf 0xea1cc29833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1722844c889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xcf597242)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1922a444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1d239c728e3)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722c454889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe7dc838e)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1bc35867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11620c05803)) (.fork (leaf 0x1762d459893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc758730c)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021fc3785f) (leaf 0x114621440))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689510))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe35bf24e)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20230440841)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd65a5348)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11b806)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15e2ac4782f) (leaf 0x148860))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x12b8a6)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd618c2582b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x128649276))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11d80a)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x108175) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f891) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xdbdb035e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c23646b859)) (.fork (leaf 0x1021c437851) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722d459895) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xcd593242)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1da394718a5)) (.fork (leaf 0x15224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x108153) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22a453889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe6dc638a)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2d459893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11f88e)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x202384688a1)) (.fork (leaf 0x102a03) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62f45d89b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x144858))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12789e)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f636c6985b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14227c4d897) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd4da2246)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e2444788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xeddd4254)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c63897)) (.fork (leaf 0xe21b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5d03a)) (.fork (leaf 0x1622bc54831) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11e88c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc39837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d44c839) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdedb624c)) (leaf 0x1de33c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023c4778d1)) (.fork (leaf 0x17627c4d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x10915f) (leaf 0xd159b244)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239452865)) (.fork (leaf 0x13623c45883) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb155b2b4)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe9dcc252)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x12222408809)) (.fork (leaf 0x1e62d459893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x120890)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e639471863)) (.fork (leaf 0x20220430841) (leaf 0x115623444))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da394668c5)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xe45c124e)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63cc71873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd85a9248)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de39c71867)) (.fork (leaf 0x19e2bc4780f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb956b236)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023fc78881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf1ddc256)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac3182b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1de2bc4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de39c53867)) (.fork (leaf 0x16224446889) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xbd5732e4)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ea1d432855) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xda1ac32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdb5af24a)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x10a16f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x121812)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d2394718a5)) (.fork (leaf 0x18628c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1b235c6a8d3)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622a453889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe65c5388)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1b43582d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc4d82302)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021e434859) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe0dba24c)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61cc29833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1ac1682b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x123896)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb4561234)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2c45788f) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xecdd2254)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be3646b897)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x5a034)) (.fork (leaf 0x1822c4578a9) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16625449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc157b2f4)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d454839) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629c51883) (leaf 0x143856))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xdd5b3364)) (leaf 0x1de344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61d439833) (leaf 0x1318b2))) (.fork (.fork (leaf 0x102145) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x122894)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d2394628a5)) (.fork (leaf 0x13623445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1ee3cc738e3)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22e454889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1298a2)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa611421803) (leaf 0x14620c11803)) (.fork (leaf 0x1762d459833) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc8589310)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe3dc024e)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21d439865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe619431843) (leaf 0x124898)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de39c718c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8569236)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2bc5388f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xf0dda256)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x87)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a22c448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbf57723a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c48821) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xdc5b1360)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c64859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de39c678af)) (.fork (leaf 0x1722644a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xce595242)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea394718c5)) (.fork (leaf 0x15226444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe75c738c)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee35c63897)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d459833) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16e2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc6d8623e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3945a875)) (.fork (leaf 0x15e2a4538a3) (leaf 0x147e88288))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe24e)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f636c6585b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141852))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd5da4246)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c718a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d8dd)) (.fork (leaf 0x15e2ac5382f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xeedd63aa)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1b435865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x72064)) (.fork (leaf 0x1822c457831) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a626c49883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc357f23c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xdf5b736c)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde19c17827)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10c15f) (leaf 0xd1d9c336)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15626c45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb255d2b8)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc5582b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xeadce252)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x130830))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xca58d240)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x14622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1be35c678c7)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x128820)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd95ab248)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c71867)) (.fork (leaf 0x14224447889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba56d236)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc60881)) (.fork (leaf 0x15e29c4782f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x102169) (leaf 0x12c828)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x76664881d919250fae0928437030d0fa63d28ac50f450f96392899911c107be0f78a1a86c70d8c50e41eb83d6286a1f1c7e9046d0f2e3208a2480ef01dc2a18a18878719041d343bf84760e3c39887aa80db01b42958a1c80b7287c1d583b300b60f7411c43bb886e10e430443a99062079c41b43a79432271433743a3944a18e41cfc99d130d0e762dd8608873727043e5883087331a3c1c743978f4e2b043d54395944a26345688988872722f445f8236871f1edc3d8823a871b2704512438b86f60e0e24b846886f3126c4e98a1886c321041b0437790fa21dc518437586760c8c1b5c2c3058a08d21b1c1f110120d86422823a86bf16ec45f859e86b7184c554860c86b3125c24c8674866f14ac50880bb063f03940738238863726c44ce847086331f243e68236862f0dd445d8a1e862b01d44e28a1886230d54420883a83e3287440281f110110c3e15d82b704690c2e16082bf04690c1e7568ebc84df09bc67a42fd84de33ca17ac26f19e10bb61378cee85d309bc67640cd819a302a171c0cd18110b760668c06859f033460242cd819a300a134c26917f90b2e1348bfa859309a45fc42b584d22fda159c26917e909ae1358be0855709ac5ef42a184d62f7214fc26b17b50a761358bd885370a0c5bf429985062df2149c28316f50a461418b78851f09d45ae427b84f62d32146c27b169509f613e8b3e850f09f459e4271965e0a1c1388b2085170a1c58e4289941616aa024ca0d00910a1619a832284ff184c54c861084f3158c4f486d884ef162c2c68a3084e7036c509426f99d20004675426d80d20192135cbd504aa2f5a134cbf117e6049e2e08a19024d03365ff8259180103065d480c11755002e0058bbb17522eac134800b05020a0c5dd80cd16de2dfc5c8800b177a2e645d14269970629645c240cd97562ea45b28a4d16cd002e14480cd05062e041408b7304fe2d8c13d8b5304da09ac137827304ee09a40058ebb1d722b8a005c00b15e109a61348afe84ef09dc584427384e62c5a137c26f164d09ae1358b3684db09e45a240cd85060a0413a827b04fa2e545cb8b83170a2dfc5b78b7116ca2d9c5af8b4d167e0334138826d163e2c8458d8b0f01fe2c32066cb2f16522cac066828485132e645d34287850e2c2c11e8b0c850f09b458742858ade284a141cb7504ae2dda140c27504fe2d8213ac281050609d4138826d16622ccc5958b1f16422c6c58780fd16190a0e13e8b40850309ec5a7427f84fe09f413c8b4284ff09ec5a8427d9672000c59d427b968e094c5a4427984d609d459a426b84de09ac592426f84e609bc58a427384ee09cc583427784ee09e475c8eb715c109e60058aee84ef09a457e427584d609c4591426b84de09ac589426f84e609bc582427384e609d475b8eb515bd09d60058aec84e709a457d427184d609b4588426b84de09ac581426f84de09c475a8eb315b909c60058aea84df09a457c426d84d62c04136826f1d623abc56c426f80162b9a136c26915e909ae135826d1d663ac456d426d80162ba2135caf704d32834579400b94122b92004c009152a002a133c0091526002a132c0091522002a131c009151e002a130c009150a002a003c00914e6002a002c0051482001a12cc005147e001a12bc005147a001a001c0051476001a000c0011472000a12ac001146e000a129c001146a000a11ec0011466000a11dca0f141628b211cca0d141228aa11bca0b141e28a211aca09141a289a119c00b140e0022117c00b140a0022116c00b14020022113c00b13f6002210ec9f5001508464ea800a84172584005420992ba002a100c959001507fe3a9800683f71d3c00341f58e9a001a0f8c74b000d079e3a2800683cb1d0c00341e18e22000a0e9c70b00050746382800a839b1c0c00541cb8bae001a0e3c5d5000d070e2e98006837f174400341bd8b9e001a0dac5cd000d06ce2e58006835f1724003418b8b8e001a0c2c59b0005060e2cc80028303165c001417d8b2a000a0bdc557000d05e62aa800682ef154c00341738aa2001a0b8c54f000d05be2a6800682db152c003416b8a92001a0b4c547000d059e2a2800682bf147c00141578a3a000a0a2c51b000504e628c800282631454001412f8a26000a096c50f000d04ae28680068253142c00341218a12001a08fc507000d047628280068237140c00341198a02001a087c4ff000d043627e800682131384001410789be000a082c4dd0005040e26d80028203136400140ff89ae000a07ec4d5000503be00384d30009038e00384d10009034600384cf0009032600384cd0009030e00384cb000902be00384c9000902b600184c7000102a600184c50001027e00184c30001021600184c10001020e00184bf0001020600184bd000101fe256800880fb09dc002407b84e6001203cc271000901c6136800480df09a4002406384ce0012030c23d0001017e11b800080bb08bc004405b8256001202bc10700010156031800080a70174000405180ae0012027c055000901360288004805f013c002402d809a0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x73e0e78a188463001c118468f882e288a346c8e7143d1a264748a1e8cf3099c4f8466f93122892334c98d1449197e00489f68cbb261451246538daa286a327c65f142d185646f8a1e8c0f263c5124605931628922f2c9871449036606c8a1281af035c509446b88d628920f9c1f3143515f62be8a128a43094c29045818b02284a2bbc577142515fe2bf8a128af315e4509457b8dae286a25cc57b14250a863688a1a85271b3450d427d801212e201ac03514290246150809117922f2c5e08bbf173228440768ba9175e2e7413e8b83013a2e12048c293175217945088b99173a09f45c18091170917f610a81f68bf736ac2698dac8beb286c3678aad0da517c605180a104690fae19f887b06490f9639f839a86e70f9450f405186e608d2017c051005e0faa06ec0dd1425138e11e875b09ee138a2f7c4151445165e2cb8b2c85270a4c5d94445888a3a0a2f4c4451d0117961498bb48adb15b45ac45538aa62da22f0ca1d0e4a221c40245d7942e1a0433145d5943a0cfc2e9c72510190ab66ac82ad1ab5174664886851925173e511842308720d9c20a45cd9b56211c6d645cb8f26285401a8a108b930c3c19c83288b8f188c0cc823b0b8b001411c45c3999e086466645c1993e32846488c93190a29c463e45ab9ab21ee46ad459d8cde28622cdc32114a60caa058ca110166293c05845998dde1b322b5c5630d99153e1c7854f04750e0e05281f686a3265c4ca8a3085ff210c41f8a3085631f2c3e7829987062892110ca190a7e0e9a10cc6f3143608641108a190df6284a147ca1b03fa07b2141c1ab035208d2140c34f06a2284c13ac53f0aed09ae2df860884d30bfc4238a1c819b08f427140c1943216dc33f8672817b1f543e88236814f35641588d5a801716642cd80cd04d209ec5f7826b05320a3c005827505020a0c5e88bbf17a62e0c5cc80bd17062efc5aa80a7142102f65ae8b7101822e145c18bc1177e2d945b380bd0ad6284a060cb7f16da2df45c98ba301822eda147c28f171a2e645d0429997320a645d18bb900162f4a2cdc1431831166660e8c2a8557050c60b427b855616641498bb904f60a645d24599979e0a4c5d98ba917562f345e08a5b177d0a4e13d8b99174109f61388b8884f709c41478b8e84e30a4c2cc859b04f609f42cb82708b3715b45ad45998aa62daa2cbcb2909f62caa2caccdb000e33722c6cd15000a345a2c5c58b142637941aa8de68b1737944518de68903120450f8e551286394a240ce53084a3952222c4451cfe146473e4445943e111473f84811cf911162228a248aeb3a741338e9e85373a940048ea685330a3c5c9829b0aa60a045b7428f853215d42b6828e8aeb154c5b6456d96aa285c5ab806d1421050e6068a15181e050c51145579a0e1d0468441c9839228622aaca190b7e1ba433b455396ca01dc5b345519aa6359c6b48d591ab6353453f8d448a9f1c7c3ca454d910a220c518454b8902259c23945498d0219fc1c745478cca285a1f3ce3707ce38e2096ca17025a08ec0da81c30cc11516306818b025a08ea2a1ca1302da05e42bc45418a561a441fe452d900628720cdc19b145d062e304818b0c1914ae34a8699071d147e37b85b90c1114765118435082d12062408519143d146e37785768a3326bc50b4517814a0c9228ac6df1422285401980b48a271cfc41d450f944610a409d840e8a1b00cc50a450b811e284a1c4c3dd07be08e21c3c389070e08d2284c41d084e28ba283c8a3142514163e187c50475140e50e872510f61f4c4cc850082d3284c2bd81690aed14064028a1c89ff11fc1b7847489fb238450f43f390760fcc41844eb9c6e248471c44e790ba218411d44e18c3a28c2212c4251445137e08a83f489bb287c1ef8115075d136e511840e89b3222444b8a30862f0c5c25841df9922077c64944d79b021fdc6c143e38fd60f8a26ac75f046d111673e8e7f088a267c50e44d390aa213c11d44d19246249c51844cf938205b441d402980522842266cc4518b5132e44c8874899314cc33a44c78e3e08ea262c83b153a20d206fc0df1425130e511837b098310d425844bf901a287225ec73f129e0fa2228c36908a112ee511837b096f10dc25844b590762a7c41c41ed83da286a259ca23081a2a1c20844b1881a288a256ce6704c639a2255c5b5047512a64f289f6894f059c0b78582894b29b40f640e19426085407043f382da0fca251c36f08e5113639f89c1089912860708a12893708ec38f880c89330da450f40db9426292c06d449393122adc4c7448f864a2a04190407780ee1504509448b9afa364a244cdf304c237d222ece8908b911be3928a1e88db0dec2344465950611c2230c6791431117e1b7846a883f107c749445d883e3a4222cc91b123228c2228c47f08e506b650c81ad08b2285a128c25108a1116633f867888a31ca450f444d87fe20c2225c73110711126318859e8813273c20444479c6e0f8471c44459cfa121c73f444392ae103221ec7ad15321eaa218c78d158a1e2a20fce8d04ca3a3a20dc76b0eee1e9a205c6490c8e08da204c5bf0cdd0ffe3f283fe880f1b4455b86d6880b191432182368807057c11b44018b7208da1ffc7e3046d0ff63d987b514610fee0bc823a87870f0c50c43f9936a26f451843f78e6e1e8a1fac3af14ea0ec21f9c1ff0475) (ReplayFast.packedGroup 6 0x179242ac4870bc921462078a690d1d01461b88050909b091411f48498056026409a802688a31144512482b834e069411a482983fa081c36848138312063411c478788fe11d23c1c7830f0e13f228cc21303fa04cc0fb44878a32121c50f48118ab614821a3c347110e2872406c8b7117208da405c62d142d1a1e1fe8687071d202645b88078e6e1b5a402ca1d10f61402401ca1b0bba159c149451d8842288c1b3851c9003284405d8a4901691ffe50880f50fef01ac05b47f39c2a38b23f8ce151c510bd67038ddb05e91fbe6d88dc48e27361c6d047119b0e366a387cd5f1ae91c361488d488e1734d46a445959a6a353a2c6c5950b191c2664b8cac8e0f325c6594705895a3202381cc6b19011c066358c86859b0b3462d4143828630da37fcc21186d1bf60a18c308df73084618458b8b161bec3898e088b17162c70b46fb8dea0bd43888ddc8deb1b343878dc68d9b170c3868db28b87155c3858d9c8aaf155c3848d888aaf0ba43838d7685d30b243828d6085930a442e18d4a8523155c14882c905d233fa2abc5571a6d0a462e382910e0633122e3c5ad0e0232ba2d6c5750dfe32622bac4ad0dfa320a256c4ad0df631b2256c2cd0dea3172166c2b3059a311a159c143056630ca136c25300260c2c1364143853a050c6114093826e2852032c253012601a40cf80648903186c0ca85c68893286c2ee86ef0abe1b321aec5db116609542dd85a508910a2e4f585ac80970d74025427184e22ebc1458575178d0a76138829d095a2ec2222c48108891ca639484448e8b12043a247ed8e521d123f0ce351c891f467198e448f8b38d472147c39c66390a3dfce0f1c451ef67078e208f4337442a9478b9b5236fa3c4cda71b7d1e166d48dbc8f03369c6de477d9afa36523b8cd7f1b251d766aa8d6a8eab355c6b547539aae35b23a8c2ed1a8109be65c826e8e9f32ec137474d991e328a3a5cc8d19451d266478ca485c7318c63b400b8016314a165c00b18a109c6165827117150b2e5c38b9e85373a5414d42ab9d2a3a6a048c09118750a360488c38801702440058c3c84f70a3461240918e920aac17182cb012209ec5f64749851a30a23a3c28d184d0a6e74c829a883f3a2c20f44459cf611123a2ce79088917a673b85e88e8739d42f444819ca21202394ce4f0901165e72585968adb39242b6458b8e2638122a9cde30aa50bf66f082fc8913377c244858b1bd912262448dfa8e271c443898dd90b1637a2389c4891bed1c466e1870f9b5e1c366cc870b9b0a1c266b987079aba1c166a385c38aae34ca176cd0505d90b7668182dc859f3404167458d99fa0b222abc2e90b86163467d85571a1516362c68d188b87348c693426f999609ba15accc905690a7e663829e8b2b330c14842e98e060ba42ca8cc10b8633422cac59519bd1c0e6558701992a1bfe63f86fd98d21bee62c86f598860b3661782b38286307a14ecbc50515050e2ba8143059a0acc5f38bc30539050e0a18c108aeb2eb4256cb8717350a1e58d8286860f2c64143429b860e0a6c2ba8ea285370a6c7554307860e12b42ba8ea0895b0a6c7544481895a39942408e5a895b12b473745978b2e398c2408e588b2f12b4736456d8ada39842408e568adb12b473545538aa6162c6f84553891237fa17ec2fd0b1637ba17ec4891bf90bd617a858b1bd50bd62448df885db0bb417a85571a250bd62c68d2085db348c69742dd85ba0bb42ab8d1085db163468f42dd9a4634b2167c2cf05ba155c68742dd8b1a3472167cd231a550b2616482cf0aae3432167c58d1a350b266918d2884df09bc16485c319b10b262ca8ce6856b0bf415a85c319ad0ad62ca8ce4853f0bd414f85c319a90a7e2ca8ce285230bb414885c319a50a462ca8ce0851b0a3416e809117d60b22146c14318290a2e14582cf056a0a7c5f4428b8286304a143c2910aa615b414682870516165a2d4c5a9142d1bce72e84391cbd1bb645c85a50c72167a270c843107e13841b045d580021d8c39c87128ad7286c09f828e8a0f0ce42ea436d94361bbc2b5435586da0d54283436d90c60c9a085c25506da0444085469984a6022403a80648947289423f84a289bf02940ce8215029a07da254ca1f07be137a004c009095106b60d081ac845308641144667944a266c45b898686bf09541af438b87162892332c61b032a2f045df85890b8e03d4508440d881a288a2acca170cce2a6c33244718a52095c34c885f0ab1037e2388a2481b7036c06f43f587ea287a203c4071435021e12b80868dcf11c4512446988d22892239c473144919de33b8a188ce719cc50c46638cc6285a330c661142d19d633a8a188ce319c450c46d9800e1c22177c2ef14391b5e000871284c7098c4b246d591c6287a369c26513b512be002875484cf099c25740b7816e2842368c6d314351b3e3678a1a8d67095c2ac46a59016287234ec807143908fe000823e8d2b202450e451180061442130c26111590eae1d58a1e8d27095408542f185e22872179c2f314390bde17b8a1c86cb09841b245d984b21762348c25300c902ee05d8a10816702cc50840b5816a284205cc0b91421009e11e802687670ecc50f43af875e287a1d6c3ad143d0ec61d88a1e889f098c22740598006016220ac4151445103e2078a228827104c51144118822288a2cfc2550b3d))) (q (q (ReplayFast.packedGroup 6 0x62c1c747158e2a1cbc36b4a2b978203b45df456186720cb2098c13101fe08da2aec55d0ac208da489c913143128a60218a20944f27144e98472944300ac0134119823204a42bc4a0f81fe03f42bb457d8afa043c2bb491b943214cc48d4039805200e40134a0d943e285c06180d10b4e22940e58546941710dc20c4a09942e19fc2d3854692871cfc48b44259286109450f41bd8c9e06f4331407d80fa0c0c11c4587835e182a2c2c5870b0a28c2503ca1b03fa04fc0f74a05944604fc501c423081d25661c78959047528062118a1e93ff22bc337411d9436026c511811d0ad62852157c2af047105de24b847480cb01d4032416b82d605dc2bc49639062258c41d816d047527f64e289fb8a7e20c24fcc389075d27de71887e111ea27d671f844682df05bc0b3857893e738ac71d49f1890a099a264cd9f1b690c1e50c838f0a921322138cb9904e10a1e1838035050d27be1c7892693db34e46a649eb9c6e24f471c404d816e01340594191987e064462049e3933a285a4eec53b046d276e27c889d03ca27664228535106d275e70c8e2a93ab0aac14d498984d616fc4c449d1987e188c62049c798ce31ba4ddca190b6618440e18460931728642d98677038618424b0c0e7142524ae27b823689cf36ac2738dac89b719d40d7859c87b712fc0b98500833f1c6436b411d9436026c191833b067228741a3811d1446067c09f8a14833f288c4c584da823b286c04d819f06460ce450e811d1446166c44f834f14260f6c536892b027e2852495ca1b01f607ba1edca19131a271429f8960833f286c1ed859b113e24aa0cec19d033e08d24cac20d03dd021e0398086931728542118a1f0e4a250c09048eb8f4e2afc3d444ef89de1e9a099ca1b03fa04cc0f743db9436026c51183db14da265409f8a1487b7047450d898b07b628644e288f7142d0f6e50b8a19138a26741ed8a1d1532240444f89bb11d5262e08e8a19138a286c04d898b1432271447b8a169317262c50b4995943603ec0f7498b94322654193889f11d6262c29b8a99077d26ee29b83be936730fc30d8c409363389c22387c31c5e38fc47a49af99ee094467c49a79baa0d1c6eb499f99ee1c9c67c43db943227144ce88f7143a262c44f890087b30f6c1ec4997907605b4418499586720d1c24d498f99221a5c649498d938a14fc11081af0ce9262e50c88eb0a6e257a4c4c1190c21259e33e8966930f13e450949858b4e247c30a45b7943219fc2db40fb83fa285207acbc1177e03d407d82389303167c11b4979837e151a4bac23b06c21cc441e49678d0628c24b2cda31b71100608684008a9736e46e6411d823a286c04d8a230ad62852095c0770af104762a58a251436026c0d08a1912ce25941918339068e166c50e889f069e284c29f812b023a1e4c3c78725143e10944b78a2292cb286c2a58965125525be21a868e808b0114424411d823a04342bc496781360cec19149659436026c44f83208a97152c50d809b144615ac50a49638e6220ec0fd87ac92bb25744b0c361106d152e5128a1b0136285c2cd8323113e0ce42a5495f871e08ec39887ac92bb2a7c29b890e92b70ce419149598e421e42200c11f09ca100430949539c3a25467178e3e92970d3c2cd490d84d208e247ac7ed0b2e107c3a182ab08ba0a6a1ecc3d9145d04ae08d812b0af1237e152859a835b068450c88f7153e06b241cc6810475152e50e81a1121a286455c88df0342286450e88f50a7e274c0d6854b1071237e46f8a12925b31bc642485190a2288a495c7b709e21e9c5118443027e2852493c78f15721e42492c5270a412486511843711c90fee27c84bc8753284c29f883707520fec2be48eb943223ac48dc6810ce92456294880e907320e450e48df91be274c54f854b035a20e61b0869d107214a4398823a921b068450c8a1d122a06844868a18922b23dc24d836115361a9438f823b12271a0429b86749217284c44e890a9223000411b490f86c208ec398883a921b274c54f854b035a126a46fc89f1432237c47b853704761cc4188490b942614fc27c85769203026c19c832691fb13f40df868891f3139406648f7943216cc33f86768b03160454e84b882431e340908794893728741b183610a52126a47aca190a7e237a479c36104761c7c35248ef944604fc476ca230846136a475ca19075219d433f823a835b06840d68a1891d3287439289ad0a0123864708a2291cf14ec29048e59446052425848e38a4e198246fca19106e237c33a48e1829210fc25848df8cfe0d820d6c5b30359236650e823b06c214a435244879362121c50e48d7943a14a440241718c9e05c42a348d5943e218445248d1943a26b42f048cf812a026411a439187220e9423948cd846e22ac06648c9943219dc33a85b30a660e3a2dbc5b70ced231e508803101f602d2462c2111461215623f8854917704dc25b48b5887210d43d1468b870222a2343c38f0d161a1a456c94f04d522ae2ee85db046d22a62ef840e8e5704ec11a47178e2e1cac36b41e58f461e9c0f28544914f287429389ad100b287439288048e6708ec1c787330f59229650f86890d1a1c842d3823a91471a340fa84fc914322c4459823691131c6c36b417b943a14a4331817b0d2921f609b8a1490ef026c28c4861923a247c11d485d87020d9c1bd8a1f1336) (ReplayFast.packedGroup 6 0x285a393c7a10e4d154e2a98726859f154c3de429f853e0b3a3dfc091189d1c9e39387be962f1c9c70f46f5891236c46e542ed85ea267c4d78a390de90b7616e899f05da350a542c2dd1a7d274e16e8d3c8913122454242fd9b9e0bf224fc9d3093e2862103ca15040e284257ac0c315e903e604f80f8810f00840434a999422039c04480b8835b068c0d6417b82f6285a53aca250c6a199a514c08b145129ce511895706ce1a3a52cc75714e9263652c8a229177263450c48119176288a404c7e31011105e3198527102109b621c8416826b00341364041808204d21f6c7e915310f9e71b8e3907ce0fb2528ca51143524f65398a1c812f025c49e452f8c56148c29785208a3b147451146ff8e8e1bfa3fbc7f714212c5612a82348ce319c450c4b13913e22744488a13014a0c9a588c89d14252c3e4ce8604961b27143024b0b86fa0dfc11a4b098c6a17921c3c387047d2c1e4cc8a24960b04fc50a49ff944a1f2c4e089fe960710842074b019b9a0bf257fc4f90c112bd657a8a1e95fb1ba40f24afb8b722bca57cc7cb138a20da57bc7cb14492bd643085a70da92bce2d2859e8c2704a4087861295e306840bb4aef869e0cb204ec09d14212bb63d087bc826b022c09a8a2095d70acc54384cd032230b2181c3030b9a2872523ca1301ba291c2504ae99b6a2b9e5428dc909112b964998e3895c718fc31e8236860736ac1818dac95c3008400f80f51421152e2a582fc94ff356453f8d5a8fdf1fbc17a44d58ec2135256fc89915bb13e43d34aa7942622642bb4a438cea2a9c3394487890e285a4a9ca43142103e618c892481e70f6407980f90711191650c8c7b0ba20f566428c9a853b28445cc829c83bf1c9c4a941d983be07645174087863e021a1e6c3cd00e20f5226dca190afa136c1d44409881228621d3ca190a7a19141d34adb8fb61f7c11b440b943627a411b840b0aca0a4a2e0cca10b8231ec6424a5183e629440f54245848a0a5a1f6c3ed145d2b666488697192525861c98960822f045c50a40898112022c11a4ad19b7238fc566cdcd1c5e0bf4565c7271c392b0e36e89410cf12b0621b83cc957b10dc1ea4a4f8ace159411b40d981ae293c06c4ab980ee20c2179c88110f60bca2d4ca1f0b52185255bc06d01712926448883085ef19044e2899085e3287417b8a4905e12ad6375859c807f00fc06d406d80da2842557c93b000608e2549ca9314352aae31a899d13212aa632089c3132106be0d7860e8e771cec36b4aa59336264254ec89109792a6645b88888e7b1cec39e45698ad20ed452148898ebe222239ec73d0799144e4488512952f08dc1c9873b152b1d7c36b4a938dd2200a548c8af12c327044c843b58ac625845084113942e044c08883b48dbf284436f8a15006202d21dac64f1336287a08ac11507be0ed208bc1170b52287a201c10903c2100a547c5ab1ac52a3619c82bd06450b2e3ca812103f608ea0d1c2cb0346286252fca1b0136281a0cacc3f188206540cc8238897313e425c4a3b81d203ac517445f944a11fc22f429d84e20a745158ba893ef0c3c4ad48f584a218bc36b46f392921ed447542cd859a1bcc4fb42cd943e1bcc71887e114be23d2143ca39185a28441438b99183a0b324d8c6f31361269e37988f48e531bcc39447a1934e1e8217aca3b134e0bd22b6c6f30ad9162e51c8a3b134e26bc4cf858b1c5912264d384888e8f28e43a3458d933e1632148ca39133e26bc1488d4e859f267c16745ad947226bc2d68cb285bb267c16e4751933e1d4213dca3904f5050e4d78a390285024651c80908aaf26bc4cf8a390aae366a164ca39133e26bc164470d935e28e44cf870c8e0b28e44d787048aeb28e44d785748b8726bc4cf8a390b850ba64d78a39133e0ba46ba46fd935e28e437e45c7947226bc2e34a89935e28e42d68cac950f28e44d782cc856728e44d782b2853b28e44d7829c84e328e44d78270895b28e44d784ad190d0b8e00582e28fdb1bcc3f644458de611123a2c6f30e89165e37985968f7f28ec3df47bd94761ef217ec9a705f9154e4d38dd30aa52a1651d8e0a8e4f28ec70642518e4e094450e4a83893a10cc1a9822504f92a0650880e7006202ea53ec1230d2516662cc8a1a94f7285409f8a228fb3287411b87d90e32140253cc14d029e08d253bc5c118ca31ba34bc69b0d2e08ea521c0b9148602da53ac739033d29ce34e8ab90d291f663eb87d9046d27fe4cc89fe94db288c21f814b096129a627c894f0f4501b60368a1694cb289432089c50cb9298e29b88348e5b08ec39683f294bf38fc72084eb1c4e38aa52dce37127638e252cc429027e29362078a8b0821292e3b28a45912221d2520c2ad1a9a28fe6988d388ce319c4557859c91e7227c195462f8eae1d6c11b42cb8c5e285a146c89f1122123a005ca3905960a346168a3d11e6002a146c28d001528f60c88c1a9477288c70083811c0528e65f18a3917c62f9408b8a149473287c2d48be48de71bcc51149af850e28424cfc99f135e28724d3c9a7142123ce13d8090843723cc50e41339436023410d8132827b023409e8a28946f04fc20cc435083128d6508809703fa00ac0594a33886a0f32516c09b12b524f609e8a2085a30b6c16880b2807700ec0148026927724f449d823a8baf285c50c86810bae059c33a472f8f52)) (q (ReplayFast.packedGroup 6 0x2f564db8a3097a718b450b433186960cc41924bd1850611a25d6c4f70775201e38e8806974f1a1411c49b1888a17a44d84ba3983a1b325cbc7250a012df650f8723172d2cfe38e87390dad186e30d8623047506be0e181ae8fb3324464d410f821e04a4306463b86960c9231cc99d142d161e0e18586806f18e431d87d8805300a401b4b218e1a1c3a3b8c38f0ee12bae2d0823a9473224459049d5958e14b23ddc7bb0475265650d81f9132926be39f89ae891b289423b848d08e526c620f845d13a926be44e853f139e20ca3a1c74308b9267e23b847b145d1efe39b843c853b2df414e41df974e2eb40ef42cd975a2c5c16689b1167d1b365d18b7d15d512265d38ba316fa1222176cba716fa2e8c17642f5974e2df45d187bf05ea267c4d78a390d9a37125e7cbad05990a1e5be8ba3050d269e5d689a68b172e9c5d18b7d0f7e162a387cba70e1d0a465d18b7d0f7e0a422d6cb7d174616b23becba70ef9122e5d3848a82872df40a14557974e2df45d187bf0aad1c365be8ba30e191c165be8ba30e0915d65be8ba30ae9170e5d38ba316fa1efc2e146fd96fa1bf22e3cb7d1746171a544cb7d17462a22543cb7d17462a1a159cb7d056509c65be8270899b2e8c26644ad97462df425642e397460b8a005cba30016318c63c441f975a107a22ecbad08b92f365d38d7897972e8c6304bc99746317a5e3cba71af51e761d983b708e51506278879d0f3e0d8425a43998a820e641fe4037806e009a235ca2508e629bc2354363837a0d8a5e2c32314ae0caa41cc67f10712f0e0888692977b045c32742e98be20c82164cba3174e2df4164870f14fe0ba243bc19d10ed24ee5a6825712752c662d28b18977713e40b481e497731c0c383c707053d2ede512899b16112ed6509889909712ece0b48b5497631c945b74baf944a1f4c5874a7f94fe35125d6ce85093e3a1a5d3cd6f174e35bc3e78d70974f287415e8d70974b322c2e0485588fe2894243885515ae18124bcc1cb12f11a1634281dd14312e8e62a81a318ad2e86511842910a129de50c8c7d191229da5cfce3b1b3e2d767158db516b92e765658e2e97371d8c3b2823686ef0ddc25f4b97943e2474344472b82821caa5cac70b17271c242c64b9189ee1ea25c7cc9103b6324a5c6c1dd18ca324c63783d49717085409f81fd011a07da5c4c34f011e0c92194c34f011e0ca25c3cb7d14262eac51582b2970b10942084b83846e2b6c36b4b81858e0c825bfc29d16fb2e0c04e8b84965331c46428b408347068c5948a1a96f7274c6a84b79929e1eba22fc47f06de117c5378472952b1f6c54a4b778672023c1934b758de2253432f4b738c6218cc11b4ac9943a14b4564869c96e328741928321110e1f9c25f4b6f943a21ec25f4b6d885210425b5c361102a20742be434986920ccc1924b69828204ec1b54b67806a00cc3c94b65943e08e4126805a96c728440738b508beb286c31a85f496c30a7c64d8cb096bf119c0f64b5d95ce3862303c1c70c150eae303865c824704441d5410b8246042a244c7bf091228e44cf89af0d9a372a14fc7bf053d0bb63df82ec8b1b1efc2c642b58f7e0ad23a7c7bf0e9d09be3df826e85931efc164470d8f7e1c32174c7bf05d12d6e50f847f06d20eca559ca1d133a1402303cab30c0d2d6603685210c76285a109ca1b042607aa5abc09b14212d5644c81e496a711f41334b51942200c44004b4f8b721bb24e3ca2306ce104e21184128ee30e5c27887328aa328944ce87cb0cdd077e69c8d530aa21d4c6bd87711b1e1e046d18aed1b721f0c58081df134d0e7e51287d3073d26fe51289e90fba19723fccc9f0b8217444e347f5944a19044f289bf0c0905ce0b987f90fea0b2a5a6c3ef07e208e21c0c38114451a5e34b8a16969716d430b86109693288c214813f081d26ee50c89bb153e262a571ca190dd22b8c11b85b908c12d1e398884109692d164c78a16968713e4377818a8f8335643e08d5a968332746328702967f384470c4b3794462cdc4544aaf87e22aba485c90b0dee284a3fdc7fb0ff2185259ec76509ee1e8a1dec3bd1c4d2cee00b801106d50abe37b85bf0cf5029e6ac8d5b014e0aba4b7ca2312de299c261421b8192038c10d49d9942e149c31d864e8f33276448745458f321512557c3ef155d2ce629d8576966f10a450a4aa993d22aa2523c073148d2cd636d86e30ca514166ac85051ab52cce2de859e966328943f3865c965f121c23f86688f7f32fc1038cbc81231efc0488a6b186902460488c4c94d730fc6208a6b18592cb615c895a94f729ec4548a1a963f1ba437b8b1f143518de2c4858f04750bce04d848e80f321ec44082f300f20bba12ec25d047d11b631386350c6e28645128497057211b2595c74104be1e8a3b0c76111f125be1bd896e945305045144089811204d236aca1f0daa2aec3464b298c6e285a593c55b0abe08da419c831158e20ca592c89f11220caa591c86f06452c8644f889d06422c7e0528a12963b307437f8a151892312c0c88c2d0df5272e50d809b03fa129650d84a503dd225e37c88971396197a58dca19138618b42db88390ced295627c8a5494e317346da4a558dee09aa0f9ca1b03da29540f9474d8dd60a4a3a4c74d0e9232446498c8918fa29c463d4b19943e266c27e47bd90f61f4c43a47a1935a) (ReplayFast.packedGroup 6 0x21ec3928a9b11d205cc2d385b30c0e1fea65ec75910f622440d68cbb996e24564228914996f0e3c65b895e9973173460e827b012231cc6448c9f182a274c6a88d67114a365c6d18db900161d2c16e875d0efa1e1458085531c4e30b450a86cd0e062e4c385870f1b1a367c6da8ae7162e0b347178e730fc22fec4e287ef12ba27442ab4cb789e223aa4c0c8ab130132d605d803508de103a230ca9f08c132ce278849a99631cdc57148899142222411b4caf8b7e26243088c63047532b611b88a11957169427e4ca5850607f40fb45598c4e20e42ac4c958e7e22441ae8c9499471c040bd4c8d9156323411b4c99840e07f43ec46a1837a1a9c350827e992f06941c54c95967a08da647c1a70715323627b86e904d5321e38e873a9907168c2cf4c8185560a6a3ecca1b0c4e1ba42bd45c58b8a1f6263fc10f047531e6101880098ef118454f88f68d0f1a1c33b4c6d8c8a2fda635cbc10c6e2efa634c7e10332269c4d58e3e98c7185c30c8a3098c3284c29f889d141e14aa531cabf14c50f061e283c108d1317e23e82e498bb09c437d4c5b9aa231666b3859298af365c3884c55866a2f12629c36b05312fee70d8e2b1c82165c22282ab17f60a6a625c55d121530666a88d670efa1e0460c4c4380660cec0594c3b8dea0b3260ccd4d0b2630346d18c18981f285c63285d118012fee22e856d1c7638f42238e110fe12f2e05d80b5100201b44684b95985a02bc4e885050aea2e52175cbfb143d0b9650882e505d611e451d8952979336946dc4b8d949e18fa0cbcc3f032e31022cac5950b5630325a0c5650c7d07c607280e901ce07c254dc87b16de1a9654d86a48463080c1ec4193832608c22e2cc7d143217145c68b40978f303c61f4b5d96ba38ea557ce37155e38e230dcc3f0c363102462c5a70bb11d3e7398bcf18763862044c013002a022216ec74f05b909be13782dc8ea31d3c3a8441f84de1d42155c41f05551df65e3877c914b2f1c6c84593978e363a048c09117950ad665b82b48b23312c5e445898b2616242c78591118a22925b8c48f16e11d363a68a1a962321ec44f8887064e28440478b1097db310c50d4b97972e28722ccc59914352cfe4588b3e97172fb450e48078f92201a57ac1a11715117e22f8a2488df10a4212842308de10c2505c0d115e903e604080f8912f255444b45698ad22842043c01f010d23d605480ad11e926c61b381370846282a460c3811181012627d80488513045c144458d93621632628c33911a1313e0b4838e989b0ae45bb463f90f62912204ca190c7e14f43748408807f284c073803e96971b8c5a5492992521b4a55ac5bd156913a627488f898930d8449e4ba797822efc5d380f4988f0ae419c8322956b286429f8ab4988b36e46cb8da284b7096c11f46cf840e07f436749258a7a249261dcc3b15cd2a26544858c9863329c5fb4bdb9432273c3748c30939327245ed4c438dd2189c1494c3d99361c1a2a5cda50a9505ee0bd8b28987736d4391cd971b3d16b61b088610e4608ea142c2b905090a7e2d6829e8707068410a838297cf0ce4187832284372f9c10d49518f86254261cc4cd0e0130de4488b3c8f831f843e049b198ca2a221adc4e106b51cd62cb856d13611c8e39a8723095d30ce50c89cf0a7e1bdc618c5bf0ce1132626482fc8cf31b7433c4b1d963a2f225e6cd651799072e50b85a70c2a072c3304c2b942200cc28a8c2a985f08643294c2b816a07f43294c2980da254a5fdc3d917f507c60758a1f06d2267c02d417b984a326a01bca1703e200dc0de817a98170e3c56f4bfb933e0eb25c6c4cd000a2e340ca4665899a19946204a5d97822efc60580f4875b0eb450f447b9b162fec5e743ad876629741d64267885611ec19e820504cd1d36593874c882f14e420b41df9a62077a613c99d144930962e88c7c8ccb30743328a148e131c242c64ba7800a18da0edcc911926076c5d34c218446035a2e2cc7d19362d046108ad883bb32446498ad903ba076c2e24c23962e38ba0fcc1f903ed1c262f487088f8338fc4d347bb9ab2356c3e087ba984327442664a8f951e2f3260fca1b01360a3a60dcd4d181903de07b80f28ccb13343668665187d30666dc8d8b1602367c2a98c1795d20b3260accb50569304e71b8b4d1c7130466248bc8981f12046204c0d9ac62f32605c2590c6d0a7613d8091179631d45d28c71053a1bec2664c09806a00cc3c64bf38f1636e45768b0117e52b466b38781178e2bb46c787c31b462b42603c4cd18e130163778afe8bd31334381445d8bd211725cacb950e1d300e69d8d4c98031c0c5c94bff9b3e2ff66b18bcd1b152e5e4cc8b9695a32b444d34bfb9c322fe66cf8ae897ef32c414f4bf5899a31c464245c78b8e16325f9c7c3159625464a889a697e30d844af823b071e2afc5f7c71f095d2fb6392899907b526ae71b893b1c7114ae593823709ea03321ccc52b07311d862748760934b26ac4d28a3085470a8c5104beb846e2fa629d84168b331bbc2cc8ab105410b2638682c90e1e0ab61568d3097cf2a6c24d4be58e161c3a5f1c7190e752f86422893c81b303645094b09944a26745844bdf944a0ae422f4bdd99221a146494bdb8de2197a0bdc17b04752f6627d8026977b16e42cf4799913a1e621d7c3b3075e121c5de4bd78e4a14b2531c84514c5)))) (q (q (ReplayFast.packedGroup 6 0x2c3a482dd0eba122c3c08b010aa628543db87b1071e2b6430d8575172634ec6a68c0d1b16367c6da8e47130a103a3f0c8eb0c5e391c207835d11ad1d3e27c816888371bbc2ed88ab164e2ce20c0c6dd07f90476377889d09f2047438783e90eae1cc420788ab08de2d0c0c0860c839736043d087250bc2140449e8841183a09ec0488c2d186a186c6088c7517322dfc37d84cd18e2322c2e0800b0e9228545b485ab1a8a1e8423e85cd1b2e37043928a1718ca1c040bd82b505ba1d742458781023a284c5d58a2b011e2bd42ba8325194e227c1a58bf7150a35446b385931b4636e45808553083618d4723840f084a10a421384231a62076470881cb1a722e4c565823b0b2a13c45ca8d8b097a1c443898e270fde36dc7178ae70fc22fea20dc5cd1b2e16ac6a28d511ace164c6d18db909161e0458085531ce6106c27d84f114422b641b58b93034a34ec0858d4d1c2230345658d8b1c8e1d3a20dc5ab1a8a12f420d876d1c8e18f220dc4bd0b56351465b8b45172634ec7238c18823b1c94377889d09f22fa4387841b0eae18bc20788ab0b4a108c08e86088e1f227427c8bb317d231dc1f4412b944610d40258049086610b421c859b113e36042d58d450f42285423e85cd1b2e307413d8c2d186a3704048800b142e31946398b990e922dfc37d859118de322c2e0812b00da149c61d8e470252284c5d58a2b15ea2f141a58287194e0cf419d85070e0230540ec8d31108205ec16e89d30c362fdc3ae8d510aea34e42458d6717261e042c985950e16368c6c5870f1b72367c538871116022b9c3f78553162e386c71887e117f6389c457835d097a29644954c3b983a09ec0488c73185a30d45cc8b7f0df616446378c8b0b82002c3a4859b0b5635143d08a1508fa17346cb8dc11ce6323c14c8c970342329c60a82dd0eba122c3c08be114262eac5158bc506960a1c19e833b0a0e1c040ec8d31108205ec4e9861b17ee35442ba8d391ace2e4c2c985950e16368c6c5870f1b72367c538871116022b9c3f78553162e386c7238bce8257166c44f8c51127a2f141918a13013a1bbc27c857710360fa2094c59b113e11f437784f907d21d043988737047e22ac5d98b430c1a18bc11d812904aa2f8446781a70d3204ac3484be18b36227c37784f907d21d043988737047e22ac46782351686183419181410476221c207811f08dd2ece377889d09f20792200c72b081d060608f823a823b060c27e40499422012c5118049142d03162a18169013a2cb2024c4350866370421c8a1518ca04745b482b9009226b45c68a190dd2189c02e838f147e2f844d68b8d14321ba4313805d071e28fc6a285ab0ba231ec60e827b012231cc6448c9f00161d2c6168c3517322dfc37d859118de191415a82dd0eba36042e68d97142a1504723840f082e149c29e8925081210a45098bab11d224f46988a2b050e22141f5884106c2274c381889f0c3613c438387a50b8e34e440c8595183219d465c8e730cfa329c00482ff0d8e30ea024c2c316d2286c52f8c1f03fa026c141802b14420314024411d886a286421c811d147e2cb208ec9ad14322ecc50d8a5f027e026c10c8c1f034606b408e87570646103c4438c51093611bc29384f10802047c31781810c1530ee310860c97c332dc475889f09e20fac24d4bd9922632da5d9c9ad171a2864374862700ba28fc2cd8323113e314465b85270a812e362948be0950332dc4758b111965150e2a1816f1279272e27c875713950f6e1ed82cb097d14964228525127928fe04e808f1215272e31788ab0a3d235e214863d947e30622a0ca190dd21d5c31788ab0c7a16e430489bb0a81012e511804b086d132e2b184ca8f5336d417e470d94261bbc44c8bb28c0f023c577447d943604fc4e5430d950a3542114cdb705f906c60d3869882e713c43d4404b942e26b451184350eb2012c508887b0e4a10e450a88910c0e245465b8cbb144610d450a8a110096181c21c88910eb21c9443d8a17135a245465b8229086610b4545808f02e60ae4235847d05c905ce0258a11142a288c57a8ca7086a181c5158c651122173450b89ad0eb216ac54587250872360454d88a711ae2e644238841196e186c06182590b4e08a4386887b11d201b40478433085a2a2c21c86e90ab2081c5408173028204ec5b48299191e06c411a808704ba08e20b9c08f10f623a40368c430eb232d4075831f01d205cc1868b8d081d05ce43d8725192e323c235899f081e0974212823518122f640b9470d98fa365c7238d45185a30745bf86fb099a09ec61a8c1118de1c040bd8bf7131e1c0c5c98d3b1a9a30346c5809118e6322c2e0800b0e92305416e875d09162a146a88d670b261e147398a151b4636e46cf8db505fa154c4c288a9081e2d0c0a0813b16d22eac647870d046a1c3c0008711192a30ea65dca1317d213e45a188b518ef1cdc4554985884a10a42118d31130a1c2c166870f0e221bd25c6c0b316a700d42374607943604fc4e542298eb21c944f48809168222ac5c68647117216bc641404b9432285c02586270dd226b43928a23087210d4114422b840a2d4a114c75910f6224465d805d943216cc33f8c768097285c5088a23142a286c09f8c1f14be08644d68725087210d465e40499796017401682290092012c11540c58056009c0628bca82e7) (q (ReplayFast.packedGroup 6 0x28ac31789250a4e105c3658c511756329c192828717ee227c31d8d390b2a32e2168c8b9115e285c2148d310846384450885ab143227146a28dc10b9a31ec50d8ca914be2d5c0fe821911ae18bc29e852718a22c8c1928d97113e066441b8d8109ae2d4c168463d983a09ec6168c35142a288c5bf86fb0b22286463d809118ea32243fc800b0e92284451285ab138a35147388e471b82173450b8c650f8231bc45788b90c8a0ad416e875d12561ba451f829b0c7a04fc207463d994e2fdc54287e1081e18bc0a0813b0a4e27dc6c08b971b2e1db431e492b9446285450d813f081d235e50c8a170c5a01743f0ca19142e18b44e28913071e1c944cc866511d6227c278836116e11c163828a22876f287c1b482b908fe11441db83ac8df3224c4e686f90cbd1c164ab8a19142a016c21a8a250e0a27144488bd30eb2285c332821914be28423e0ca250c5a1542382c9e90c82271431c86048ccb01745ec437186e2103a31dcc7b181e28622e0c987154d14e660e827b012230b461a8b7f0df6164463a8c89193e002c3a587510eba122c15a89d31aa2359c2c98da30f122bb47138a15183236e469c8b010e0e2b2c3828e2f187e31044e88c68833335446b385931b46122c713878115da306469c8bf7165236e42668b01187e31044e88acb033238bc4d587c08773277c36e86528737284c5d48664860b20dc55f883485d727a426541f187262aa20acc05b142a012450f842306de2142062c4f715c5016e50a8049143e0dbc211805b143604fc207405b80b628540248a1f06de108c5b4840e80b7285402480c51422287c1b78a170736125c172843508721d6450f836f0846285c1cd805b01a21c3c5098433085a030c448812910f622a4207815909f622d40c58741047e1cac0d38c8f0d3201a44f4806d06c61a7c31f41599426023c50f8267084607c41b78a1701b60c241a5895305d601b4101820f037a02d425086df02b201cc4fc42e5834618d4234405b886a22443ac8497143e0dbc2118a17025210e418282e5196e11fc5ad878704ae016c1dc8a11034e069411f808f046a1cac014439b943e0dbc211839b16d2103a1cdca1f0846285c50c862705361ba450c8a1f06de10e421a85390eb222441728cb708fe289c4894173871e05ca182ca130dde1d64509856311322b7c27c8c4e8253121c4ce846a818b2844219842d0092287c1b78a1504ce03140478305142a012450f836f084604a45b4840e860b286c52f820d05d60ccc31d42ab81b60c144a9429b94321ba4313805c83972e341c788eb09e20d8424d893d068e30a2094ca150092287c2118433085a03140f8808f04ce17346cb84350b5635142238dc1183a09ec6168c350122002c1b78c6518e61d2450b84391c2614e40948bab04e21bec2c88c6f191617043f08af5165a329c6c08c1505ba1d74245878115da166c72381cb113e0d2c69882eb13a6065c1078d51099a359c380817b0b262fdc6d18d391b7235345808c0d1596362c3e28d9f1b6a2b9c70c8e31179e38fc7398597088a0aac14d845d0ada38ec7158e270e7e12f41cd84fb00ee12823f0cc1d04f630b461a82710df61644637808f145616ac6a28dc106de285450c8c7b0c8a1744374862700ba1f842a0859b0396391c5028409113e34c46538b99050e2fdc65c87031a722e4c2ca47e180ba28641b782e516ee11fc44f8a2717b10b965c6838f150104a60478267086a10cc216842306de10e427c8181113a1bbc5f483e90e821cc439b88ab16860eec09382e5092e0f445968b8d047632dc001862f081e0e2411f812904aa05043f042e597d213e444e83e90e6e22ac3778a190a821c3c4ed8b8d05ca289a3f0c0670469031650a8049143e0dbc21187e1142a012450f836f084603145b4840e818b10d450984f9087222741f487410dde1cdc20d83bb024e060450f836f0f3a286424b83d10c1a2d0c2118a1717d21cc429c80c5047604a4001811900da0e2440d806b12791f8650d813f081d1e7650984f9113a106c485851f164d14e6243899d0f3901265118049086d0fee2d38614821b1edc475810d0f250dd63ab875b1959012651180491515077e29c85768093284402441cb8852143c207814106e9060644e83fa825726b45c6411d8e7e2274534410b94762f2a025c707184a0a7a024ca1514460124025847d0f42042c4228507023a0ae45968bc5164a027450986ef0e9d04765c68a168217288c21a804b0092285423e843902160ce415c8b2d178a2c9404a809d14261bbc27c83e90aee1cdc29d841b17c22ecc12a862e8217288c21c804b009210d42168433025637046cb81cb142a2da46c087a108fa173460e827b185a30d439280910016285c632852718e62e643a48b7f0df616446378c8b0b8204745098bab1456023c57a8287194e1c0460a817b05ba2fdc542818109f613dc2788a2114b60dac12a81a5021618bc11b8e11167e20247138e731c8e143c0ef418198ca285c21c8a150fc239cc2078425084606043ad862f101a32aa0c0ca170c6a23ac404838f1156169c0c586150de21b8c4bc893703011f8660e827b012231cc6168c3516fe1bec2c88c6f1916170460a8a851a8a16ac005874905ba1d7421c8a150fc216ac60e827b012231cc6168c3516fe1bec2c88c6f1916170460a8a851aa2359c2c98da31b72) (ReplayFast.packedGroup 6 0x1c8c6dd4411826e1042612c425081d3086243899b08d5306609f85df143529ee53d840e98171d64605473d885a10cc51d43ed886e0dec5278c190e7a0fb260cc56707c615944068aa306f22a9450b48539336285a425c84b10a628c2607c379138a11a239dc71b0e752ffe04d8c468aaf155c3f782f517f717346c14beb8c8e0d7a5f0c17b17ed2f6644884b495732ae42504bd391220fda552c63515492f3e0448a10957b01c455e45d58ace15941c9823707c617525dec06b12a52a5e3ee8a969767287c21181238246287a5d7c99b101a26425cbc06912a5022e508808b005628bc51d8c789523266c5484b958c6a08dc40685a513012a463ee8a9096db286c455836c96a71b8c37882fe86ef0bfc1bb4b3f87a2049c4c04413887e104a598c5bb130125e63ac87bc82e305c44bc823a8d0b27a423540878d0a021a215c345085518a63148bbc8ff331bc53b8c8b0ff12ca62cd8a108827104c50a4b25863e254a0bdcb7f0e8e30d46088c71095a05ec50b4b0f86fe0df44674b0d80da02da572c3390c0d2b5e31985209177286437588ba87f7287c50b897907f5101e372840682db059c0b6893c958f1074208454f8c5e201a0dfc4fd0d1206fc2a7404b8aea012a560cc7d15112afe44e853510792ad65098075184127c65098bab14561bf2453ca2306ce10dc20a42d19a620b423eaca1d0faa229a19fc33f142115ce1bd8ac0832b065450a40d780ee15cc06b49bf8c821972405ca25138226fa109c1a30426202c50c442b885627c2553c2b91661255e50b899b0cc10d461a8895695431d8c5274a37884628da54fca2513322a7a31fc7590c7d2a7e40685e49517022c0134315862a07222bec48b0f010ea62be83a8902704dc4098186950328a411a4a6d919e0c8a4d0c7c71342210c5d84357892a0d5c13e4a699162321a523c99d09350e7e512863513d20e7a387ca250c6a26743874a3f8afe2a842bc49f9944a190458649f3824a2af24f1c4d50f79276e5128635161d27665738bff1b69272e3e38914930f233c19d832c882704dc20949859c4e111c4f949578da628c2352c4d505950c6624d83610d49052e18c8bea828f052c0a3492b947a3042370c6e10ca5235e723859691872b9471b48c1826e2db245bc9ad195920de63783d587aa2fda410c6eb04e9207e1c9873a8fc3284c0728a468f1b10fc536814709610ba61a782e8828f051c11a477186de1a3a3a6cc6518de328c50b472f917a2962387c60515ae1792382cc9b056919960be84fc8c8b28644e78ab48c7b274c62d454194261bac630453980660cec05a4505944a27a45d744398872288a02dc05b086e288a26ecd670ef911ee5c985d1142d0ede392878c86eb21b4435829285b3023450342d19a8a16ac5f2419994221ba41038c991546194a062c33b1789016e06282d10332016c3e38a1912ae13741638bc506762842062c0c5086a288a062c05b0332255c50c84dd144628640cc80c50c4e285a062c375194e16ac6a282d91ce634c402d82d1058e28640cc8c1d04f630b461a8c7b0122002c50a8a1718ca1744639874b1912107c64f875d182a274c6a88d670efa14145bf86fb0b2231bc3228bf71a72353460688a50b9a1f343e387851b82365c6d18db91602154c062862f1c8e0edc6e08a1706ba306450885391b010ede70983b71596360423d4539811e256a062c7cd0f92286437489570a72209454f88210f5a22d42a480c48a7328643328913103e208c397859d09ee16e418c450580b606642ee85db06310dd602d819912ae286426e8375144513763e4879c86eb0b647398d3100b60b440cc8957183a09ec6168c35142a2a2c6cb85cd0f9a1f1c0528a11173228ac5bf86fb0b22285c6328c6f0c8a0dd450c85d11b8216ac6a28c7b142a18bc4e58b2d1c8e28145d58d81143e38441ae853886eb0a6c16387c7158e2a2c50b84dd0e4a02944ab89ad165a0c8c51c888706ea32da26eca1f1409135e199834b064d0dd6294852c85b31f2c02d42d180b61f2c51240a7814e095c282428b89f2147c3a641998332286c1458a14833306645458a228333307413d8c2d186a2dfc37d8591143231ec0488c7519121fe400587491952305416e8d3113a616ac3aa82d100b6285416c8d97142231ec1638d31158e1f343e58e730b9a37042d58a1b013632a44ab8a231c8e10d409f8a5f0ad6351410c8a17035a28142078323145a28e450f8e11084a0d1c6c08725135a066429683750a521dc216cc7c700b50b4602d87cb14490a2e5118a8b16910a265fb81cb98de191202dca191446016c1458a23086a286402d8a25138a2a2c382895705a218e426b86410cde284450c8a3f0c82285450f8a23084618e426e89c5142e0a6c0e587570a82027c204892511821aac461828913b1072e50c86e912260a6c1c78a1f0cca1c3c475889f142613c411d8bf1000a0f8418f83ad03960b645bb463b861e3152310c3610c420bfa145ca25138a2f4c4f1860485130a2c14441cb8536072a26bca1514460b4450f8a8b14362812168ca23086a016c5458e470e0a255c31e8d450b56307413d8c2d186a2e645bf86fb0b22286463d809118ea32243fc800b0e9228542148d310ea21d745088a25138a39c46e08a1718ca17443e0862d18de22bc45c88b70c8a0ad44e982d10dd228fc14d879d11ae))) (q (q (ReplayFast.packedGroup 6 0x44c59641759426158c596411386f6287c23f802d0846063412b813f0b9e22443ac8cb6812f28641bd803d0d86027435c86c7027e26ec596828d0aca159c3ac880d196e025c29b802b151613ec50b83e90d0232c204bc9bb143232dc29b80970506285c000868115c5025e4dd8cb7015e119424f844f142d013e56d873a809b286463d85d1177100b604e8a11006207f45a883b50672285c026806d009e00b45b18a130d861ab4365813f145a2cb404b82bd061e289412a8113164e05d43338a008baf28943e58a9e8a3320344cd85e4889f262c489895e807b04fc01e8423114d100e19c8bbc831b12a4645403d831a287c01e8a190d96299409f84ba85ef060c332418d831a04fc25d418d831a28743e58a24831b287c01e8a19031a21b417b813f09750bde51289c505ee266c50b43ed890e25b423943c397fe284217bc2bd02be00f450c86c30d5a1ae43658a250cd20e0445c880d080623840818a111202227c50485d7071e23ac3d588270c020f0a0c6c18d144a04fc25d418d943e063417b809d14222cb217bc03d14321b0c35686c70d9615942b382f7101a285c4cd8baf15e6169422742f787da049450c856707c61594406885315460bda227c66b0a8d063650f803d14321b2c532403d8d861b2c09f803d0342289450b818d1362287c4cd844f007a285c0d08a25027e1b2c36189b1143e266c3e584b6889f287425b81a1144a02743f3895b142106362b38565142e28940c68423114d063650f880d1336179202cc423114d00f604e8519142100be0c6803d01ce00c4017805880df01bc227457f846a01445e144ef8f6e13ba1dbc87b076d12ae44e843c862f1a7403680b2833f18bc0cf428f9b1636943c58aed0f8630ec4d341fb95ce057662b8db6820b0e0445788ef143d03365258a1b0eca22443ee8a23051e21cc4a78317020a288c52581fb143205744488a4b051e21cc0828a230eca13dc066415d89ee22b450a815d14210c5e50984f5160a15fa0fdca1b1446085450a8a5f142104164a78a4b14361f744488a230eca1cfc4e0810502a21ebc3db87b103f61a1c2598317143e247c4a78943132e12aa0fdc94f020a22443b2873f0f5e1ec43db81fb04751a1e39f88b48aff1cfc3d787b10f6e2704509857f116a12cc18b8a1f123e16d448b457f84762afc29a81790afd03360668a11142a11f452f813314320864509853f141d0a3e52587dd11220a3c5118765010a020c43a855d02062844509894f11221f7443a809d14361cfc3d18687070222bc50f88ef14291a1e4e087dd0d0e068c2b58a148d0f19744c88ae5143a267450b428f94461d9439f889116f21de45258a1b1422026c433887f10ca27042718a1502a211f4503828f03f6286410c81a30b7e225c3434b7989ee2de257cc4f70979292e2b38af909c627a43ee856714961d9439f88910ef203f44a787ae95f3021404088aa94c714dc42289c50f96298c57c4c99943e0da4645ca1f04720e246454c97944610dc1bd8414991f0d1450a4c4f94460dfc25844c7943a12fc0b684c695cb0ae45724c4389f2253c1ce4beb913225e25f1ca1f084612a25deca11063e2ef411c46cd8d9a28525f0ca1d015e03441b087cb0d392d0607180d1145631ac50942a5913e0a941f443df8122307413d423187be08c20dfc121037d0dde1bb8a1c8097012c50b4b3181062cc218cc319143906660cc8a1a950f1f345a0429f82f60a7a460c34f113e1cfc1f4417b950e05ea40fca8717c1104e2098a2282e7030c0b9478d8f1a288a3cbc0a9103d106e20d8a128a8b1e5c2a245598ab2285a285c8910a151cee458873a8c7f1f1c31f45398a722842410c82114250d164608a2284570d141154bb198862842492c7cd12492e366478a24959f325c51245258a4a28724e4cb8d14390ee61dc8a1a825704ac50e437186e2288a4a6c94d139129f63e48be294872ec450e4385870a069453e4465944a119423445e5944a19a456785e4947f290c50c42a18542286a249c49314490b061608c4e8cef176c5f5442b840a10aa230ca1908c219da06bc21901ad26864d08a1c8faf28fc509472f8fae1cba5f4c7cd17d10d5619f8354921b24346d54c95803a00640ca46c18046007c0ca45418a8208da331c16902d61aac3608662974721e41304a9b95362872033ca1101ca019c4a94b35966a286a530ca230962299c34748d5943e22bc4cd88d492ef0bf46da8db70b9a360c38844c1944617941c084c0896f288c2f28381096d0de60d1837912ee11a24dfc9bf144927ee4e789fa930309642fd47f7974628522d1ca7909610f764e0883a87af16bc2d1898087a70f5c53083d2846328441ee831f0fee0814118450b913e22742858326991709341d6490d9b5a0c0c48645fd8e620fa228dca1309e6157c28d419d826e2852035ca1f00da01ac1c483ae81ef06742fe40f381e603dc07883888fef2d443fb838882bb086452f415b82ba056c0594c8781ca1fda51bc367146d097650e833900d20bba120c24104b92ac608b83f485430a84558829298f32854511872b18490ca619c832894cb29945124c778aee03b42c14c69944a27a43ee8a6593f22b545324c61901a289262dc63518ab266c3374387870e08d2627c069036107ee44889c10e7e1f744cb41e783ce07ec3d24c3b9c7e38bc5658b011853) (ReplayFast.packedGroup 6 0x2efc2c78057004600145d388390b660a6c33d8a6f0372273c55e857280af04dc5098a5d03c604dc02b41e389f2110c44e873107d1072e5cc86cc832b286441b8b45171e2e9c5cc86cc82ff30b437d8b99073505564a78a5480af288c21f84b0804f009c5008a1514c1010e5bf86fa804f009c0218bab04e22c74026817f142228ac1434043804e2854511813709f204fc50d86ef1402299c53d8439168630b40a08057183a068c5088b7f163a1bec02681cb099a000461f89d102a6055450b8481106e147c1458b2700862264508843906d6023c1ba886f10ca14fc45a8b2b18ee1cc411f880104a22362021c36b008505e629f889d0b05009e5bf8026817f034c5104027963a01345458027175628445158286804f2c740268c1d151630b437d84cd142a283c5008027163a12140268c1d151630b437d84cd142a285c2408837141e28042618a23113213e42b186e9187e310430f8a15032e26cc60e80bf113213e42b186e9034606840f181e90eb228142078adf0f46287c0b1838f0a922324508853318ee20945e540bf8682279c4f08a61081e10cc211816302c2287c3ac8c0b15be095c5088533094e1ee41fe819518ee160c13289a302f2142405f82f914390d062b186e90346284404786d109f21d645e987df16d9009e0138a2280872f1419f89d11366166c047834f06b20d02013ca17090220dc242802705862f1419f89d11366068c021808f1421010e1908043069e0d62021c2c306420d3c1a04027942e120441b8c3f149612140e585f1047a0d0420c804302c6009a1acc321113e157c29f86e909e6160c2ee808101060fa431784e314221cc447583bf0eea2cb441c84a702f22364296835907d90d0627c889d07d21cc439b861b06822c9c11b814b0a5e287450882bd12b50d062ed851e85f31c9456440bf9732200417c8341017e0d92545ca01142a288c21b8a609497003c00b81ca941f10e450084b088a30ae422845cb93a61d746a8848b15a1143628685ca906f286463e81a118ca329c41b45c58b8a2fda500ca2306f5121650d8ca9090a2fda0e5c283186220ac0e549f3986a30420efca13164e077c11b474d982a0ad42428ca6809b285c632874d17ee01340d08ca687af020c04f80ad0c8e0f5a4e3c4390d8526ee457880a862f287425f8887062d239e0108023003a287c23f8c988fbf1f7c473806d025e225410389bb11021d6443a49bb942231dc05b49b193821f2c4c849a78bbe271c50a498b93e60f4c1e88127126d25b639585ce85d71d64175493788722bfa1fbc89d07ee052a49aca1d0f8e12fa498c8910e6e20c248fcc89193d24064988937146123863fb8c00914f35142d58c1a912f28940d0884a84eb284c37b82748ecb2d5c50d4625987e310430f86251461171e0ec85c684f31b6c13c45c18136284208eca13112a1bbc08e85c109f21d943b1853b0836310c11b411b82361eb2436ca23086a12c2429c23b107214dc33d484b944a125c23245b198a6289224ac5b119050bee21d8494809f08dc26a804e819f36ac17d8dac817f033c05f8bab177e1b3224ac49504f920f651289e90fba2172413cc65009516062c08a129043212c6d6470d971e2e9a383c4f90e19096e21c84148487090c12d429f8d9a31943818b7f163a1d3450b8707053e2f7456c800503291ebe1d28e128f1f2c0c51142798dca09e23c3c43914c11dc65a18c7e8d37284c37785630b8112066208c3f1922324c5ee869b09011b0e5308a148a1b2aec3c740b39422081c28680b28ccf2f74333436d94362cdc1b646b9913e226419344a9895206340108bbc8d5b284c44e88208d3b288c09f85ce8d0f0ae43c3466b944610843b846678ba22b6450c8003171e08e2332c7cb151a28722bcca1309f2227437b853f0af114661418474890b06840e5ca1718ca072a227c2370e6e2e0a208c1a30c6a0a62126ca190b721ba441c846083df26b4341885b126a1b4a0f3c5fb000624320afc689084a104450a409784321ba40f7403d884a10e420a402d807a1b0c04e86b90d8e04fc04b8a25005a08f42af85670212040c5098a1103fa01ac50c89c502be025c04e802d047a159c2af8a13142207f40358a190d962994546415f943e28dc2e789bb11d60ed450b406b89be27da016c0970d861b2c2278a19005a29940af8175142d00b609f803d143e28dc2e78097144a113c01686c30d5a027435c86c7142210ac0f38a110672287c1b3842309522ef4010824d16ca01ac24189530e7a17ba0f3ca19138a284c3ce84f9113a14fc39b87e30c1a20f433a8a170232079c41c444f812e00b436186ad013a1b2c22785630aca284c5088339090a05d450b4485942204fc50f842306ce12a45de8021049a063403584850906254c39e8414889f025c36186cb142e113c50881fd013a04fc2ad8a1309be0bcc1e189f6889f05d450f842306ce04fc20743c380562884063880082eb14645124113901a2eda04bc097078628442b18af51425025e04b85670785025e04b85650785025e0898a19012e1b0c04e86c7142205d411b87370e362a5459643b592260e3a0bacafb142d044e1bd8a1f084604fc207409794220dec04b8af50342125c50984650abe156c4068a1f057213fa04bc09d02ea25bc01e86c3013a1ae4363813f02260dec09f80970885044e50f85cf1376)) (q (ReplayFast.packedGroup 6 0x1e721eecc7117490eee50c8c7b0ba2247a157c53f139e0aba1d8c00b18ea1d220a1ca13175628ac0a1435b85020c92188c73f07b90c2e2bf8a1884bb15d412e42e994220d1c05b404794260d3c023408981122842081c9070b6a040a139c4230ca1096e21c82e884170ff451889450f5905b62ef88ed1429045e03d83b082071cfc45e8a590eae2874146811a81ff0cec1924089822e040c5118a1502da022444f825b144603fc50a836f0846103a081c7e70fba1f8c3e583ff164e2874081894f142623045bb408981fe288c50a8423022e0dbc39f8089138220c409c820b0212103c11b80010e55082e4e08a2301fe28540b6811701120dbc105836f11da104c530420b8e7e20c409c894f08461e8c08182370415096e5b4859a84170004395840e82db03fc511811706de02244e089e90ac615942b38891149e2a842ea8a13072600040b68635142d05b64b084230e56096c128873f090e23740918651150216d408d4167985e09ca08dc11b12c5045e4e088bf0c8e03fc0b3830b144602b404f836f129e2cc42dd811712860f8446d83b1084628520b3ca23117e03fc39f89c1013a25a44ef89e513d21b1435b897d165a28740b3836f10a2108c50a4167929e16ec1ce89430c2213c40e3820b07e6138444f8835064a0cfc26340ff9446270404e8a1f115e0f944b4897f13d21b1407f8495165a28741bd816d02ce22bc212826d0621059e5be8a1d0e7e13c4392816682db288c1f280ff06f61adc362816d084a2144136839c82db288c1f289e901fe02745968a1d06f61adc3628a1f115e0dcc50a817d14c20eea07fc73f13820f944be847b106204e44cb83dd08c627a435b86c513ca277c4b48a1f115e022404e8b2d143a2df407f833b064605b459d894f0ade201c38e88fd0d121cb448c835b0a8a2e8450a435b89e21e943c6835a81ff287c0f087250c5e08dc47e80ff13dd15be59382371426042408183650f4511ee23183e513d225f44b48a1f013a227c44e8a13189a2874192833f0676078439285e1026210c2231c3e513d2288c0448463113e166c1bd8b3b18f1118e511842507ca27a44be873f01122704418813906f630943478a1508261cac0008af9046d104e5b488de82cf1f2c11d836117c2059c41a43e5943e02741f287dd0cc90f9645789c1154a285a188c5bb0cee234c4a1427384e6227c55c430b890e2cbc4d88a1c84bb11ec560416d88c60c8a044c16d04a618bc185825d058a166c44f8089143a0c44509856f07c90c46185825d058a166c44f8089143a1f2c4e0873f0622265c50b867709e22baa185c25d058a166c511837b0826097404e8089058a166c44f8a2306f60c8c19f830b143a1f2c3238645034e0f9403b8691142e01b44ce83ed05d1104e50988c10872298450a430b82da094c31742e994c228520b6c16d0abe284c081825d058a0054009859b05d2227c25e416d811228743e582530b7a0974162816d113e2ca20b6c30b0d6e1b144b48253072609741628089143a1f2c53e823707ca05b450b87fd14460dbc4a58413142615bc2cf8a148ffb19dc2d083968b7b287c534823706ba285a2cfc78707390c2e1298393011228743e589c11556285a023ca13008e2ad212ec2530ace0e4c0448a1d0f9627a44e08aab142d022646c88910e7e2364129856707261f742b18a130582286455484870c8227a40068013061600544e0883107ba01dc3fe80890506285c2cf8253152e094412e459f943216f4374859f0aa9236604e8c468ca3287c12d891707c20eca2cfc5db0b3e194432948d58e2629c22bfc94f19191366395857e893b0ff426c87ac84fb127413e48c9829205440aa48b5935a2f5a425ca23086e0d12410ca250f96271424947f78ac627a45f54797815a0ffc3cb445b88b628923efc653154615ea3bac423026e17ba3aac439086a1eb23a9cbd114491cce03680691566285a386cb9315122d14386415d9b061c4c0ae470b943e266c45788d504762aec50546fb9422233c5cb41e19162201c0f08a588237046c3d146d18eb232da359c5290d02211435944cf913e113439f83ff099d188e61f8c41192a188c4d54661942e198432786dd07311a5e3f38a2481c3284c046831f01c1168e2d18a2288eb0dec23a4633981a2f3453f870a8443286437b85b90441170629383ec8b0728943f28a6484eb284c44a8274859b389c6d1878b1b762bb458082cd15962b9c4a88db513d617ea2b9c33f11e5134e4e08c5a80fb134c001807c872f0e3c1cb894f09e21cca299ca23026e325a028c05111d9147e1c98a24899b02742e082928973006c00e831f142e0cec36f44a781de1a5a252ca250f96276a22dc37b109510662178ac687db28741f6815882f313e437b817887db0944280439b8702204218ac49f138a0c521b2c33b17110d6609f84a486831fe460a42f998ca1fe2154c33f06450a2e27d82a907d10836415829883f308340fc4287885a10cc51742578fee1c0a0f4c381093e116c24941e39632287a0e5ca170c66238a0dcc9811219065639f894f167905fe4108daa80af1cfc524404d867229b2013c7530eaa29fc6a840238972284a002ca171446009c5d48271163a013460e817f004e2ea41388b1d009a284c5088c1d032a009c5d48271163a28540268a11140230740e58a130a7e121437781a31782) (ReplayFast.packedGroup 6 0x28720aec8d502b916460228a14881b0e04206843714451366511836f140911ce38185e915c22f1a234c94f1721119638d880888a7306450a4431925e08ea1eeca1309f20f7401143c99c6e24e471c4095812a27da1e2cc1d04bd0f066168806874336e46d1838598b2164c53f8d4c807f284c1a7803e83d7086437781ea86d7307437f430b85fe1b4a170c5db169d097e37d8c110b2229ac02141ed913e0c92080c53f020106a663281a9142d075e50986ef09f218c20e4c78115da389c62c8da3059a36e46cf8b011b162b2c60689511a9a188c69c85e9187906a65b0875f0ba231f42f441659122046a0abcc11147a09c20a8c88b10f221d20a2c5e9147a1c0a06fc37d04be28ca060c8111429022e4218c630c4101fe4578a25018201fc045812f02ae037c15c8a1d0f42201206fc381120622bc51280c1011628544b78a61078a0f244528a1b025e051403f88ff11f611cc24385311122037c4f38b7481bf224450b8759196e10f42d38660811701fc511890311f60e04450808b086a30da045ca61142901fe50a807f114208f44578a2502a2286424b80df1436030403b890511f622c41c0896f14c220441e484f71156182410c81c9034a0dac46c8af880ff03040d480c102ae04bc12988af144a054450c849714460e04541816500fe22bc5128151143203040ab812f1446240c569838105720b0c50e87a1142a2da45308c25081e108c392893d0b52205c1c2828b14220dac2f88a2080ff2f145678473067e01fc2438a1514c210b41f682e1065e11e40458386835314ec509416587020f1c5308a1482a303040b280df143622cc458808102a215fa0b2c53d114105461c088111429037e511838101be10d436140df915e288c06080df143214f4450823d144a0e0449088fb09ee05940a888c9029a22b4509836b163e23041904165870222bc51284b107920f1420780df14322484060816503520dac29e8a3915f222820b2c8af144a030445988b1070211a41b5853d16ae1a4c2bf81ed02ca285206fca23115e28941c080c115a6125c44b81a1143a11a406f87a1058e0b0c16285a314f20f24612840f114a0e84450823d0b621a4c2d4825102b1073e3968a76836b083c0eb8073039d04c650d85dd0b31040644e8832818303041c08a61142903e6392887b0f2903064578a2501820f041c083c508ca2874163830b0e4a1b9c2438a23086a10dc1e48903120a23fc45988fb15a6060450982c5058620c441a889f111a226c422884301f2284404783ea81f3140407c88af07020f1423286e7090e28941e08a1d058e1c942808527142d03e6450862f09ee05cc4758bf101f2232c4a08c630bb20e6450b40f989ee08f421881010c1e28540da84d90ff503061858a23086a0f14481890511fe068c0608a1b116a22cc07c8891032a2b6c41840f9915e28940c08a13034a069c07c889f14ae20c441982c7143a256c50840f9942e068c4578a25116622c41c080f908a6166c50840f988e60b1c15c82c306d6287450885f118f208f41f5872508622284474813101f103060d18a23086a22bc5128903120a23fc47d81a10352285c50c859d0ce6030437b868114261b444578a2516ae234c4578a25113e28e4146851717020dac50e88d1047a1d4a469c83110660b1c50e8a2d14211b4644886d08ea7149c450430b91a622bc512830b0ea60e0446c80550586100450a48d9913e166c50848d391220c2a3a9c381115e28941e082c50586100450a430b920623fc41883c7115e289448188ff07020b1c185884d10662872185c8af144a0b1c1c083c5144610dc45988b10616094c2008a148617228411e8753041a0c2c50d44018802288a45aca190dd21672452c0770a7614f45098a19042a06840e4440188521002409c4371025218e6428704904f127c24b85bc8a9f153c11b43d5980e0f521d8ca130ac60ec2138c271182216445358c5c900f0fcc61a85910ffb307462e47db983a1bfa1a0c2e30681118e380872d0e920eec23147a58e021cb43a48a7708c5164e6b485928f2f35a4452477d9ad21df2013ca85004d1e365428d528eeb274c013477193a6354a15acc9d05691d7e64e8bf68e8f322465043df87be31ca39dc3df18e9002e1ef800a81230244639472d812231d2380c09100151b3636687008e071b3438146ff8d9a31c237dcb7f0dfd198e5bf874684e309c437f408d884a10e4347406b811a01aa2b9c8630ae505ee0bd88268c6305bc3314015802a1bea106c20d144901460288a22889f2e6c227419f815a067a126c6310499012e0bd804a8e3b1d645434707916a287235bc7751445106620c8a228d671f6c4984691886e24da332c9bb144918ae6438a108bc326a456145d58fba19922decc5b14490b6616c8a1a82e702bc0b945bb810a1e5a1d5c3ab1449167e29b86b2851710e414543d791720f5a2b7c0a300510a9621c82a48a8b18ac49244a78186129a1eec1690ee10ec63838a12817b1d6443d80bd099509be6538b7f0e8e02445098bab14562c741d8826f182a0f7460e86cc895b284c5d58a2b0959131e3af87db0e7512563ac8a4488f7319449644138826329c60e827b0122002c6328c730e9209bc60a87f916fe2c721a0c74906810d660fe835888c730541374341868209ba209ca1513190fce138874687bb31d41ee43e58e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x6a20abcc3502ad117650c89cf0b6d11564b38460889f329c1d743e18c6a289209acc7d02690ebe0e787a5182a172a177c2ef17250bf617e8a22875b18d44f48a90856b301c15a421d843a2f521c2c2b907090e866c18c58870b11fc5784017802e18ea1c1cc0d0f2d040650e87cb02010dae50f8725116d0d5603683ae856b31f464282ef0569053e186814e860336ac1808dac85e334e41784135980e04d219acc0718710bf621f8c8e85e31e341c242ef98ca17a2147cd83051d0ba669c8b010f1a0e82171ca2306de280a14bc5a70da909ce22e8e470ad9093e06180d101de1c2a039ca1300e6039425041f38eae11920f8c429066a09120f6c89b0cbd074e37780228357307412f417787820daa0b3c5ab17c905960a08a14829f31645208592826b32140d4411f8f8e126a08dc7410879044e50d85630b3104365118013001e04ec0284101948e287207dc113144902f61dd8c670ff10296511843f14c1028e69c8770814301b4174407d88460402012c75708ca02f407d8025014209440518a1d08fe0dec50a8be3075a01f41788a108147009450e847f01f61cdc3f1837b0002028c0338bd9096a284c44f8c4d1421028e50c8177105628542118141149902860128a1d0142227c448889d1426313450840a18fc61d5c39b86d712e602f44cb838f0879009607d80a1142e319405e80250eae119470987370fc6028c00080a90e32067c4ce8973021a046c0b383610f6e10f45cc8a110f6e391c2e6889d1622142c50987330f260ce450a81b1023e36042998a19188230b4052411b933a046c4b68a148237053c5098173023605941b0889f162204d425f416790761314508889f11222c44509815d96ee12fa09acb77142104362118a1481f703ec50a40bd8142286c00080bd0e3228740868a16817b1f8c01287570e6e1b5c0508a1b06f600044d980bd142a03ea05eca1718ca0a6c4c78a15084614cc61681350b5635146538d3105c60f7c3a4841f0eba391c4bd8a1b0eae119470987370fc6365c05184471c4e0214056847f143a36045088b990b9a122c3318781186a304463787f9182a2dec62c8da31b720b3c3e180a518fa32145b08d391a9a30346c58d9f1b6a0bf45658e2f1c7e165c2228c8108ba15b44c28e1915ce1bd46e08711017a0b444f88708826b05dc080882a821b11fc15c837b053628540bb842310560504526410182822932052ce27088e16ac6a28ca71a620b8c1ef8749083e1d742458d970f02198c61a8c110ff230545bd8c591b4636e416787c300ce284c5d58c1d1456207c12e80a481f7108c070cb691499029669c82d10b2a1c446c5815d05fa1bd45658e191c5e26144fa873481431d5c39b81670e6e1f8c012875700ce284c0528a110142121c22a845708fe285c50e89c90e32038407d810107060a6c0f940e1871e10f41aa8319142a043409f85ce814328443f1873700ce284c05289c5004a1d5c05480a10fc6271439b8a1105720dec57880671426029459680e1142e18b409a805d01f6025a09ac7e30e6e0ce43ab81d3087212ca050ca1d0e32067c4c1896b014203ec08083830269028650e8a6300ce284c1c7843d014204fc50a416782ce13e444e87a30d3a28520b3ca131422286457a8a14829f12ac3db8798826b025c47b8a16820304fc50a40a1913e0e3c50e80a506f60fac50e8795097e00f40b9836080cf22744fe402586f600945a48a14804b0dec2108a1b142a22a401286e914e6190409a824f143a1f2c12580010e6e2714080878f0802284c5b48a1101421cdc50d833b018a142c3b189e90236194c0338259097208e209ac1671422287423f82b9066a0bbc034837b0002285420040e188fe0dec0008a79029e038428c8135093e01dc35941678f960dec50a815914c103860d58a78804b03841bd878f0cd610e450c84210002284419d875702ce119c41581a5004a261c14b889f0f721cdc3d6416781c20dec3358a19092e1a1c50e87cb02b103861bd878f01c22da450a40e1849e2874125825106f61e3c229866b087228640008a1703da1d8c50880e102762852070c1f10002261c44f88cf06761d8c3e58085015202b439b844f17a625cc4c1897b09f613e4419811b00ee0964070831f143614540b341f1942613e45e941ed942207d409d8a14820722744fd40a38206028c50a8a1f06de108c42841d382ca07b408d4103815202b4317846481470604509837b129e22f439c80010e5e2874051894f0eae1ce40b981811426074c50d837b117a021405480ad138616fc0818453142a0f841f1888903e223d450f848704e50f863978a1d0572284419c8bc48207270c45e894f0e7216fc48b8a1b0dd219043ab8089010a02b43088293038e25f44f487150476133c2ce8a108147286424b80a30eae1192051ca1f08fe1a1c41580a30b4623d44e08103122e28541f083ac8b47021405683fe83eb0cec53641d383a6284c44e84f9129e1ce41f441d386f6168c0e98a19092e0684397871b143a1a1c50f41d38b52168c2df88bd129e1ce44e1891703ea074c000872f02e61c6c50e8a1f142e16fc4e1837b0c5a20e42dd84970d0d16ee58d85550ce6086403b85bb179e29e22ddca51142116a62d185bf117a1ce44e1825106f600040d5845714f21c6c50f8651084628522d1c7570b7516760548c4d033e) (q (ReplayFast.packedGroup 6 0x16ac1f9870101221d246988271039e1d443ae848b18fa31bc64282b3003e0ad4253826882bb01cc3a0882f079e1f5c499815c830f284c11b8b270a761bbc2bb4041936a284c44e899b08ca01040c38731105e1b543eb85a50b4e18dc11b8b2716b202e20e4cbc10b122efa0c4ca130f6e1ec41fe86db0dca2834318823a830f284c44e804111d61d044178201079e1f5c0aec2771275050e50a881081bb20340f14073913a0fa2023cd830e021cb43a48d31083e073c60a87750916389c6a284a70b5607241d788a70c4604d469c4041913a1eaa017c071011e088c01789ad142a04dc02087250a2a289431a87cb086e0494425859d00e60e6c4088c4f170a154458589f703c623f418a82530256015402380dd12960aa42a740dd913e15cc40a815c815702ac06e4073944a1f2c31a89ad00e627a425b402f943a11b450a8041076a11741bf883d061e252c5bb802f113e011c25e402f942a212c0208a1d08ba0dfc18783b508da20f44a585ab1a8a01c41be8877194e2c2c5bb8dc10b3a38447238e711a6200bc09b8125086e0b346cb8d830446389c0c883391732006400a86631826031c065818702860624608890d075d117650a8810876b285409b84ba84d3368c71381c917e6229c6d58dad1a7209a4427866718790b3650a8041026e28741668c69011e10dc62789f6805f04dc111802e868b307412f42cd942a0dec40842a98eb60efc1c7859481832114294812b0e0e1f3c1544071943201c406082cd060728944e284a4859b285409b84ba851f1d645e240c180e228640608a13051e285409b84ba851f160c27a855f0d59030650c8071143a0ce404780c1178a2cb415e8a6481832864634837b10222852038ca1900e203041668a1900e2189c0608a130c8a16dc02386ad0abe131414742cd943a26bc5094281813a0a02060c0710182286431389ff0a29051e50c89cf08ba0ed2060c5b7143a023c03880c1144a134c3f3895a818316dc50e808f165901c62db8a1900e2030450e89ad142a051c038819d0985051e1cd8820818310dc31380c106f621f443640c1944a27144cd887d09622c3c1c08a8d0cdd01c650c862700e2284c0608a1900e2284c2db82cd0eb60c0c19c809d0ab62cb40a38b228607011c35642cd80e2286450986eb0a7e227431380470d5a1f5c2ad855f059a27144cd89e513be22ec232880d12360c1c33a81df077e23ac34185a504ee285449f82010b3a1a32166c0711432011c356809d0b6e289459640c1943a2fa4166855f01822034110854e818328941bd80c0859b011c356428f94321ab404e8b2c828f0af451289c5101a16f2038c4371432189c1818a25138a01c42a8838114c22852038cb990606289450c899b142a307412f85d118f6198c380874b0b3a38440c885b71b2e360c7238e71068a16ac6988d451b82189c632809107761d443ae848b18de01c464284a70392229c69c8c6d187a329c2f486af170e282444e81468393360c6c5828f1b3e02bc16641478b6e28746cb8d83068a2e6433180910776097c6378071094e368c6a28d3116f631ec64285ab14321744380874b0ea21d742458437011e0c0c51289c513360ce40a38a150032011c2ce8e111c8e39c46e086270b7602bc48985fb03921bac5c345bb9c4e2abc1c78bf311d61eac6d6881b0c0222d20a3ca2516461f9c15d82b70926051c1c084b0860728541bd8810851f368c3c58aed1b06389c6c5828f1852367c5578b010606305a1a2c437068a28522dbca1918d2145222aca190c4e11520baca250c6a05d22d1c53d1061165e1fe88ea80e3286463d85d110c501be038806e852f287c4308297071d1656272879081e30f9c0788aae8adb002c3a48c6507bd14ce36d86d88a33230c1e4c3c904ee15b2253cd311a8a16ac31e4403973227c2115ce371c7227ac1f88ba6828b27842ca4021884e08aa00fc2b302890066010801f0032284404784028923230c1e48a30889f351418685ba879b321437f8533180d0e9e69d8d4d151d09e62d58b20831f1b6c3704163814a2f920b0c63504f1042e64984a71921029605780c30f75011e0238a23026e2852049ca1d06c20e12039c0931445011e28a8a25008e1f8c3f285a2808f285427c84fb14221454511884909a60e9c5098073011e02940238b0a80e72844509808f09f60e9c11180731732198c0a185971a8a145451188490b6e37047238d971ce228947138125086e16744098519068a38442ff85f309ee13c400e818f1a621bb460981b90b56042c1c0837d0b7a0584413854f0b960f320b0c877138a360c227410b9422288c541808f079a17bc248842702c6058408544d3944a22bc26945cb84a62c2a2dbca2513d21f742db45bb8b5631622dbca25133618d425b45a9901a20822d1c5ff09ee2e521d3c515074e28922c1ca250c6a160c0ba43a79432271431a86030bfe13dc278805d05c20e9c42983ff0c5e203438b8b948b3b288c21b83670d6d165e495825e8b2b21fc2f045238a62148c56b45938342329c5cc8663186a30445088837026a2e3c5a28ba70df915b671b8e391186296c49c85848a671b045d34519886e04dc0c344b995b612e228aca2306f610dc50a8a60870b149c3e6893c82e31b54451817086d30da41c244cf944a27042a844c5944a22bc1ff84d2897314bc11b44679872) (ReplayFast.packedGroup 6 0x367c574871b8aa61c5a38cc5ab17f911461da84508e2f308c3e882691902080434a869d070a275a228c2690d2a114238ac96508b91c2e5808709973a1a5214bc701052d1c1e1ef82968e071cec14b4701878a1cea37fc1570e751bee19a81a88deb365c37246ab92ca08a42e686aa8dcb19741148d9f12ed1b86449894c8123319404846d9942622741ee41959122065236bc5ab0cd91ade6a28c030d6d199e2e686668933189442f861a874f35141d3431b935a126418d461d86c2187404542b38cc60f143968a7718fa0acc31886cd856a120438246b78b560e0a359c5ab0cb91aae6c18bfc8cf720e411d85b30cf5117658085530f86074c13e8c80839b1a540e6845c8b1707244eb869c8883365c339429198ca1fe213ecb9d0d2a072210bc04b04ba34ec14840138882085c13e400d801a004a0abc3c107e6055a17ac2f51c36162a222ce4108891a7672088d6844738fc11141cd9c7e073234ace3f11ad1a4e70d8e2a8d1b38643f946779a761e320e9ce4703a509a6723826889bb391c394431589ba0c52339c77d0629122e24583148cdb13743c046678efa1e120afc15f174919866038ba48c6718cc3cb465f8c66363232ecc0d1b190c864f4832085930b2413c44678cba119a20ac415144518863108a16833f067c50945f38c4e17ca248c49114490a7e14f8a228b6f16dc512414d829a288a256c4ad14262eac515815e826f04dc50d40178022005a32ec3c50fb5194e16e84308ca30d0421842e785ce0562322c993136a264208ac1150471066e21c8a60832f30fc620819703350f466cb83d08c87288c214872b030d059e6a2858d02cd17be512862d18a91486512899d0c5a14820bbc1770dfa17ba31eca25138a18b40e245a18b4219da0b1cd9702c5071651281c50cb918ee21a89a6853f10d41b38a6082f70a7c4e8817a8c6f28944cc8820898b0d7426245d3944a270445789990f96124a0e2cad50c09070650e89990ba5037e0e281c101bd18c60af8c848c43169c2c3854683f72ba45fd81fa8c231ba447b45958b2a288a1cbc86f10d20e5a2f8ca1d05fe17c2301c481172518065c984810b1912de63288e088cf119c2408c1d096d17fe50c85370d0228fa2f9c9cf0b7e1ba442945f1934a1a522f7cc850b8917862758a1e870b111c70841fb8e2607ea114c7230709058e3d481630451172e0858b928b870e045304407913a1f8c203405980b2288a2ddc759064116de1b7846a865f0d2c19745a995c205c2110c2211431168e4f4834f091d13266cb84c881230244166432f865e0cb22cac72b11d90886321822081c310a407040a98f9202a2248c9990b51067e28c8491111e067a054c73701510e9e1d38d8a829b053462743af9c360eba20ac509050e105213ccd4504f1164e5dd8a128b230e7c3e884eb1c4d16261a5851682c7058c0dc44bd89e212f41464521944a27142904583944a27142a845738e7629da290c7cb0c090d361ef83ba808f2274023427d869a09f228ac201190114465098bab145605c227ecc950d822432272c4a712c912ee4e285a2896f05c45b0427784ee08ea244c01f1436288c0a484ba88cb113c4b2445d839232020b1c1630e210c0e51289e90605113651289b5094900fe509808f007d040e39f810285af305425340a59b3e02945fe42d3913a2774226412385ae0b4c09144518402320221fc39f088d0e6e70c839a886335142d5875c803f007c50f859d1429101e39b89fc87a3170c6db8488879f36d437a43c98fe238f21dacb170f890ebe58b8e30873f2b2c3e2439b959638c21c2cda51b750c566d1878885fb368c6dd400b80161d2a166c7010e910a5e005874884d339c43f642239ce21d12100ce710e85074e73987ec839b39cc3a241c99ce61d0a0c7c06d0a4103060608a1c812b164c50c408b907e022a009c013012901160228a1a826f189c0c74059826e01620dfc451144906d61c28a1c80fb01f4511419f83a6284a0cec423144500560098014815302a40cf41918fbe286a0c4c1b51431061e5268a2282e3057c366414f829e113a0afc25f0dfd05760fe806a80cb0aec0324143887a1d041e8412596c612a2038c2491055007e00f8a22808319b4182402f89161e1200fc071005e284c0a18381003e26b41b38041087e06742c88a150e4a057c5c2812502860dea092ca25073e18d417e8551136a26f41be837f161e21dc4fb80c1135a13f42d288fd17d2153c317838f010a157c0df89271156011427284310a9901060178a1309f2050c00f8041144a2c3c1bf84370f960e041cf802f142622745f489ad0e4a285409b884b170a23f40f1854f047a0aa44fb812a808f13bc4af40458db6101a020c14306f500e63db8296803f050c00f8515144a134c2ea8b0e803f28740a1837b06fe2c3c236883d003e27dc0228a14803f050c1bd8a2507022874236899b0bca277c4f2883d1b82391c7388b0f06ce0dfc1be8071024a10dc19c802f1426227450a8137109601344fb8b851b2e0af411e8039109200ac413849309f626d40c480410eae061c2d286d502ba266c4f289df1426227427d89b5031227147088ba907e61b5427e82010ece072400f86cb0d56329c5cc81710a8e30741a282770a220734159817f008d007e4e28191142622745d4801f14260f240e9401f9732319460e8d831a8a))) (q (q (ReplayFast.packedGroup 6 0x2b7a011ca250cde0e543f3895a8027286400981a1070a288c04d805906f6125c50a81fd027e25bc57a81f70432008c22d86e7143a121c028ca13113a13e45118443184a0b8c1f48a1f0e6e1cc4392841b0db2301417b8b268047288c0098a19142a2bd4509896f070a26340118a1d0f96125c0d0831b00b213e409f809b03fa07dc10c837b184a0b8c44e8a1f0a860572011c3850c6a004c5118a1512de016450c8af5142613e40d0813f013607f40fb821906720da415c802d0d72287c0b4899b142613e409f837b165a110c3ac8c0b07621aa43104013870a289431a8023002628540828051099e2872028ca23144a041409f863501361754269880b143e123c0068051054612ca009ca230046286404d8435142a07f409f8a6106fa004c09e80f6802728544c68d3100b230b42b68023144628dc50f8a2501ba1f2c1c28013144610d45308a25133a04fc3e58635098227a41be814d01360ce40268be705b628d2009cb99078a15cc3a8843514c20e0460e8043143204fc0c384270832004c04d899d0c6a13044f4834903b22e1439286890926084447e89df13ca1b2c35d8e1103fa389c63e83cd0d9a1dd46c08dc1144a267404d85cd13922dac0e0893d110602846cb862501e231942be85e9029230f417440dd9446008c21a814d070a289431a809b143a285409f8a61107a2f9c24782a7144101961a38a1d0e4a267462883db0a4e0372011ca25004628741c2863500ca27fc2678a1f0702285450240659446019450f8367142a04fc211840e80cb01641c28023143a28943e5806517321c940f9899d139216ac6cb8e270c6a288c50a8c1d027e061c212842302ba28ac0bd85a707f6185435186a9038e06ca0bdce111b0228742e68d45185a0f142b9856d1a621d443ae857d144a1f2c63e86d71b822bb40b08bab056605ec4f680a50e51058627c889d17d20aa405f415d8e4a07cc4ce8a130dde13e444e8be9083602fc2af875b0552164c47e81518702110a05fc80d03c608da032c98d1429008e1c28a191446026c011873f0302284c03280bf143e28540fe813f0846137c1b88235051a12cc099c28b144102fe51283ad098a08f40ae8a148047365c6a28385144a0164616856d1432288c04d8e270b1616ac50a8c1d03fa2634698802314562a0c14681870846109c20e8a1f1c2204cc51281f31336026c146802d0c6a016437784f9017e1f7441e875902a2110c56e86a911561884291838e82a313e43ac86f302a102fe0fe82f3017e01aa099cbab078215cc3a8875d02c23194511802d0b563514512863518fa28644f487dd028a25e424a81c500322e645b18d8310f226d44de8c1302f60acc312830d13da113c33986ab17fa0b3c6cf82230266058c06785c682c3256c179806b0fce00ac51080c71795008e5118a1502c228541c2858b0045058650f836714090546512863513d21f740a2815102c20fe40e240239426288c016889d00b21bbc27c85770a7628940f988ab02d2008c04d8187084a108c2c78a250c6a20f43ac84430761163e4ad800d0fce1cd40fe809b00b2043c2c784430e1a2f2a39ac73507ae2d0c11b8443047a2c2a39ac23b077e1c8406e470d80562c2a06ec75b01ba18ba2c5ca23027e28521c2ca191446026c1ac8a14839b07343e883850b1507ae509844303d6164a08eca130ac604722c2c9b3043509de2c2827684272dec4f68d9707061aac22082128ccf312c50946038dca367c0fd86028a97360462c854b1439180e39387168a97199c5fe81490b9a152a0d9c1b304fd0e8e45c83a28b532cec123823e89cf14fc4e28974857b139c52d82bc82e32d842d4817116c111ce63e8473143230b4301870c82e31bec39a8170823f047c50e44eb9732207a18cc1c905fb1a5434e84eb1c4e275a090c121063102966c082f113da360450e896505fa0294273474381ce03940c64601985a11cc3004739879a1712360c66102be1b044d98ba68e6b2d045e34723975618c660e863088e730b462e8257168211ca1e6c3cd13662fd238aca1311321d3a37bc03d0da11b5e50e887b17161c944d684f51172078a2aeca19142609d4110855c8d4b288c50c829b0eca06b231ec0ef01a2030c37b867a835b07f409f856b012e06b22cecadb0a46013a08fc87b023d13d650e87d5148621ec39286a489b721ec293880e88fb15f423e4489935a21ec39289ca88fb139422e434d99523054632834c8437274410d861a85970b2c54d44378eea1c52143c007050d10362d58bfc80b3288c02c8a19003e11f450a42d38e7e01cc27a82d2857b2594109cb0102932bb41114059891228943168059143a288c0a4840d0b0504ce17e86d680b3288c00f8059143211f450a405980b204cc04d8a23086e12244ad88e5057a1c8a02cca1f00b22852099c1331426288c0a48489144a007c04d8213142a11f42ce8a5f1432287c10c87dd112a271429f863d10e6136a31eca250fba18f2391c3810e450f365d48271079a284a099c01f02662852391ca25138a17ba36bc7a90dad1c562be82f10e2907361da81cc8b17074c2c58c808daf0b3c111cb9d073e088a2f0cd45061a1b5a28acb0117fa1c8a228c48b1b3e25945768ae90f520e6c22842238d2a088c28a445188a2111c2f047299602276438b471998ca31f44968d45142e17144f687188e47) (ReplayFast.packedGroup 6 0x28744d68725024238dc71c80f107de0fc45e5833713a9031e22e8965094e11ec382402b931a1d645118d97027e0dec2588433081e109c6e08b9903fa026c14785170b120b0c06a802b1442031c05a40d58b5635146988297144604fc38083c505f21d443ae857d15ea31ec5158283194a07e406a83e70e4603e422e403d94462854025802d143a287c4d6898d0e4a0dec09f803d067e04841c78795184900f60048a15131a16ac6a28d31143e00b45cc829714461c041e28a1d135a019417c87510eba012c57a8c7b145617347088d810046389c0fe80130ba2026c01e8a23142a012c1bd813f088500f60a48a1d0b9a287c4c68e111b02288c1bd86271a6202bc244859f007a3704463874d000a365c4d5843682930e3c368804711d6370439184f11b2e1c1452d847c8243287429488450a5900f62ff812b058e303a004ca23142a012c0168a1d143e26b40328af50e4a0dec00980230c4e04fc02c809b03fa025c4e287cb05c217fc1c78009005a0542004c06b007a18bc09e84430a7a06d42a28527113e002433a86c70a0219f43068885011500f601e88ea80d728744d684f109ee024c406854e807b00b450e89ad00ca28544c687251446012c1bd8023002604fc04d81fd012e25544a4803d124e048401a8885110602d418b82ff12ce03b4270853280cb00b450e8a2300960dec0118a15002604fc02c809b03fa025c028402d9446012c50a813f05c6287c03580651b06012c15c8339142a2634511809b002604fc011802d12160a3c1bd8b13165a0416392848910f60e3c65b803d0f2901ae5118a15004600b4025801312162bd414d4065942a26345118059185a0194511833900960ae450a8013004600b4485828f15ea288c50a8023005a004c09f809b03fa025c27c833900960ae435c853f18ee0dec3138801006a01ac511813f088501ae27787a707d2011c3d883070e6e2094297824d119901965d586ff0136004c0fe804b004600b448583c105f2174457a8c7b05720194632892d0e0a129c6988d4516f60ce42d5800b0ea21d741478a2b1c22389c5cc801916c6095c6098c3d13da11045fe8229059e1f0c0e98c8103921a545ce806b09e217ec3d48d971b3d01ae19c804b05722c4c50a806b14460dec09f844280d71e9c3db85fb0991019619c804b0572288c5898a15002604fc011802d12160a3c57a837b0c4e27142ff8cb70885012e50a8a2300960d9c502404b80ca287402c8c2d00d626cc0118013183a09ec4f987030e7628544c685ab1a62389c0fe8d450ba2026c50f8e1113d6169c5cc80430cc21d443ae81050e0a2dec0258a1d144a288c09f84f901de030c31380970ab21abc354818b0f962174221404b809627b42a583031b810196035802300ca0a6a09eca1f029a026c0a8832480d728940358a1d133a004c0118a15144604fc0fe8821070204f450e85210d9615143648a250f96267404d82e10e4a124431784f711f205ec271413d943e108c20740f98e0a1392035c06b142a288c09f8423030d01ae5118a15131a16ac6a28d3100b230b400985d100ca31ec0058a250046287c380802d12160f1417c87510eba189c4e285ff00322f1c5578e1100d637047138c65125a1c141098c3d0bd23074021406b8c4e288c41e8c6911de287a032c01314462854011802d121604fc0fe809b030e108c50f8c6900d60f0c1794023942a004c511809b004606b45118013142a04fc04d898d06b215ac011837b184a136450f813d00ca03e46e0834d1b02129c50e8e110b5635146548d310ba231ec005841f0eba389c2e6802f078a2bb424289ed17fa2f24580814915d2365c6cf40f9943a26b43ac80f90f6e047a032c13d143a2854511809b09b2287c09f837b184a26340fe8b5f029a1f2c0328322827b2854511813f030e0dec5308433013615ac0d18359002607f404b8b2d0572110c36886810bfe118451385b908f204f44ca832f0a1101764418624804728545118023027e108c1b3840e8047008c60e8a15131a32a402c80131446026c1ac856b0346389c09f81fd012e01720a8ca1f143a28544c68a23027e061c3e5842500c9053650a898d143a1c94511813f0eb2140c43d87d30a520b2c212818680bb384450f8a25143a26746c085ab1a8a34c461685d118f6002c20f875d1b2e298c02e85830f9617342be838111720f1438080430776305425381511b82053415e89ed13a20f520a8c6f709e9008e511809b142a15ac0d18359002604fc0fe809700ba0ce450a898d0b5635146548d3100b230b400985d11446026c1ac8c7b0016107c3ae8a071c4e04fc0d08995043e008c3ac81871b82145c2c48423084e03541f38e1117560f0437f8c650ff224b460a8b610425008e50a8a2300460d9c4774023942a288c04d856b03460d640098a25138a17fc09f8a1f13360a340118151196d0686511809b142a0d6402c8013144a0ce460e898d0b5635146548d31185a174463d800b083e1d74713813f03fa284c5d4857909f2101c1e086ff18ba2e643ff88c70aba0eec1e68dc1182a2d8460982131c22108c1b3840e82f700d41b0831682bb27b40a6c5ab0afa129c4b285148293308c0e6413d9426242c33384f910e22f4a082cc65066903de50e899d0f96272444e84e68097284c5158bab18ca012a06ec3cf0e3502863ac89490f6a)) (q (ReplayFast.packedGroup 6 0xdec515863f0d621a7c5cc836304ae01b45c983a71b3e1ea41cf81d31902072434a839b079e1c4416880330676038433580b9091a1cf2055c9e901121ef203ec00914361b8c3788071129e2a742fb875911221cfc21e87b30f6a01f404dc07f028a11640fa407180e225bc50a407d9506023c50f837b092e0b0423f833905721a1c1978a150462108c5ad84a904921cac2b7882a80e3365c038800914361bc4371814500fa26b4244808f02c60ae41bd8a1b1506285404d868514c210b462f409b86f6286c5418a15013618fc2b3871d091207cc5ca80590b5e17e4368409b88d6317c2168a6080fb287415c8a1d0156002450d89e908be38441bd868508f2319422d801f142a00841608d83028a365c3ac88910b5630b4374856d194e1bbc5d583c10ae630543298d451c4e31f437886e31456023c54181f11a62129c530832f091610b40cb81d9106e27b43558bfd059e367c60e8c5d0bd22e4c16886f5173a1f445cc809a80e3287c038819d142901c603e8e13143e01c40048a1b003e0dec0948a1508461ba463e86ef17560f04632892d0ada329c2b98c150ca617346c0857d0f8e27243ac88911a8a28ac5cc82570ebe053c4b282cf043a389c22380091436007c61686e90ada329c3778bab078215cc60a86530b9a36042be8d4518fa31944968a2b1732095c3af814f12ca0b3c3e189f1142a087c50a80f0843f34c41098d9f0f522e7434a84dd190209cc71d89d7079e1c441688c1d0c0108760fe87a914e6367c65b85cb074d06765b482e280fb287415c8a1d00e3125c50f847f08ea0dec0478a8306720cbc50a842300fa08c403883b282c71c943e38759112226845b783fd06ee20fc0458949127e098c4808cb6822b0dec01984290686190c10e82448157002450d801f142a287401082c11b0605146cb8759112216ac61686e90ada329c3778bab078215cc60a86531a8a0dec7138c7d0de21b8c5568a2b0572023c2368c651732006449689f10b8a053c24581f11a6227b420686ab1b3e04546cb80091436007c37486ef17560f046168a1d173227c46538a1518fa0dec632892d0b8a3514448875905820ae40f88d3113da28ac6c1840d1b3e16ac2b98c15029e1aac2b686530916023c19c80210aca159c4338c1d0c020b4437a85531732125c1bd8a1d18ca2a0c23682b91b0628540a28759112216ac6a28e270dde2eac3748c7d0de21b8c1978a61087210b40ec821f07a2308c3e8809b09460b8c1188025007a2034055872b172a05f45958b3e822b1b3c5b18c1d182618040b185530f860dec50e8c6515060ae46c185ab1a8a389c1978a61087210b410f81d907a2308c04d847f033a0b8c39582410492045210fcc41032e179c132859683e300cc20081f1043b21343dc811a821f284c276810f0b01084e63e8d45125a17144f6840c8423286c3138198821313dc0848afc82f70bc44f6896517fa2c046cf817a83fb389c22381ac83f3288c1b78b690f1d05ee574817a81c3038451141f796760b1432141a1859e367c0b2c7c30f52068203dcb3b143e288c16280250f1e293c0b28b1480c7018c03d898a83eb08744a141e3944607d41b7850e839b279c370417b8aa6308c1da817a81f338dc71c83ef01f106c658081ad8f8606865ce817b83a604fa0a8cc2302a105563498154829b13740a641518d2a275c26e815082ab1a5422281519c7605361398c8082932adc49e414796a60874289413f8d2a072464040c78012286c00f8c2d183a2ea462e83c1142a329c063413d873610fc0e98c8103921a5434e8e37077a275a08ccc5d08ce27b42064049944a125c1bd804881f3023c71b8e3907e20c7c29c820504060f9a078c00914361f4c31a89e910ba0db4509807d0cd6056412882471056190c34c887b0e650126530807d0092091c1d2882b08e9035604e8952818f31f439c40ab89ee17dc5ca409b9b2e384450f8d8307a2275c34e8445190209cc71d83c9118605fc1764097802631f202eca1d00ba086a03ac1b100ea02aa032c4f916a9016643d803c8097284c3778592807b1f74527849480570d8440e811880272714316853f0c7900260048013053e2852009c0090026026c50f802b144604fc50a402b898621b451283810c5a17544e28c548047227c5b84009944628540048367140900260158a13004600245118a15049e289457a86a48057004c011867f0012288c50a813f00b2055401582ae805b2874313894f0b7e273c39f8bdb08c2051c2ff81730cfa1a0c21e885317e2223444d8823124626942a6849a8047288c50a813f0046108c1b3840e8057068c35f8c1e8047287c00980091446285409f809b03fa025c03f8023144a0dec0c08a1315ea287c4a785bf139e1cfc4a18671123a14dc29e823b097a05cc50e875b0eae30941b54023802600244e1862d142a287c03f894f0b7e288c09f809b03fa025c4a18181123a284c42984bd09e2230409e40099446285409f804b05c6288c0258023142a00240158af5053500ae02c80230026287c0168a1d142a26b4511804b06f604fc04d81fd012e0142004c02d143a287c4d68e111b02288c025837b142a26342d58d311c4e04fc0fe8d450026174404d85cd078a1c0414b806515ea0be463d87510eba002401e8759081e12c46e084270866365c2be802b067e0ccc2378035018e) (ReplayFast.packedGroup 6 0x30b46538c1d04b901260048a1b003e013c50e87c702561c9454d88410c3630b414b8701078a1f542e68d81142a329c6a285ab0eb2224404d8e2700920dec2ef88ab166e041460e81f31a6227ac021841f0cc210c460a857d094e25941718e110116367c5fe89ed18ca1bea024c0091436013c50e88910eb21f1c3928a9b107e26b443d88e9025626840a28a15007e007c1bd804913ce058c36d8191082219341618b6901c20b1463c810505c61fec63181b28093389c0048a1b009e28743ac85ab1a8a007c3e3812b0e4a2a6c420861b185a2e6438083c510f617346c08a151456329c2658bab13e209bc3308431182a15f405580b7088e3194233844f12ca02e40708048817334c44f68bfd1b3e1ea42a987c303a632040e4869518460f3c38882d1183a097205bce11183a002450d801f009e02ac50e85cd1b02329c3e387251536210450a8b99078a30b4380887b0eb2132c4f8826f086215f4095861b0cc230545d5837b1c4e023c44888e9007e28ac40f844f12ca02dc31384110c9631f45b480e118ca324c3008279020a0e9c38989eb011502de0558a1b143a1f1c43d875909962eac6a288e900da2e644d6812b028a17346c08ca703222cd41038163176231944aa8d310da204644f581a08137065404d40ab943628743e3887b092a159c4d6812b0faa051431a8baf166a26f40b1408785ce056416a846a80fb089417d4079822a0afc321404f9b2e28540048a1b011e2b943ac8891009e177c2ee85db00f2073454e84bd0e7e02ac2f585e3087a01f44f489e117be0e6450f859d024e0e5a03eca1b0156073456d8759092a21fc3bd87790eee0e6403e8a1b0c6a2a4450f82e280fb2f7c50f859d024e256203cc009143617742ed8adb0bbe2b9444882b90672023c50a802106f611b4541807913d22a8c3538685090e11e41978a61082a1cf4101807d00021cdc099820c80fb22ac291811b161a06f203ccae51a8a16ac0048a1b057231943838ca706f62cdc698841f0eba0f7c5418e270bba176c56d85df0672023c50a802100320f143fc8c1516f601f40048a1b003e0dec59b8d3115ca35146538c2d057231941ef85dd0bb62e641e287f9182a2dec60e804315b6285400c85ab0e0e107c3ae846d092e389c04782c1007e28ac01288ab149e016401e85231052360c5e38b63094e0cd40d4831513da2ff43558d9f0236030c12c81b904721ea404b88e70aa60b4455780870012286c00f85db004a293c2ee8adb1156148c15c846d06f6177c0d28457138e1b4412c85a7047201e4120806d046a255c51084fb0b0d021e3e1871109fe0f3c708815080fb2f7c22d846b1c22001423c89ed065e29841c186ab082a0b9c39e83150406360c05b8b6317fa0b7c6098d9f010d013e57288910eb20ae40478d97007e002450d801f00fa07340ca84bd129e1cfc21e87b10f6a02ac15089e913c221ac5ef8399143e0d742ce84c7009e257c4308b730b6a2d2c462837b093a30844db80b9025901f657282b90672023c50a803f0012286c1bd846d150606441ba82070c562d8c06a8d8300fa1a1462f82e7083a1a3a03eca1b08da0dd41bd82b900fa11ac1738a6081ab00246538a1b057231941ef803f08da06441e287f9182a2b943288a15011e081c5b183390c560dec71388910eb216ac6a28021058203544f4868503e22f7c22d84791a62129c7088005014627b418a8c1314c22ff4355873d1b3e022c05b82df1b5503560048ca71436007c61682b918ca0f7c01f846d03222e641e287f9182a2b943288c1d00862854047820716c60ce43158a8306f6389c44887590b56351401082c114560a4c0898bab08ce113c186831500fa2f7c2358e1108f2304c197819714c207c412e873d05a20e9c06a871304520b7c043412790c2231204bc10b008609745c98bab012e17a208dc6d1138d02e60978830815702242b28bdf143e026e1ae804e810f36ac045407d943611b414985651006064436e86db06ea0dec24b88910eb20ae4012840b010e11fc2118389031a203403e8bae810f287c3768c21101a2ebc2d281270daa19144de8b4d07fa050a03ec5a50c8a2cfc4de83fd023500960f98025143d01c660180aa807f021c50f8a1500fa002450d86ef043200fc0388a14807f0dbc04d834f011e00fc133819d14c21f843038685085e0ccc03a8477133e165451d82030486051c11c4071810e287c1b780b9143a086403e809b00e2002450d8aad0dde0d3c047803f04ce067453082e30fc2181c094842f066601d439582430472096408f8165143a1f1c43d8a1b0c6a02244e089910ec217041c9416588d611dc4cf8a3b0406051e0ea819281fb053c53f8c5881170b3c0b24087817228743e3887b00e2002450d801f0de21b8c556835d098e05144d087d50e4a26b44748a4f009e135449a837700da2854274884701160d844a38919127e302412c85b50b4e176430a860f010e03f41db866b021a056414a824b048e2a6411c40b995ca01f2055c383055a18ca04dc43b06ad01f603e8009143601c450a8d970dc61bc44a78a9d0bee1d64448873f087a1ecc3da809b1c26287c27887b115b228743e389a5015602e44f081468173002450d801f0dd215b465386ef17560f042b98c150ca6360450e85cd0afa31f4632892d16c2113c4b282cf04ce023c3e3887b088e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c443f783af0d2a137464082731c76019408589b305e9018e01c8447000e37046cb80750b9a285403d808f14322cb46c08009194e286c00f8c2d17320f142b98c15094e259458085ab1a8a15b4698841f0eba15f42a983b5133a1f2c4e4802518ca31f45158e2718461a5426e8c8104e638ec34987ef0e220b4460e80430c022eac5f488ab00c626cc04b4063913a286c37787cb194e01fc24b836f000627442f48b9303b6018c0ac8a6080ff0d843cc823b12e2112c2b8859880f3384c576839f07361a540a68e3b0d1a275c3f78e270e2206041688bab183a2e64300406b85c6050409d8b69041a16c426b85b714c210b40ec891f182a129c4b28b010aa600144f6817b17fa389c6cf83c715d208fc3d7813c80cb1cfc4a7899d0f9627241c785ad00d605cc460819d0b7500e650a8075143e38442e68c7d1456365c2d58d45000e37040048a1b003e30b465380651b022e6433183c50ae61e9460a875d0afa2bb40458a1f142a01d44d680651b020dec70885cd000e023c5158d970012286c01287cb025600e40fb80c4807300e450f87cb0256002450d801f17320f143928c7d185a329c60e8043026a17144d989d10c361c8c080838f0e6205843b584aa80730284713835d129e01fc127806b0072230403c88ea814334c40038dc10b5635143318009194e286c00f83c50f4a1d742be8aed185a15cc60a8c7d089e25945808b9d0b2227b45fe8d9f15d2275c34e84dd190209cc71d83c90c462abc3f78bdd0e220b445c98c1d008631942f4408b80f634c403e84a712ca2c04043839f03a632040e48695173a389c0c0872313e21712043c623026a3074021407d9c22287c6a2844f12ca2c044f68bfd1b3e2ba41cd859103a60c64640407b81c2031203cc62f14c20fac2e04075800e023c50e8b2c80cb001c0478b2c809f2e6462c84b70ced012616886b2807f0bbc1d34021973231941644007800e25bc50a40079446001c0048a1b053628540108563009228640048a1b0ac6242c047814500ca00fc02783390fa901960048a1b028a28642b1890b011e224427c86e90a7e31dc3ac829b142a189c089819903220dd44f388650a722f2c36d80350a1a0ff44dc83068093287c02485df0bba176c01f85cf15b6148c36840499432285450f84231436158c3748627022606444f089e70db60124539402186f6001c0048a1b143228543748627004201942a2863f007e27844f381910db6012421c8a6080cb0084509837b000e002450d829b143228543138a1d05720194211847f144e17fc3688a7280cb287419c808f0012286c50f8145009e002450d8a1f028a286450a86e90c4e2fb40c889e70db6012421c8a60809f22443ac800914360a6c50c8a150dd2189c2ee85db007e2b6c291853d0da20e3c0c78955129217b421e895308aa22d440c80ed1745012644887590536286431386d1015e038c2ff824d13720ff4475843d09ee1cdc25c402186f6001c0048a1b1432285437486271546159401f813703221b74010843914c100fe448875914321ba431388ab0e6e10f42a484610bda17ac5e940218ace159455188910eb20a6c50c86270da21be42ff85370d0226e457183fd0f7d001e5118007142a25ba003c0091436007c0038021142a108c509836f0dde158c38a875905c6114c13680648043002450d80071426008450f801f0dde158c38a8bb511321d6450a863f092e0dec01f81a305ca1af45b4831d03d500fe50d85630c7e279c3e387f7135a1c940a280a1007e021c530403f9536058c4d088410db6074413b85a70a8d008650e8009143611b46a285ab0012286c00f800717520f041f98ca7142613e42b182750f4a1d746168573182a04741bd8e27143a1bbc50a80210d3614ec6cb8d83143e05147088bb511321d640508c1d18ba00fc4f489e708b6146463281a7000a01e42278d310916084c6cf82290116033c180817f050e298201fc4f90eb22db45e989c6800f002450d8a150092287c1b784231152002450d801f007e28540278049143e01ec05581cd06de28743e3887b011e0d3c133819d021a1e1c5308aef00fa04a4217833300ea2784437868508ee267c51d800704060fb40ac806d04a202ec54d8c0916ce082417f40758012286c00f803f142a013c0248a1f00f602ac03e836f0542044c2b28567011211ac23b899f1476083c06d807509f62a041ce891081571cfc3ac8891129e1eb43da87b31436287454e84f1039a0dbc0ce8129023e16d45a5827f038e070c0558a1b136e0de41fe86dd032102ae05589e10616082a055c73f0eb222444a787ad0f6a286c50e8a9d09e207341b782e316d210440948191166a047c36e83fd05fe0e644db892880f701ec4b78a1480f7365c0248a1f142a002450d804f143a099c04788910eb2108c1b787c710f600fc00f80ab0012286c00f8c2d009e28740248a1f142a31941ef85ab1a8a111c7138e130f8e173443d8d811456329c3fb899d173230741a28bab13e209bc4e487f908ce1d7460a85e1089e259416787c3016e287444887590012286c4f487bd143e0dbc03d80f0816f34c408c8d9f0f522e7434a84dd190209cc71d89d7079e1c44168858504b902ae1718b69091a04a44e48a6114e60fb439e806503ca01b44a984fb0155026e4d9809a81570c2406d40499b2e2854024896e8137) (ReplayFast.packedGroup 6 0x127c0df8d810afa2bb40fe8b0112ca129c60a8701077500b603a80091436007c002829b00ca00e43748627000e0e3c03c89cf129e1cfc2048555005a023c596402d805a1d5c31788ab131222b41b0823b0f3e12d438f84af058e23c41478b33068e195c32a852c80f316ac6a28009007217440028c7b0016329c698841f0eba01ac7098a1f00ca17340318d97000e370403c8007011e2cb203ccd810afa2bb40fe8b0112ca129c60a8701077501d6003807b1429001603a800900c601ac50f800718ca0f7c5ef8d8100ca17346cb8dc1194e00145808965094e30541e28290800b001c6e0806b1c26365c03285cd143e018c5ef8d810b5635140048c650e0e329c03a8d31083e1d742be8aed088e0dbc1cf81d31902072434a839b15d2367c5fe89ed142a00141718b69053101d6003807b142901ae03285cd00c6002450d80390ba2365c2d58d45000e370400f8ca700ea111c035807500720dec0318007011e125c50a826705c6050409d8b690b622e342468391036e06ec2cd838714c2227c3a0873d05160a9427c84a080d731ec005806b000e023c596406b9b0201ac69883c50e02107c148875d182a15f403f835d00f101fe713817b16c231944964079881207842bf40758012286c00f803906f601942e680630ba2001c0478d970b5635146e08c2d194e384403a89b3142a0a6c4f5807b165a30745cc8d311b02010c1e28701052e107c330875d182a15f42538aed12ca01f45808b61000a0e7c25682b103a6040c6408e2704f901d603289ad0e4a001c0478b2d00ea04ac09082c7068e2f1203ac0071b8238446cb80650b9a023c0318009165a36042d58d45052e329c0358d31083e1d742be8aed0e020f141c78075000e37047088d9700ca173404780630012286c00f8b2d1b0216ac6a28c2d052e329c0358d31083e1d742be8aed0e020f144e88c1d0086198460a807d18ca1bea03ac5ad14b6389c3e181d31902072434a8b9d160225942538c1518ca1fe2035c00700f62852032c007011e287459640638012286c00f80390dd2189c5158d970b5635140038dc1185a329c4e28025078a1cec3818a1500f21734531806b00c634c420f875d00ca384c03a8d810afa2bb404480c301de26cc00984470cf62eac60e853d18ba198460a84a712ca2c041cf807f1c4e2e7463286951732053408c8b9e8113001c0328e1300f2002450d801f004a28540358063007201d4045899d0f96286c3748627129e02242a2857f11560d7c4c487d90cb23122045c0071b82365c2e685ab1a8a00241e28703194e34c420f875d1b0215f4576873b1c4e111c3e18c650ff23054253896516022e7434a814d1c76275c5748d9f17fa27b45cc85d10012329c5b08c1d0012286c00f8c2d0086144419a89d101ed01fe2d0857e80eb001c0478b2c80cb002450d801f000e2854035806300f200e40478a2b1b820194003808f165901966cb85cd0b5635146168025078a1c0c6538d31083e1d746c0857d14362e641708447133a1cec63287f9182a129c4b28b010aa601944d980130cfe169c5d581cb183a046412e857f1b3e0b44713807e80cb31946c08a1b17320b842238d310f96298c2e68025138a365c6a28ca700ca389c3e18075011630745d5811904ba367c168809680ff2ba438887c300fd025e574871100ff308c3f7815480eb274430d821b12ba07bc442889b00b901ae03c80250072002450d801f143e0b840358e270afe02242a2406b8012286c00f8039143e2e646168079183a001c6e08e110b9a16ac1e28ca7142a01ec03a8d81145601fc0218d971a8a1c0c698841f0eba15f4576873b1366004c4f5866117561f0c60a881f094e01aa03fc0091436007c01c8a1f173230b403c8c1d0086001c6e08e111b2e17342d58d45004a0f143818ca7142a01ec698841f0eba01d46c0857d15da0b843e5873b0ba228ac03f8c15094e25945808b9d0b22025c0048a1b003e287c6168c1d00860f1465386230142319437d40a19c2201e42e680071b82365c03a8d810b56285403d8d311a8a27b45fe8d9f15d2275c0048a1b003e00e450f82e114c62e646168c1d008600941e28703194e107c3ae857d15da1f2c39d85d11456188c52d8661182a02945808b9d0b221a740a683c90fde1c441688b93014228ac0048a1b003e30b43ad814b175631942ba40a198ca09745d58417164e052c45584e8812f1a540a68e3b13ae2ba46cf8bfd13da2d840458c650a2101ae4f6896517fa2c04035408b81ee105c593814b115618bc274407f8cc2057c4e880f7175501e60038a1d011e2cb203ac007011e2cb2035cb9d0d2a367c5ae814c80c707e4062403980720dbc03a85cd001215b463e8a19000e023c6cb85ab1a8a3704653844715062cb46c08a1504ce01ec6328d3107be107c3ae857d00d6001c50a807b1a62023c5968d8100ea17346cb8dc10012286c00f8c2d194e0f140318ae91b3e1c6460e804280c7001c6e08d9700ea173450a807b011e00e45968d810012329c50d801f078a15cc60a84a712ca2c042d58d450ada34c420f875d0afa31942238c7d145601e40038d9700ea17340478039165a36042d58d450012286c00f8c2d0ada329c50a807b1a62107c3ae857d18ca111c63e8a2b1b822e641e28573182a129c4b28b010aa60ed4031835d03022eac60e860105a2)) (q (ReplayFast.packedGroup 6 0x31a450f8423144a27a43ee89f9090e01ac1c088a9011328944e28641011e285c03c85050422287419c8124810f28440038a1680df050404c8a2080d3287c2118a8317c610ac034801501e603a40758743063e0fd4241815b0e7a28bc03783d280ff002c50b4059944a07cc3ac88910f7a016438e85670c8e175a03ec73f144a19943ee80cd0c8e19244444025804a01f442d862480fb009424c4079942e0024508402386c2008a03ac9e512aa27340f6406b944a27144df4065886a313a031cb0b14c1014650a805114460e04530843480a3018c032805105720ce43748b2d09ee0a04195405180c6019415c83390dd209644e2805100c6019412c806b1445014650f82e112962cb4509809d07fe14fc028406b85720ce43748641138a252c1b78b2d142605b404e853f099a25f4028406580c6285403283391712284c29f89c5047a146c44f859b0fce0c3c2f7810d143d01960328a1f053d01964e285ef05c20ffa031c6e90c8227144f48a171422001c0048a9300c60eac33487e90fd60f8c45586290cb60642031ca93138a018c5118a1507022f8a031c80d0fd60712005c00b142101461958bc5113e0ea2023cd451a621d740ae4039887228445c2800d011a0504585402590ae216430d401f983a05c450a400b8012007c50d40059b2e16ac6a280071b82002450d801f185a329c0028a13175206041f983c10dfe389c0058a1918f6118c1dd85d10eba30540128039088e019469880470012286c0038a1309f22864356809d1659011e50e8d810b9a15f40bd8b6118ca24b201cc0091436007c00380050016009450c8b99194e30b45d486ff077630542d58d4507e60f04231875d0ba20a6c63d8a130302389c6cb8dc1143e384401c80091436001c002800b142613e450c86ad013a2cb201cca1d1b0201e42e684a71a6215f44b28aed160201f45ce8b610fa218c40e9822b027d009650984f914321ab42af889d0dde009411081de8017002450d801f185a00145d483c10e06284c0c08e270dfe365c2d58d45000e3704653800b00a226cc50a8013007201d460e8a1d1b0203845b48c5d0b9a34c41718661083e384460a875d094e011a028c00b000a014450a807516d20b8a028c0050012286c00f8a130016018c0358a1d06f61bbc50f89ad142a01d45b48050808f15f44b28aed1602011a032c0091436007c50984f90d5a0274003866b00ca03fa03ac37b0012286c00f8a1309f2001c2cd8a6100cb0a9421c83e480c7002450d8a13003e13e4356855f0af2227437780250836077c17085b9143e184c03280f68017002450d801f000a284c0c08e2717520f041f984f90dde365c2d58d45000e370465385730f4a30543ae800b0216285401c8a1d1b0217342be8063000a002c0048a1b003e284c50a837b09f2227437780250836062c21c8a6080c7018c6a284a7029e038441b838a80c725945808553008e108c1718453031629ca023ca1f1c2227ac0d640398012286c00f8a1514260dec27c889d0dde01ac012841b031610e4530400b8b5635140048a1b003e00145d483c107e6329c3d2875d185a15cc60a8c7d142606041bd8e271b2e001c6e080750b5635140048a1b003e00145d483c107e6329c3d2875d0ae6305463e8a130302389c6cb80071b82002c223806300ca28746c085cd094e15f44b28b010aa61f0c0028065143a26743e589c90b9a36040318d310012286c00f8a130302111c0038b9906f6389c5d48d971b8230b46538a1518ca00e46a280c913a231ac60e811902ce367c04b400b800a00941bd8a1f1c2201fc50f899b004a002450d8a1306f613e444e86ef001628743e58be90e4a00b42a180470336285203fcd310012286c5098635173213e444e86ef000e319403f816902de05ac2af855b164e255c0be8b9480ff35140048ca71436007c5d483c1185a15cc60a8b7b0b560fcc3d2875d18fa284c0c08e271b2e370401c80c913a231ac60e80c704ba059c4f686b70cbe11043728d9f15da2e740fd87d113ae1a740a68e3b07922abc5ee855680eb01ac50e8d810b9a15f403f844718ca24b40438a1d0b9a36040048a1b003e0014509818109f2365c0038dc1194e0cec335807900ea10e4709807315da1cc40fe8ad900f62c02043cd3102f628545b082e3028204ec24080950b6101fe6cb8d810b5635140048a1b003e00145d483c107e6329c3d2875d143a17342be8c2d0ae6305450981811c4e001c6e08a1f1c222bb403c8d31094e01f44b28087036101ee5b0846480f328744d680091436284c00f837b09f222743778007067601d403c81690a860274163832280f308ec39880730336285203ac37b166e284c37780c9142a038453083230872027436c406b86f6002450d801f142613e444e86ef000e0ae45968acf013a01342cd8001142a106c5308439054a1cc436c40658012286c00f8a1309f22274003802508360dec3778b2d013a05a450a8039084609b40874063942613e4003837b0cd610e403987410b5228540ce81e2807313e411d873104b601ca016ca1f0ede1d6c05f400b800e002450d801f142613e444e802508360dec3778285013a2854214826d0bfa1b62002c009143600e42e8800518f6002c14d806b1c26287c03285cd00c6189c6cb85ab1a8a001c6e08ca700ea34c420f875d005a02bc07185ff0be6) (ReplayFast.packedGroup 6 0x4363e1810c82131f0c084410d8e12013a084c70b009d041e0058601142103ee508800b08e5037e2c28a1c800b288c0028a10801328440048a1a809f03ec0278268818f038c06480ef113e243a05fc107021102ae13886c0811b287c05f8a2480572054015406580ca288a03ac381021901c60638a1080c303dc2f74045820a0114512405f81ee1f0202dc1050fb1010608283b9144900c603886b68047093c51240018002284450f82c301ee0adc50e805f00c2044c0878a15144628145308423002a286c21c805b115202ac37489f900460b0c08789f900d61ba403a811501ee0adc50e81130b662d0c0c5827f09f618640e18617038e0bfc369893d07fa318c2a6806d111a098407682aa8047008c278860901be0102011c0bb04761c7c0114001942200040058a1680030adc50e82c3160e03dc0308001021e00c4046866f18c214f42928305142e210429e8b0701ee1814082854514361ba4362867b142a13c4530843901bf1fd4374806b0c1a062c30e40318eb613dc06f8061056e287408a803114460b0c50a82d914c21ba421c818b086a046206fc06100be0adc50e803105861d6c27b821914462854530843900b609ac0c580df023100c62ee8030823323ac05d838e822b045403c8a1a822b284c37580610002242c5938a23022a06140c1869114c2285208ac2c3056e287407b87c1142d044e04e8a11011e242a07dc0fb1901043e1638696821b10e4347410580122842081cc650e0d040663283de81f7080402740238046289203ac075144900ee01d8a2480a3014451240f7938a2892009c013144903ce1698a2481e3168451240eb83822892074c5a31449039e1108a2481c312ec512406780ce289206ec1f31449036e1708a2481b30c4451240d787ae289206ac1e91449033e3fb8a24819b175451240bb94c6289205cc351144902de3e58a24816b1cbc51240ab8c722892052c7cb144902865ac8a2481372acc512409786e6289204ac3ff144902362028a2481170fe45124089936a2892043c7cb144901fe3f28a2480fb26f4512407793362892035c9df144901a64f28a2480b322fc512404f809e288a02bcd970b9a2fe2026ca1d0e3e13440ff8883097d008e4e2802312b9004650986ef07b9003e00780110099001e0038a10809f013c4b78a14809f28440028a16807b2c9c59c82368077284c203879c806301e450d4015802a01e450d4015807600c451289e9002a284c2b1804f007a285c03c8599026228944f4863b143e14ec07d403b807600c451289e9009e285c31a885c80770054509803d0a76005450986ef0ac61c5401d8c0b00760054509807f09f21bbc0c585db11562e6c5e9403b8872298201bc43914c100c65088007142d00860a0803a802b284400a8a25000e285a00ac04f007a27a400a80570042287c4cc8725142e18d42828a750746293c40e882d09b6278a010c057002a27a40278021143227144ed8a168043008444f842306ce22a402b8015009e00f401b8a11009e0054211836715060084184834b13d2227c4bc805700b200c40348a16806f1d6443d89e9142e01e431a899d0a0a2cd4226881d105e26f45308a9b0eaa1dcc33c83fc8063159c43d808f000600c40738569016a01b450b8207040a080c31a899d0c9e0f64558803680430a7c2118a7300422844047832d110201dc10a83671152015c00a89e9007a224450b86350a0a2cd4226882f137a01aa03bc04f05d6015c00a8a11007a01dc06c84fb13d222441f4882f13b6285a010c057002a27a4508808f009e00f41898a1700f218d42828b090042287c211868b166a113441789bd105a0a7c035ca730eb20fa421e84fb07fa035c1dc402180ae005450b86350a0a27144f4804f0e1e389c01040579422001c50b4015942200540038a16802b28740278015056e0aec3958057010e01f403540878e56287c2118367081d005600a8a11009e19044f489c5038a287c2118605090e26fc1c0868b011101ae7138021142d015e4f489c5137e31a41c08a1f0846103a00aca170c6a284450e80870672015c03580e7002a0232035ca1d142201ac043c08f06a61582035ca1d142e18d441e8a1900ae01a650f8423003218d44f4804f142202340c6885500d1015e1d68e270041013e50887dd144a001c50b403f97321bf201ec69b010e01ac02b8e27007a008450b403d80d6286402b8a831c4e31f45088a2b010e28944f4807f185a287c21183671152022c50b80090c6a044c6538b9913e21c8c1e287010b8a1d1c366803d00d2023201ecd450b5628944f480091152044c5cc826f0eba2eac50f8a73088e384c3ee8d97145628746c085cd133a113c2f089c912ca1b4416787c304d232041008695173a1ea46cf83a718ca026a010cc7d143228943ee8d971422023c51589e900fe30b40048635107a2edc0a28a75194e07145cc88b914c230740d589b5137a198c5278439086a010c0e787a50bea351460a82070db6224402c85ab0eb200f421883fd143a360c43c8add0f4e2d8c3128bab09e206e40ee881f0b1a1784027803f180600844b28d9f0dea1c4406e408d943e0d9c5f18a110672108c047808d056e0904124832f177a0c7c11886df06aa254a046ca1f08461cac0c34069943e0d9c047833900d1022e50f829e80af021c51287dd1382015a035ca11010e))) (q (q (ReplayFast.packedGroup 6 0x173400b811d1456329c5f4801918fa15cc60a8d97003f003c6c085ab020a329c69883c50e06107c0858e27008e2d845cc8722803303bc061810514360f8407b86e90a7a19ea00bcd31001e2874613811d1b0204146538a1b0b5635144a7870f00d201ac00c8025078a1c0c00f841f13da1d745fe802901a203bc078802308460d9c2e685d31c2600c431788a9036a20fc42180171b2e15cc16b84508063041450d83e1001e287426788f10b6a309c00c870f00d601a40188a1d020a286c0058527036a20fc4218c630d4100c60828a1b07c2003c50e84cf071a02d4005894f1156147c5a584f708d21bcc0d787b305fe02e2014c00f0052041450d8a1d184e00641f08031001e041450d8a1d00221c3a018c93d0a4e133c02c851f0c5e11a2008c105143601ac034894f07c2133c1b0861d120a13c40084029943a309c4e4838e804b287461f8c411366009430f893d0a52186c1c7804d17dd007e5088a2b03022eac0828ca7001630b460e84ea803324244818492802f041450d800b0dd232ba008c1051436002c30586b50c1d003e50a8a23001e287c21181871446285450881270022023c0a0813b13ed00460058c2d173230740218a23142a003c50f84230e020a5c1e281271b8200140828ca7143616ac5088d4514262ea40558c150ca63194092830d0022060450940119b2e046407d803b14e5003e00280dd000a003c0418011129e00a40798a128023003c6328127142a284471380171c4e002c27b8105143617743ad80810106329c6168701078a1fe460a83411422049c19c8dc1000a0f8450a85ab0dde11242af852b008201a42bd8045183a00d410380430de622740bf8d970022023c00c80b11002032c0768c7716ee03fc0bc853505b62f1c6c18135008d004644e8c1d000a01140828a1b00d20f8400586ef0082389c6538b990e020f143fc8c150ca2288c0938dc1142a16ac6a28ba90a8204940cf804b01f60c342f084391806047c58087270e2e1f0c574804f1b3e1a543598b9d05a2004470840179426007c0068016803f28445098d9714562eac6328c1d00e613f400f4029824e00140828a1b1422023c19c894f0302134c2628a130d2e13dc4608326803f16ac50881271426365c5cc8701020a329c1e286510ff230546a28d3116f6048450a801914562eac1a08dc1000a14440398481178e2d8402389ed1b060e0c35580bb160231f43938717020e012200bc0170c8500461b38114801f31940028077142a041450d84c51c4e00e400782bb056e365c3218011024e003c00286971446284419c8a15011e00a40078d97057600e40828a1b000a13147138a23142a284427d84f900de0c3c5858255046e143c00f4029805222740188255061e01bc069848e8063041450d86ef142208dc593853b18ee02844a94029942228ac2d58127001e365c3808105194e0f1463286510ff230546a28a151436001426282bb056e190c6988b7b024200e47138bab00622b6400f823704aa036c1878c7d011e0aec15b86431a62288c3958d971b82061c2118e1115da00a4094401194262ea427c86ef113a004404f80d702ea31ac0eb823b0063274460e8072803f2eac5088a2b18ca007c113822d045e08cc3128c1d00e5003e50881270672003c5e2401f9422002c6168b9913e22eac6cb8a150032023c5158c650672007c002807f175634c46cb8105194e2e6438083c50ff230541a08077024e370450a85ab142201b460e8511006204e40398c3f188232544e889b309022f1c30f81b916c2011c6c1872506c224541828885011500c6002807f1422002c6168b9913e22eac2d58701020a329c1e286510ff230546a28b7b0242049c6e08a1514362b5c291853d0c3631f409a816713da00c401e401f92a603b4064800500fe365c0828ca717321c041e28c650ff230541a08077024e370450a85ab14220344057853115b217ec60e801f008e01cc6c1872506c211c404683048193186c60e8072811b01f408d408b9106022a039c5ab001630b45cc8701020a329c1e286510ff230546a28d3116f604840938dc1000a207c12e89ed0d6e0b4401ec65d0c05003e50881270672142c01c81051436285450984f90836003a008c03d1425003e5118a11001e041450d800b001a256c585809d14c210e40084039944628440938339142a1cc43d8812d0e421cc40828a1b000a288c0938a1505760adc39580391446049c15b8a1505761cac6cb80050d2e03240718a5b0e421cc40828a1b098a389c6538701078a31943fc8c150ca237042d58a111a8a023c247828d030e190c1a58353084a109c20e84231a6238440468b7b01c2048450c8c7d15da076449687c316c2013c4f6869507061aac5664039942613e4377889d00e6173c01c808d0ab62ce2096c50b001e10f4147800d0b36284c58584f9054a2982024c04900ad04a64d587c3009e1a545ce8b01025227b45b08c65125904a61c186aa824f285400a8a22824b2ea40058c2d183a010c0828ca7142201c42e8801e824319b418a85cd0741046670986b7023e0c5408c411f9a8a1adc60186aa806328445098a2b17562e640828ca700623194083411d802a370208dcc3f18822f1c30f854d122904665768b0102190456210868e821b384c50f8e27088e0432053c0a703ce2762087c84313720c12084caed0211) (ReplayFast.packedGroup 6 0x384450f8d9700622c040178b9d014e1f440084015942a0054511402d805a0e3200cc02d00310146016805080ff00b407b407d805a0c845124061805a018203dc02d038901de016863680eb00b42e94073805a03a2036c02d01cd01ae01684d280d300b42674067805a035202fc02d0199017601685bc80b700b42f24059805a124a02bc02d016d014e01680a4809f00b434b404d805a0252025c02d011101260168c26808f00b40434045805a0f2a021c02d15ed01060168b06807b00b403b403b805a19ba01cc02d00d100de0168604806b00b41f040319b2e00c2019c403142100c62d586aa805f0e6c2c882fd009d009663e8024805b00b40008a16805b28544b7402b943e384c28e8aed1a620ba40864029943e108c5d98111022d003e04e8a53001d005e5ee8a1680271734622400f82260d6a003c5cd005d00160828ca7083e104c69840019446003c50e8105143600045098005000e033a002c0171b82000400980050016041450d8d97007600a2009c017002600040078005143a2bdc3ab876d0ed22874613800b020a286c50986ef09f2026c25f8527115618bc5a18c050c1a060c0158492802f004c3ab8dc10002284c0078a1d020a286c3cd8d97000a2fa457b8067142a00dc01483670ed200b45124013801e28740028c27142a370400581051436000450986ef09f2227457b89c90026000450981051436003c50e8a1509f202b404280a907ee0e0401b40138836004c01881e5085229cc50f85a70b4a005c59388f9029500c60078a1d000a309c57b89c90002284c44e8a151b82002c0828a1b0dde13e420d81e5002610a45398075143e1e0c249809701d620643bf84aa80270414653800b17520f040078a1d142613e43798a1b0dde0f8444e841b0082309c57b89c903ca25540188af7142622745a385790a7e004c0878276806315cc60a8b990302389c2e68d970e0636042d58d31083e01c40234029801e360450e85cd0b560414653800b17520f043818d31083e284c5cc81811c4e15cc60a8071008d005e0078a1d184e13e444e8af713920efa000ca15000a0002008c04f13d61a52000c00f143a2bdc5088017020a00541e2873b011e03fc44f8429194e061c2298001020a286c1f0800f143a002c4a7870f01b2133c57c806900d6004441f884311e2147c0188b4b18c6149c562876d0ede098c2f840018002305463287f88003005c214811d0b5635140828a1b08261d740c38453001e284400a83c51b02365c50e85cd0afa309c4e4808f01fe227c062833b194e002c0148c7d00be00045a380750c86186c12980530166016c05f84911c262bb460e810d00462c044b2844f18ca1bea014c017085204742d58d45020a286c209875d030e114c0078d81142200546cb8a1d0b9a15f461389c9011e03fc44f8331018a0cec653800b0052174402f8001168e0e0403a84010c36094c02980b300b602fc2488e1315da3074086802316022fd403d4029830e003c50e85cd1b2e2844082808f145636046538029160225942278b99004a2eac065853902a6319460e8c3f00461bea014ce27001e36046cb85ab1a8a0414209875d143a17342be835314220cec0478a2b194e002c61687270e2e015c07c8bfd17321f0c0278695173a38445398029142200cc50e8c27020a286c1f0800b09f21bbc0658b430c1a0104615814900d21872014cbab13e21c8c0148b99143a309c4e48a11020a28ac653800b185a00d401c8105143601a45cc8a1d184e2724653800b185a022400f8c1d0b1900e6063861b183a163201acb99143a309c4e481051436329c0058c2d094a113403e8c1d003e1632014c5c5180500960828ca7001630b40bb401f9366007a00cc10514360f8450c80f70c21005e00b8e27001e2874613811d142228ac0828a1b0b9a00640128019001e287461389c91422041404785cd002e389c698811d1b02329c2d5800b185a1d6c27b83c517321c0c39d841f005216ac0828ca71a62002c6168703083e1cec50d8b9909ee17743ad8a11001e04745158d8113a223e42af8bab13e2198460a8c1d103e365c023402986c2126c1df893d067e227403689f112a603945e38661182a365c0238c650df50096012809317d20f145d58105194e34c40058c2d0e06107c4e8800f1b0216ac5cc8c1d053a207c6cb8c15008d00960128c1d004500961e2873b020a329c0128c1518ca1fe2012c5ab1a8a04146538d31078a1c0c20f875d0032003c50e8a1b0b9a005c1f0811d1b02129c01780250aa231847098aed021a2c046cb8964804b003c6c085ab020a329c69883c50e06107c50e85cd184e272471380f700fa022400f81351b2e011a00fca1d00ba221406f4019820a329c00f8c150031008e0058c2d0085007e0058c2d13660f1439d86610ae6004c5d587fc803300642d58d45020a329c69883c50e06107c3ae800f143a286c2e68017023a3604253802f003e31f4374805f0b660e045308023020a286c2ee8bac804731847098aed021a2c046cb8964803f003c6c085ab1a8a04146538d31078a1c0c20f875d143a1734253802f0186309c4e480171c4e0474011800f143a041450d85cd002e04745088a2b0016108c1b38a7311522d0c6cb801e8047287c7088a5b15da1f0c0278695173a2c046cb896480330f14508800f143a041450d8c271392)) (q (ReplayFast.packedGroup 5 0x30b400280751752389c0ab86ff086a1c0c0088661142a307403c8a61194e0e0460a807705ba31f409a8027142e04ac5cc8a5b0b1a00ba008ca11000a2ea4003801b003a03d40058c2d007d003600a8a11001a28540088a23086a018a008ca111446001c04c80211429001e00b8a1b001e287c00c8a1d00ea005c00c8a17004628740078c1d04f6329c511805714360f1450a801100621e942b98c15004e2e646c08e111c4e00145d48013001e005c00c8a17004628740128c1d04f6329c50f800b185a0104511802900ae286c01c83c5142a00c43d28573182a009c6c0812b00b2012c00f80051752389c63e8b9915c2163433b8c65000d004e60980130cee319407d4029943600d40078a1f0082016a012ca1514460e0421a8a608047288c50a8a1d1436015c0028031173201c200cc01514220ce45118023064a285400680190e56019411a82a700dd008e50880151446003400c8a150e56233c032401994460df421a8a611429005e0828a16801f288c21a836714c22852005c00b142d00160078a11002a0094708801714460d3c0478a1718ca04040818105007a001465383c50ff23054014807300fa2e241b2805f018228746c08a15110e0cf4698806b1452006401880df0eea389c24f84351506298460e8b0b0046015409a802a8053288c01e803500b60e0421a86c2804b0a7c50a4017943e285414f4011942e003c50880151446004400b837d06fe284c5418e27001630b40198029143e00f45d583f317320f1439682cd000a00d47088381069e023c515805b00e601f45c483650182017c50e8d81142a221c19e8d3101be019c0308a810cc2009415a8055004e00ae0518013011e2e241a4850707ce21140c48aae802f00d40088381002e284a014ca2300220d9a00bc02d00d200ac50e4011944628545308434800f00a470880fd000e2bb450f80131c6e38e43118c1307e2005c10b8010805f19dc009c0fd0052001c009810880570054508808f065201cc5534029802a3702007c00f020a285a00cc04100a601641c0843514c1003e50b8a231422000450a8a1b002a2864022807f0076287419c8051001e023c1a78a29065201cc2e4804f057601ec01b8b0b143e121c211802902462c92007c03b143a360c6538c1d04f6097c39680bd182a024416e802f004e284c00c8a11142600ec50e80011436005450c86e9151a003c279806d009900665088a1b143200040288015003228546e0807f1b2e30cc0f3857d005610d42e1805c8077000450d804914322854022807f008e00ec1c08a61086900c60248001008a01fc01d838114c210d2017cc1d04be329c63282888023) (ReplayFast.packedGroup 1 0xa170002000c0048a16800728440068a1d0086360451180070036007407a8c950006003c7088a1f0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000080a000000090001000000004000080084004000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000080a000000090001000000004000080084004000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000080a000000090001000000004000080084004000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 86, 91, 103, 122, 156, 172, 175, 205, 207, 215, 234] 0x4000080a000000090001000000004000080084004000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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

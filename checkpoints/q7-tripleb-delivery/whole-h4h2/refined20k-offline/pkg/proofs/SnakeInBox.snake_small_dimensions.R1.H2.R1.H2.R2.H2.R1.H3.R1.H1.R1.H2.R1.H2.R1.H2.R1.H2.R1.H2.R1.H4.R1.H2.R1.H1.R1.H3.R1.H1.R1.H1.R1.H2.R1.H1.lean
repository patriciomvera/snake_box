import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45a899)) (.fork (leaf 0xc217c2d84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x14224447889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce19c31827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1e22c457831) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c61ac33863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722644b889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1d439855) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x18622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842e851) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde19c27847)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1121cb)) (.fork (leaf 0x1d21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x87)) (.fork (leaf 0x1c22844f89d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0x104a07) (leaf 0x139842))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11b806)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc33837) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1be35c698c7)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1962ac45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1be17c2d84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63dc79873)) (.fork (leaf 0x1a626c49883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c437851) (leaf 0x105603262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc3585b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb355f2bc)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xca18c22825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da39452865)) (.fork (leaf 0xf21dc2b837) (leaf 0x110619268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1de2c45782f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x15222414809)) (.fork (leaf 0x16a2b452825) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d632c5586b)) (.fork (leaf 0x19226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xc3d802fe)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45a89d)) (.fork (leaf 0xd619431843) (leaf 0x12581a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1da2c45682d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0xf21a432829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x6a054)) (.fork (leaf 0x1422744c821) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1021fc3785f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbc5712e0)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1a433827) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021e43b839) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1622bc56831) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc2782f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x10e18d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcb58f240)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfe17c2d857) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a224446889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x10ea1b)) (.fork (leaf 0x17e2844f81f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb155b2b4)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22844c889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239452865)) (.fork (leaf 0xf21dc39857) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc558a7) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x13224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11e88c)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c32863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2744a815) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61dc39863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a433849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5a034)) (.fork (leaf 0x1822844f891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1111e9)) (.fork (leaf 0x1021f43683d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb956b236)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a632c61883)) (.fork (leaf 0xd219c31847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1622bc568a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21bc3584f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a2344580d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x120890)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023846c8a1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba15426845)) (.fork (leaf 0x1d62b45588b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7c881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb5563234)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045f8a1)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762744d88b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c63857)) (.fork (leaf 0xe21b43284d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1341680d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11f88e)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619431823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x20238440861)) (.fork (leaf 0x1da2f45682d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2022043c841) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11d80a)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10f1c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021e434839) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1822c457891) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1422741081d)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e27c4780f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xcd593242)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45a839)) (.fork (leaf 0xc217c2b84f) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1121ef)) (.fork (leaf 0x14224446889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1be2844f88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc758e3)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619c31823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722644a889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d2394628a5)) (.fork (leaf 0xfa1d432855) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d638c658ab)) (.fork (leaf 0x18624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x102159) (leaf 0xc157b2f4)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x124898))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61d439833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1121d1)) (.fork (leaf 0xf21a433829) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5602c)) (.fork (leaf 0x1822844f899) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1021f43a85d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb8569236)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a631461883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0xee19c2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2444688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0x123896))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13a2644a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021c434831) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc778bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xb4561234)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2744d81b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be3646b857)) (.fork (leaf 0xda1ac2682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba1340e80d)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc4d82302)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1c61ac32863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2944682d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x72064)) (.fork (leaf 0x1c22844e891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbd5732e4)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca35462845)) (.fork (leaf 0xee1bc33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021e43a859) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac3384f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x121812)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1a228448889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23746a89d)) (.fork (leaf 0x108a0f) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a232462889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1b432863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da394628a5)) (.fork (leaf 0xf21dc33857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2fc588af) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc357f23c)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xce19431823) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b45288d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae35469853)) (.fork (leaf 0x1d21c434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x6604c)) (.fork (leaf 0x1822844e899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xba56d236)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc34867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c638a7)) (.fork (leaf 0x106a0b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622bc56891) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21bc3384f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xca58d240)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1021842f851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10760740c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1942a845)) (.fork (leaf 0x1d62bc558a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10d1cb)) (.fork (leaf 0xd219c32849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x85)) (.fork (leaf 0x14227c4e891) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb6565234)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x202304588a1)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12789e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1cc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc6d8623e)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13225c4a889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21d439855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x14e29451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac718cb)) (.fork (leaf 0x12622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xbf57723a)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1d239c728e3)) (.fork (leaf 0x1e22c457891) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda19416825)) (.fork (leaf 0x1622a452889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de3ac5786f)) (.fork (leaf 0x11018f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10215d) (leaf 0xce595242)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2d81f) (leaf 0x122814))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1101ef)) (.fork (leaf 0x16224447889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xde19c17827)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1111c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14227c4b81f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe619c31843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a4728a5)) (.fork (leaf 0xea1cc32855) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14624c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842e821) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61d439853) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0x1d21c434867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e821) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43d83d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb7d68236)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19631461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10613d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1da1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc7d8830e)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x123816))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021c437831) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b45582b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11a804)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19431845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3945a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1dc39867) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1be35c4f897)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d452825) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1922a444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc4581300)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822f45689d)) (.fork (leaf 0xd619431823) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2b45288d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635469853)) (.fork (leaf 0x1d21e434865) (leaf 0x12c828))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x6d05a)) (.fork (leaf 0x1822844e891) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1021fc3783f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbcd722e2)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1101f7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021e43a869) (leaf 0x115623444))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1111a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e2444788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xcbd9031e)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16228448889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544c859)) (.fork (leaf 0x1de1bc2782f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x110a1f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219431845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21dc39837) (leaf 0x134838))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1de2c4578ab) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43582d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc2d7e23c)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xce19431843) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2644b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xde1ac2784b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21a433829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5b036)) (.fork (leaf 0x1c22844f891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1021f42e83d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb9d6c236)) (leaf 0x17a2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1a433863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc53827) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x15a2744888d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2744a893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d639c728e3)) (.fork (leaf 0xee1d439863) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xda19426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xf21a433865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5)) (.fork (leaf 0x14227c4e899) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c54869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb5d64234)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045c8b1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17627c4d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1da394568a5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b42682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc658523e)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd219c32863)) (.fork (leaf 0x1da2b44682d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235469895)) (.fork (leaf 0x1d61bc35863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x20220438861) (leaf 0x126645274))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1ce324638c3)) (.fork (leaf 0xee19c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e42c839) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822c457831) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a453889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xcdd94242)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2ec5983b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023c4778b1)) (.fork (leaf 0x16224446889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646a899)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc33827) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb0d5a2b2)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0x12681c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722844c889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239462865)) (.fork (leaf 0x1ea1d432855) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c6586b)) (.fork (leaf 0x18628c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c32863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21e434867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1101e9)) (.fork (leaf 0x1021f43a83d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb8d6a236)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631c61883)) (.fork (leaf 0xde1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c63857)) (.fork (leaf 0x1da1b42682d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2744688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762cc5583b)) (.fork (leaf 0xbe15c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2644a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c428831) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1d236464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a473869)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb4d62234)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ca1d432845) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762744d893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1dc39837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e29c4782f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1da1b43584d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x10f1a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13623445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11f80e)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1b235c2c857)) (.fork (leaf 0x1da2b45282d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a432829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x103145) (leaf 0x73066)) (.fork (leaf 0x14227448821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac658ab)) (.fork (leaf 0x2022043c861) (leaf 0x125643484))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xbdd742e6)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xde19c31847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021e43a839) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1622bc54831) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x130830))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622a453889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121892)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xbe16c2781f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63dc798b3)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c437869) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b232462889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xea19431845) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2c45788f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3282d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc357f2fc)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b45282d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a432849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x6704e)) (.fork (leaf 0x1c22844e899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbbd702de)) (leaf 0x17a2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xde1a433847) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c63867)) (.fork (leaf 0x1021e43b859) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c4578ad) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3945686d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcad8e240)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021842e859) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x132834))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc5588b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10f1cb)) (.fork (leaf 0xd219c32829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7)) (.fork (leaf 0x1822844f89d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23a472869)) (.fork (leaf 0x102a03) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb6d66234)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4d81b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19626c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc758723e)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619c31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422644b889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1d439865) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xbfd782ee)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4d897) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1622bc48831) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x15a29416825)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de39c5786f)) (.fork (leaf 0x12223c46889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xced96242)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf5a13acaab0fd22dbc3f04273820204440a8426b87aa2aca133c67316aa19c212fc3d91565096641a8aa88437352c10d8d4c846708cc5584253955e091c5908334848f0ce4557424585d20b8c0a5405b956a116c231805b093a053a121caab14d21f7a120c1570f361b0c35f423f8f36290c513423d82ae1b0c38a86be84730eb41d4814e846f10a429c423191e208c211ac36906d6052a119c227119608c647a8150845f2a9c3b28b5f0ebd08b6439898712b108a61b383650295089e55888c70272232a110c35706a6052a10ec33f068a053a10ccf711f0106760ce8dac842f06746d54215833a36a2100c19d1b4d07fe0ce8da482db05b465f41fd82da32f20fdc16d197507e60b68cb883eb05b465b417182e232c20f9c171195d07b60b88cac83c305c465541db82e232a20b9c173192507560b98c9083a705cc64741d182e632320e7c173191507360058c828397063c61641c9831e30aa0e3c18f185107160c78c26838705f4605418383062fea0e0c18317f106160c28bec832b06145f5417597ba06540ba8bce837f06545e541bd953a1b52049ca9f0125013e54f804e83770fcc55941b9856621d455a41b79486189c3e341b59546023420b80f0836722cc559840b07a906c61f483d6835f0d840a541ad8dbe1d8a0d5caaf09ea06a61648330834f1da43648742834b1aa43558ac28347214455341a181ea2a8a0cfcdbf1b820b2c557419d9b4200046d14193992a1b4464b418b927224ec0a64181954a1d0c5a3874082ff300c60281778c522aa2048c63b01222aaa0b9cc8702ae32220b8cca5194e04fe55386eb155604fa0b7cc9515fe325a0b4ccc1198605a45528713154d05b6659815b196903a66398c7115f2311a05ecc5b01d23172005c00b18da316c62e80eb001606340c78c6d017a30746168c3f0016063c0be8c6d017a31bc6298c55188e30ec615819d183503ae6188af5186502f662e8c5b18262b9c60a400b833e02f40c78c2f031a30840c58c1103063004075816f02e205cc0bb816d00163dfc7be8b908017002c5cf416d82da2eb20bbc17f176d05ce0bb8bc482e305cc5ea416f82de2f92075c18117e502f60c7818d02fa060c0c28c43188a30c46198c2d183a307c6098c15181a2fec5f680eb02ea05c45e68bcf17922ef405e8bba81d72f745eb8bd901d6064a0cfc18f031a05f462b8c59188e066461f8c2d183e06766058c0315c230120cccc4718622bc46194195832a2ee40a98bba832b05c45de41938d162a8a0c7cc2302b230920c6c17d0316303a0bec18d031e05f40ba817117be2f845ec8bcd179e2f245de80bb1775063e0c28bee831b060c5fe418b831606140c08bf08317060c5ff418597ce000c5f4418397ea05545fb418182de05f45f1416f82e605bc5e9417382ee05cc5e1417782fe05dc5da417f82fe06047be8f7b171d06060058b9c82ff05b45d5417d82de05d45e8416f82e605bc5e0417382ee05cc5d9417782ee05f47bd8f79171905f60058b9a82ef05b45d4417582de05c45df416f82e605bc5d8417382e605d47bc8f77171505d60058b9882e705b45d3417182de2ebc0b881731eea3dcc5c3417380162e520b8c16d174505be0b781711eee3dd45c4417180162e5a0b7cba502db2a7c5d0400b95362e4a004c009168a002a0b5c0091686002a0b1c0091682002a0afc009167e002a0aec0091672002a003c009162e002a002c00515a6001a0adc00515a2001a0acc005159e001a001c005159a001a000c0011596000a0abc0011592000a0aac001158e000a0a9c001158a000a0a8caa1153a2afa0a7ca9f15362af20a6ca9d15422aea0a5ca9b153e2ae20a4ca930015051e547800a828b29e400541439412002a0a0c917001504f644b8006827722440034139911e001a09ac88d000d04ce4448006825f2214003412d90c6000a094c85b0015049e42c800a82431c1c003411b8e0a001a08ac703000d044e380800682231bfc003410f8dfa001a086c6f9000d041e37b8006820b192c00341038c92001a080c647000d03fe322800681e7190c00340ef8c7e001a076c63d000d0396306800681c3182c00340df8c12001a06cc607000d035e302800681ab180400340d38bfe001a068c5df000503062ed8002817b175c00140bb8baa000a05cc0070ba6001205bc0070ba20012059c0070b9e0012058c0070b9a0012057c0070b960012056c0070b920012055c0030b8e0002054c0030b8a0002053c0030b860002052c0030b820002051c0030b7e0002050c0030b7a000204fc0090b72002a04ec5b30011026e2bb8008813315d400440878ae6002203cc513001101de20f800880e70b7c002406f85b60012036c2d7000901ae166800480d30a74000406785360002032c2930001018e148800080c30a0c004405f82a6001202ec14f0009016e0a6800480b3052c0024057828e001202ac145000901360548004809302940024047813e0012021c06f000101060358000807b01a4000403b80c60012019c05d000900be02d8004805701540024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x13060b585ac87bf0f7c55943dd87ba2aca1edc3db156512fe0ac864c897b233455844bb91922ac2049c08f012512de000829e896b232c55844b38006183a22dc45b156912c60ab8116895f056c38444ad82aa01c2187c30f155912960a98028861b0c3455642e1800a0b82231c4631569117e22f8ab488bb117455a4197832e2a92251c1570d7d08361068aaa841f083c555428f800e0a3a108c21115550c5e18b8aac862b0c5455644a192ba2ad224dc7431549126639e8aa48913257c55a448182d62a3219dc33b155d0cc61988aae88ff002454b447d8f7a2aa2228c955156903c60788aa284eb055430941d38d2e2a8a0e3c6911545061600485b481d72aac3f78274816b074c05a8c7b01d231c46398c7d0d462a8c62e8c611896061461880cb186502d622881c718ba316c07581c718b6114405a8185189a30d40e283d702fe07040ca83fd037e2f1c56b8bc881d7311c62580eb030902d661880b518650bfe73382ff1cd106460c88aa48187031c061814a88f7209c313867688eb33dc3b88cf888cb10cc0a54461801216d207bc0f7154506b6553876903591166553822f020e1db40a8445591fe241c56143fd87fa2f6a0e3c1c718c90a2e1458f4488a70a2c7a14451838e319a0bfc17f180d0f5e1eb8c16889f0b94557444d95521894224444b8eba2a9a224caa90fe21f02223c9e113ca09ea220cf211e46141221ac50109da2b02212ce15068e385a211cd4b0fea3532210ce6711ee39a220fc77f03be054420ec005029d106e6c381c91b0910666ac8d5b1a96353469f8b151a6d104e4808ac288231f7c55543d595660f5457783de86270c4c5564403846a14e21e0caa914561f243e0433786960f6a181c3db164e0f52143caaf05ca103c1bd427791e623bc5614271956a0aac24e845e839b1c5438c814c839309c413b8aab10a62a8a0e1c25b049506660f881ef0295063e55386e9060506361e088f7156105f619b8aae82e7054c2f141718e461c740a6416f95521f145ae87c082db2aa452086c70f79039e55586e10fde1f8a05ec2871555002e0b7840302da05c40c18ca302e607240e1800b02fa06340c78c8318e232146188199017a30cc6398661180902f66058c1f017a30cc6188c7318e2304c60a80e70cfe2a8a05ecc2d183630ac6208c53017a31a20e1c1c3187607340748c4e8393073407481c918a631ac0058c84880705a4666416f99c2337c2018ccf02de3342201c183193e07cc0fe81d582d2332a0c1c1d50806071c635818303923152201cc81038e319462d8c5d18fe31cc57d8c70838f060c6288c4f033206160ba8c36830705d40e18c3c82eb071c2018411030606141fe8174882305fc604440387ae30621fecaa707fa2a8c5ec85f917ad0ff65eb804b17b10fee6c980071b290fde6e680051b9d0fce5578ddb15660be46ee43ed9d420ab475143eb955a0fb41f58ab51e2e27bc78c43ed954a3c5c2738f1887d73c5c1828f1885170a2c7a083651e7d0a2e1458ab487cf3d840b58f6283973da40048f6a8393070c62081cb07ae063460e41c383920f9c0bf81c287cf0f5c60d420984122aaa1f1caa914820f6636787bc87af304c0478c1487a731c463986b70d6205421e8ca410f2228b2179c2c105e60a7a1e7c5eb0e890f3636f8760878f000417583c6879329f44f489d4878f0a9414f43bb8c421f1a1dbc7c315510b6e1f983e905b619da1d9c6510bce178a1d8c8b10c3a184a1d7caa301de0e5e327865102990e4e5548a430f7d04ce77b84a31df104be099812f15620e3c5bc88cc87232ad44ad8b7312b90e3e4628ab0871b1eec5544107954e0c0c083875e870f2a9c42886e306050e166a58d4d100a2aa21c1ce671cd20b3c4848ab0870328945bc8a2c835f0d740d7421384262aaa1bfc9d516ce27721bdcaaf043a053c01f825286f3249c494814c86e31cfc552436f955e105c022833086db0db4559436594a62aa2077caa30d2203bc1acc69d02a10d4655980c9081e0f621a7ca3f123a28ba1a6cab301920f621a4c13704110cf624e849f029d0ce6224844702950cd626584d315810cce51f832a865b2ac44658b73119903be551869101de1a32188c21d06210cae4638ab08647255c55a43219dee262c77c431b84620e6c185c90512160542184c9051202242c0a8877915850c162718aac86071d6c5534123956a127c091845e84172aac098821f0415012e0258aae844b352c1128d4c85173cfc7a0828b148a2ac216bc4f505ad0bfe47d88f902a10bee4c6899315850b7e311809115610b76499893102990b6e3118ab085b333f468942d785920cf207cc0f915450b564678ab084f7296c13d42d39e56057c79642d19622092a167ce67075e39a207dc0fb154503d65518ae301e9024655983d916620f52047c08f01222a8a166ce391c9d0576757815d1d610b167a582c485972acc1af83d485130a247aa42c585123d4a159c98513062b0a156c419155d0a7638586e504810a6e3498b490d290a0e1418aaa8533193c30942978d96054214ac3d715650a4e4ec8b8513ad0a463b5876f15850a3677b84a11df10a2e79f85471e810a267a781631ea10a1e428828284fb09f4551428595461d3c3a6827c8507299c37487de85032a8c33286690d2509fe53f8a9684fb1a345aa868e84f7298c56142799666)) (q (ReplayFast.packedGroup 6 0x126a2ecc9e313d22b0a0e6c1cd13a9175e4fb818e8bab161476485d31db63bbc780418d831a053a2e9c58d0a420a2429481d5058a07f22e8c7f102a1173e09f848a8b9b0bdc178819887b72acc1ed8b290529172e6948d3e8b931fc426945c78d9211f22e2c2491612093a2e1c1d316a6071a2e0c63504e916fe34e82728b7b189c41a86728b772aac374863914da10422dac82b0b6916e655180c904da03c21b2ca5506ca2ac216dc3f10d360b6a158c1b905622ac22dbc6e109b916d638688208b6705e40bd81ae8b631c7c38d814c8b5f040c08280068b5b10b4215814a8b57188c34d86768b531b340a845a7894204ec19145a58d9a135a2d1cab10c4a136408284b48b43261c4c481508b3f2904513421395560844574821288cb10c4232459d854612da2cdc2c7096d165655680310b29166622284430295165e064840b07c1165655682af09c20c3a2a3c5430a710d961b285471569164e51f8925144d1646495892d029906e60dc8aac8b1f39d473b82cf1cb615b671e8e46868f0d1c55645318aca04dc245451f9da63bb228eced31dcd08067618e970401146e7368e808a33390c72e45179c86395a28ace1b1c61067e0cf8e048a2737bc70243fb9bde382a1f9c3fb07e514466a88d648a1f35446b5450d87d634ea285cd251a7514266928d4083eb07d4689450799aa33ba0b4c16919d1106e66a8ce887ef0fb428f8ee887db0fb41fb851d1d890fb61f68ed487ef0fdc100851b1d310fde0ff85191d0507fe0f085171cdd07860f085151cb107860f085131c8907860e085111c6507060e0841b1c3907060cf83f71c0d067e0cf81c103c207fc6db419f833e37c20e0c5030382143c6be450389fe142c6b344ff883e14246a9441f87d6141c69e43eb87d6140c69343eb83ea13fc68a41f583b607d467f41db82d2076c6754169839e05a466b4029801e00340a98045048a00a21f3c77703ae107a14cc8b70c3605543ce863505310f165458a7280a71434029407d8ada01f2028c5a100a10b4e2cf83c482eb05d4298419582ea31840ca83eb18f1073e0ba81cf07ce318a145c2d30515149e293828a8a5b0b4c296458d8a4e14b22c5cef51e0d16267798f068b0f3bd478245859de63c122c1cecb1dc116067658ede8aff3a3410b457d9cca39ea2bdce631cf515e67328e788aef398c73c45759c7239422b9ce111c4d15c67098e268adf384c714456383f637ea0cecd710339157e6b9819c8aa735246ae45519a8e35722a7cd491abd153668d8d308a8b3474699400b8016342a298cc61039d05d62988175187114c661a8c4c83973d640e541fd9eae072a0f9cf591eb907567ab8f5c816b02d467941bf816a33c2005c0b5001633d20c1c1bf19b102d629881d503fa07cc05a8183194114c60df8cdc8a5f06fc66d41cb9eb6072a144cf4d05110a2e79e828a8a5b3cec14544539e72114a294cf3708a50b4e78a82d28a4f3c4c16943fd9e220ff2290cf0f07f90f5e78583d68a3f3b441f6c51d1d81085e74f8216842b3a7410a415d9d3605741f68ea882bb057475b451d8a36147474a83ed1d4914760ae8eb28a3739fc28cce6b0a2f395428ace410a2738bc288ce190837380c1fbc19f1bd907ee6de81fa83f336ec0fc41ed9b7207b21f9cdb503c1067e0ff83f307ee36cc0cf8dc287ef0fdc6e843f387e6377a0cecd83033907466c081d0838b35fc0e243fb9af607020ffc50f03fe0fec6bc841b1b110fee1fd8d968a1f358c285cd4f0a1334e4283cd230a07344427fccfb03eb339c0edc16919a5073e63b819482d30fac0b481f503b6326463a81ce82d305a466243eb98be0f9e61a8c4882ff2f240bf4219978e05fa0e5c21903960f9c7b341cb83963dba10cc21907d60f9c7b243eb83963db2169c2d31e520fac78f42d385a63cca1fec3fd1e4e0fac78e43fd85a63cc21ebc3d71e4a0fac78d43d785a63cba10bc21707da3ab210bc15d1d75085610a83ed1d5508560ae8eb8840308041f68ea68403057475a41fb83f608040cf8dca84030fdc6ec41fb87e6379a0fcc1f903f6067c6e441fb87ee375a0fcc3f31bc907b60f681f9033e371a0fcc3f71ba907b61f98de283c307840f6819f1b8907b61fb8dd283c30fcc6f0419d833a078420d8d9083c30fec6cf41d1842e074420d8d8e83a30fec6ce41c5842a071420d8d8c838b0fec6cd41c18402070420d8d8a83830fec6cc41bf837e07ec05a8c9d03d906fe0b48cc8832b06540fc81e103a2326a0cac169198d05fe0e283d702fe07040ca81bf07f913f63698aa889f724b4363879b09450b7e16f82668613242418444139cce39a41c18412879b2a9c3b483cc89ef2acc1b1840b060505ae0b58a7d15190cde55983e9066d0f3e4ed8505155d0bce00082f2822f055c216811d022d0ece552876d079d0ec60aa83b0853f054c1d9407182aa022c038427f80020a94215829e8013002413f44f382aa0a62278c9e313e227620d3c1a7154913be63986a318e113ae1cf8b2307410e761d18ae5073913a633a8b4d0cf5138e55487c5169e1f0a07cc62502b22004483864c81eb03d407c429d926e0a7226fc75f154d13763f38aaa89b31f0455444d78f7e2aa2269c7e5155513463f08aaa800f001c42f44cb8ec22a9a1bec37d15611326000886c898b057c50544c392b22ad20b1c16314f5) (q (ReplayFast.packedGroup 6 0x2a9a07dcaa301ee2b7407d475f9ce21d7637c8e8502b91d6e4ce8ef88eb319dc5a386788c6f1db431b47579182230c1914755823605423a9cc7318e2042435f8aa28ea32ad47668ed71de2162c2c682890cfe0b1429486af8d5e14823a7ca4d090113261bc88710991146e28d82008e9b3b3c76b436586ca2aa23a5c49f0262124a3a4caa304da03da3a2c16102ca052a3a1c9f702e2274a3a0c6cf13ce0c8a39fcb6b07190be617c8aae80df01bc0a7473d955634d421187399a7e355239bc85500111cc655487ef02e90d6e1ad82a305c61922397cab514821ae220ccd5b083234d469f47299552290c312838c85370a6c551470f94ca0d3a253c4a715811b46387829e86932aac2b2834883bb352c36d8d4c83b307640ee8ac0824b04943688aa48e4f1bdc76d471f87fe168438dc137092513f6311815088a32ad427e84508e2f1e8438aca6914610ac61588aac823f047408f84c28e270ffc001814e8e13000c1dc814e86232ab417383108e0f290c23e470580060542381c87f09910c26554811f023a11f45208ab4824b049427e8ab483d30c240f48aaa8e0333dc67c81d703be053a37fc4170d0302341cc43598d360d62154caad05520c5a039c073029d126655286cf13ce1262316c6550ced17560ad81508ba72ac452181b885ab2ac416a84ba8433174c10c862c8ba72ad410c8ef10b161abc2e9444184321a042208e251c6e387c2ea45fb843217ea37ec2190ba5149e10c852687ef1a04220817f0bbe064c1fb457f8d0215fa100c4410d0208021ebc21907ad0fb60c984410d0205fc2ef83ed1dd90576340815c8a5f064c29743f38bbe0fca0f6c5df03d913fe0c9817f09fe35aa0fcc5df03f1158e2ef8562837f064c0df41838326060a05ac1930169067e0bf81930bbe067a286c19302fe143220fc19302fe107a0f0c17f0bbe064c0f041c182fe064c2ef81c11c6105a60bf819302d1140e0c9817f0a051bee0bf819309fe35920fac19302fe07d20edc19302fe076a0e7c19302fe073a074c19302fe03a21f5c19302fe0fac6a0454d801615322a2c00b0a89163610c858c85170864145452d843214b21fec21907f9148610c85208b0711042c145818882160210ac6810429085e3408e8f042d1be62208ec68def110476446f58cae19640a646f38cae19640c546f1826e12c236ac8270da91bbe0c88033032d05ce328872302e51bb60bc817b02951bae20c8d1f1a511b9e4f089e515851b8655180b10bea03ba177caa5076617ac3b682ee8db7200c3ff81508db3101c13546d590961c8441046d3915e22c40a6463f947e18fa177cb5b06e10bae17582ef02951b060b081c286070c0c55946bf98e61a8c63846bd9862195461946bb956238fc16781948d7324742d084a08d6b16440a6887112c11ace2c8868b02991abe7808f0306423b9477546ad954a179c41a84988d573bdc1ff8ef88d530d041a18ac08d4f087415e833a8d4b00dc270819a8d3338045578e231c4a1a5e2128e090d2b37a46f946939c3e38842128de90a2518a610c8ef10c52162c29685210d230a2429482c50cfd13462688b6b08210c263c98aa88287050c184468f95660bb4346c3f104f309e412f468b956a28fc344c8710645002e0c98ce3037e002a220cebd127a3afa0c9cc950882325464b868903262aa2344c1251549110655a84fd192d08662208aae82ff1a240bf85ed04311a265528aad043200e40bf45df8bbe2ab2340ce9307f23a4233fcf5f039519f60b3867589ea131a337c47519a119b627a848a87ff268c4d0815087530ffc1f0439d94ce24bc51842bf857e0ea41ce466b8592101c1d145d78bae2a9a334c14d05ba1b9c11e402d805a1292333ca690be1199655a8aa90d9a135c09084c281bf1a7406f86788cc32d2c33a45c9955618bc2e4465d8d3e1a8456145a595461a6c31781d283732ac40dc862706550b565a682d4876f0edc5a585a48c6718cc279465b880e2aba2d2caa90fde16921dbcaa90fde1b341db464d8d3e20c433d42a7854e1922325c1651549178e0a681710db2178a088c47d022213622e3caa9106a171a324c2c3096d0fe632483f9155919264888ab08c8f00c425240e581ca037c3384645954618e413e444b954e1da436f844a8a931524321c53b0a71190635386a515850f5620383d48bab38d47268e5f0ba918f631e8aaa8c7f2474514463d94ce16da31dc55b0a7118de3b481508c5b3bc42c585d30c533c04146462185de0bac300461f88ea339420d41959c8e396c73841759552135c5ac84d881d305d407481948c33387c30acdf31c11184e3648611906a06da307cef713463be2306ce67077e39a2305c5d906e118262b282c907322cdc1d2460794862aa22f1c18b0bc515a62b4855b0be1124e2478b210925181676b8eea81e30234078460399ee1dfc67c430b8ace15642f841059a4234a2075c0eb155503ce733830b1cd103b607980ed096903fe08280ff09690436269810d082103ae36e80ea8c03078c0f2814a84d309a412645ff8d8605322feccf70eee33e22fdcee5051a16147778f010ba517ce6a587ff1a9917c65158b85145117562be858f0afe3a242c082150ba917be04783988b6f2aac3f785b68bd3128c0a645e3829a1b0425145e19cbe39d22efcdaf056236c22eec9b31356137a2edc49901b2) (ReplayFast.packedGroup 6 0x105620a8184891f123c24b891b0a0a277208cc12b023212c2435cf470ace3d222a2c8631a321512434cd4508311fd62d8884b10411ed63fa8223155509ce3da847b0ce6035c13948678e4a2a9a2ffc5e70bfd219623e827309b1218e68681e91a1d1bae5558d371a861baa430cab3017e0fc414a43479c2a0d1c70b439f9ce20e7a42fc325062d0c4601a831090bb102c551485b8e4e3bba109cab5130e122202fc51107e500e62f680391549001e422800680af015c02f821287430e8457483a290b3032c23a8aa50e021d4c3b048579a96087c6a647398446347c6a68d290e71214e13680c90b891af60658aa318b61afc0ed41cf839e032e6188c330d7a032c551484f9a5634fc40a484d8df23832424c14b0117022c1cc41cf839e03a435f8c5c903f1de4203881e9087092c16881e9155629a451445bb955621442dd402b805e00ac18948418cf219dc3ac80390e2a06423e4c3e50f911bfe5218791061517561dc89050ba91a062b2868089d70b242b286fe875b0eb404184ea907f023415f483b838a35546b4439f8eba3b5a15fc399165e0e6a11cc239057e0e7c041814e906f1ba44c045b785d61652224c4490b6d1f8655886271059074609b811682bb201c0ae81930bbe05fc0ff8e86838b201c0e2419d900e153c6a2819d1ab2158c6b6857303a20b3437c85771c1a1d8c71185851c6e1f8437e43f3900e0fca419c80703a1157e403855e905f201c0ce419f900e067a0e0c807038120b65588a43065520a61a481e3155517562ea814e860b0c1455642b9857212da3d3caa90c4e1e9a260c541098118be55588510dd218bc2684749811a1d22412c5a702420542021c03d00860e62023c3a3008e0e62411c5590ace28b240fc3e906960f8240eca43115228a240dce0f0d31128e49484a28cff391c730857d0ec616142c682890cfe0b1429485211e023bbc39387971cea163c2108e52820b356420c84230209206630680f300060cf240bc4a90956053a36dc6db15511e1e67b878719f120566ab8d1f0a15204e7668ed685c312ac17047558bb61d5424d445b88b604960928aa889fb13f455848118bce0532389c6370d9e0602170c4a90e25083e47b82e080ab2aac136820f00aa0822336c66d09ea203e02b84948f9713d424b46c58392094227ec4fd0465063e2fb818e8bd32ac447887ca8147028c053870b0d8a1b8c2f4480d9486202c518417d955e0cec56e817c90171e6c3ce814c873b1e441ce44b98e6e12e44ed44e78dc62a9a182c30509ce2ad44f38aa48b571f045a385aa901302342058398900f35dc38a8d74816b02d46718cec900b38b43e68e2a90032aa4520847c8bd316442f447f395521e645218627024a209c23e47e790a21f9a3f6c92515691fa617c82948fcf032455147e58026003c2cc855b026e123a3f1c9dd16ca274a3d3caa9148620d43cd87a68fc3392c7808e5f1dde39d43cb87268fbf2acc1a584070f891f7666880f71a06338c20d47db92e63b923ecc0bf04b60b46168824c8fab12d43e8c1bb15591f1655982e50f89113622685b78222054226ecaab14ce1e442db85d109b91da67388e730842394c28b45f9954a1da4365849a809717e40258aa28f9f2a8c421869f03a51f361b18ab28f9721cc16a4103820619c23e4c3ef15811f161f483de8f871b4c264418f954e21440c7468f817e1a3a3e0c6230d3619e23dfc43d087e1de23deca3f0ded07364f381cc8aa729240b1454f8aa6153c6a58d4d1a8634dc58a8d348f272ad452083228f13004400b81af0582101c1cc46f7944e2dbc51745839546316c35e80e88b032acc1ae86d880672ad422f8197032200cc19e457f8afe160a10bc2170b0507b610b8580838b07140f641bf837e341205ac0b51a0d160e37b85828f071bdc76e41fb82ba39b474341f983f2177c0fd8dfc8efb07e46fc46f983f237da0aec15d0df1085674582148ef303343c14771859e2ac4079877d0ef2104a32ac0cb0caa2a8a39bc505155d1c5641d8aa88cbf032c32f8aa28d6b28fc35a46e1815e1dc21bcc3790f25005600a8788899302a426441438236050a35cc6b915691ace3598ab48dab194c36a45a38b462aa21a9c40715650a9e1788353054d1b460548714887322a421c466993f61cda1b9c0af0dc101964fb8aaf05921414245406380ca018c1b983a2876f0edc554464b904e20ec41a864b049908b61168ab48a0f02ac334435b88860d6a253c5f70da104ce77b8ef90266129a038c1e5019a0d8403842c788560d7416383c6856b0ac454d82b480f705dc54d807a81ef14bc28340819546020407b47bb869619aa3dcc87111a113462688aaa8f6709b455547b194ca28ba3d5c43d087e052a3d4c799144d1e9e361847c87c72aa4313883507c51e7e2f581508f2f3a2410a423f927608fa3cacaa713ee041a3b8c77115691e4e0a681710dc61e3425147898b3219223c2c925147e28ba333c8a914861e443334783819e052a3b8c5a10d9a130a3b2caa50bce1262251c6c7094505ce2fb81728e2b0294453887f09911aa6354831689e718742794481949e120231dc1e70c7510e652187910e2910de21b843902951cfe554873f08f91d063a08ab4895b033425643af829a07241368aa70bee05c408383ae8cd3029c051878d0cd11d8e2bf85808ec307d467145f98bf2)))) (q (q (ReplayFast.packedGroup 6 0x160c3ee887f18b6311c0658d2b08ce11e477b8ee50339205e06781af12b5143673e8deb155a394c6688aa5155e380430c84250fbe220c71e8e471c9a396c72f8e770afa07b43cb8727110a3b5c3ae85ed1ce2145430688910a261c0428645d59dee205c77c447782ca058442443bf877e17521b3c55908ee0d9c2cc48c9955a00dc46449619a0221fa186c30d061d1fb618284e10fda276a4afc30312bb101c557495b819a1de44abc2eb0b3525566238cd105b2032c2fe83d292a305840e84849835e2122154c33f05511ef649287bc929f091449f494b8c66146a0ffcecd1ca6397c2be8763156a391c2c78e5b0f2e3b340ff87271dee3be4307875109562526319875e86cf0d9c044408381060efc1cd450d8a1a0fca4a3c0cf05d1251616481af0c9221224a1c3e719f1022e1b3808a927f08a400a814a926f387c441468d94861e74513431d85ca1a32186c31d06190ca6559835f07a90ba655682e906510f561ea8ab285f30be4559408981120e6249ac40b01860c0a498c2d91a5524b63e483169257253c4a5832a92530d843a2492385b2142a490ce671cd218342ea491988160324181491787ae244e22982c4922337d470445d59216175247ec34b07bd23ee285805e91f3387c47bc8831c8d1a4e3c48778833b38045578e7d155a37ac3ef84251c7a0672076c693110501e6551869b01da074a030c09d00f201843e44247848e00ec1cd450d9a6a2aac6238aa318b6143435f86fb0a22108c69048eb99ee33e438081590eed06766688183016a22040e787dd10fe34bc4348d6d10661be470685450a9e20bc2b18573059a394c552819d088218344488e090e0237cc1f5883a8a1f34ac69a873d1a7e143a473cd69038901ce1d1804700e523965568035068a0c4a02ac08d00a914366238aa318b61afc28646918a421a4218bc3171559013e025804e91c70b0425b46a9955a0b9435448e1808e087246dc3450629234e30c8882862f0c5c56c83148a07140c1f9427984f22aca1ffcef707fe3be22f6ce491cb61da42f68e7085e70bcc0a5439d94860e72467c35f07e202fc1f0402d95660a5412f8235065e00b20cfc19f03821454466c4251bd1232e289851482eb2aa431280ff02e9232655683f1061d231e43989608f53290c3d448c584be02443ea48c390de0b521eccaa914a20f623dacd4b0f6a353242fc3f910be22623d9c1e90f221ecc12448c1955220d42e385a302a122f63138a43044d22d644e8b33113105fe0bf81e11ca6108428d48b394ae28ba305caa50522182a456c5eb0d3a13a2455c65d09d12296552871113ce17e222cc1ad154e05442fa845890db118c22f836510d9086606482188ff71fec56148a38d9e1cfa226caa50eda17ac1b840d79552189c402867301ae1132384cce30e122a9a450c0d70ced227e44c80910fc105b6554862702d918667008aaf155a37ac2128618913b0fe414a44a38e3a1b8c251470982d21c2244dc2310c460cb244cc3f904bd225e1fe8690912b049425848938c1a053c448ce67077239a2384c2d90cde032a349ce01155e37d4704869288ff245423f46339cce39a4306870901e5187630e8632911f0724551814d075e17dc43546b9956a02bc05986cd0d71084e55a8873042522362f484fc911721c419548898bea05423bbc7770efe05422b5c56b0ab628ba402c80515590dce1ac83730bea21ae5a981d290c7352c6aa40e186b219da06ac0d50cf2034c06c84de81ab035407084de90b32104113835881e3102c078481394862aa2403c1af04d52016274803909c7138c33b46d98f9a1b623cac22701fe05423c7c79114ce17c23b0c7c9077a12d2321c85f07bd152e2a586428d8f13d4557468784ae099412846858d0a0d6434387948d4b0354338467f94a20eda2fdc78f0c6509a612b826886532ab401884a506520c4a2f6c2cf1c790bce11482f28a5314a4162419b8d4a065c0cd85ed0b7914ee29d853f1581177e258877884331b1c559420190c621620ffc86b0cfd064e4358783043217ec40940cb90c6032c3b0415d900a218c065815c82ff20140658863100e08042ef817f032607fc740419d900a21ac0ce475190d61d42443c86b0bf5221643582188c5321ac3144441900a21ac22046fd90d61bf21fbc8630196201440383f687db201443180cb100e0fb228ac8050a2913fe065886309fd15d64028574859b2014166419f8196218c0cf450d8196218c286441f8196218c20f41e1900a218c065880703c105a606581688a07032c43185028df7032c43186fa83eb032c43181f483b7032c0ed40e9819603a216cc86305b10fae43180cb07d51536431854c8017218c0058d1b1a650a264358288858b21ac1624883900a38d2440c8631a3121fe4318d1690fb201471b44bd84ae0a3a22dc16f08b504d6072823102a204d425e487b822208ca432c22710c909ce113827290f3103c064826a90ef2aa40928a4308f91aa63e486a88ba31fbc2e84875806200a223dc627104e2ab432983590cf611ec01c84e387f20c3a063c031018e00a222dc4d909c60d9422d486d824a11f2363c40b059507064318805019638040e0469190d614b434843ff902e05641ff4451824a130c5bf84508a1f355c690850a8a0b1b1c3c941918a1e0712037caa5006e2a9408e84e1032100ee026803b00dd) (ReplayFast.packedGroup 6 0x96e559840705a2160423b412b83c61bc2075c31d15650276175864680df2aa468f8d6100b602745598aab084633440c180b5110234b469a8d431ab235b44198deb0df22ab42a2854f105e07e44bd8e53154a03ac1a583611c7a255c0378aa91a3e358402d809d156603ac5558a430f221bfc4bd8f351ca63c241db8e7d04b62a9455684e106c2255c1a58e3d1556108c6688183016a22046968d351a8635646b688331bd61be42a2854f105e07e45578e01084a0b944a38e0d0ae223240d78e23059a311c43e81cf1c961f7472f887f0afa34a439e8d69038a18644418e470b1e396c3cb821703261d740958e7084b72aac02d8e7d0f7a29f45548d61156603ac1a58e3d14861e442f88a6312f63cd47298f0904d101be55a8ecf09c201bc0918c47039e1f7443f8d290e7a35a40e28df31036383c43e856f0aea392c72f857d155a138479a8e531e122abc30c82e511ca220c4498e470b1e396c0f68e71110d01be5528aad09c2096c464806f05d504ae40c86330256124a1b3c359072e19e2134cecd15560edc554842319a2060c05a88811a3e34b469a8d431ab235b44198deb0df22ab42a2854f105e07e47728aa5155e38042128e0d154e338c2b88e2319da0b3443e82691c963bdc77c8e5f134212a4255857d11d618cc3b18d011cea21fc3cb8d2903261cf43ae8d691ce2071472d861911ed03ae5548d1f1ac2016c5598aab084633440c180b5110234b469a8d431ab235b44198deb0df22ab42a2854f105e07e479a8f0906ce2aa4313805b013a2acc5558a430f223cd455283b701d63b345578aad09c22464551840705ca1f141ea8643060606ec06688170caa255c08e885881d733440c180b50a8a220468f8d2d0a9e35844178aa91556108c69a8d431ab235b441981f91bd61be455689190b061f7443f8d290e7a35a40e28df31c1e15bc40d887d0aea3c2407543679d9e24642c187dd10fe34a439e8d69038a37cc40d8e0f10fa15bc2ba80eb955a2abc17283d519c61432063c2c911c10276554805b15561e4449e8a43144e29f42f88a6312f63b9479a8f09013a2acc5548aab0f2239f45218e53155e0d745528361069638f46b08aa91556108c6688183016a220468f8d2d1a6a350c6ac8d6d106637ac37c8aad08ce3bdc2a2854f105e07e42128aa719c615c467682cd018e2ad476683b71c0203aa04ecd6115522aac211805b1e6a3c2404e8aae84d32aac68f8aa9156a3b341db80eb9c1a388c43e8e4b1cbe15f422087631c1216146f986fd038a3c046b48eef0e7a1c9c694879710fe39d4680877119f1031e3a28aad085a13842d6877905d10276556891915462acc20382e519c60c0c1ea80cd019e16b435f8ecd12c5016e5528ab300b602745548a430c4e2abc1af863b155a079c2ac82c909da1404203866b05ca011c04580990b36228434380c70f92046410e8316813b016c0f38ab3154a111422187790b8a099404e8aa908522ad45288aad06be15643138aaf018f1de427684070cd60b9440f88b50ec20f8202dcab3154a2abc554835f0ab219ac1648aad05ca031c556862705ca2a9c203855906be0b24023866b00b60b94203897080b7166c02d8aab10a2189c172835f0ab20b242038399011e011c3358a510f8a0c0c1ef881703761f540f781610232089c1dc890b029e03ac382405b956a151c270812311ca08740a7805b062e0ee41b287d4818f2a8c06480890b2e0fbc1f282690ab20d7c164808908860d9c3a280c684d3166c4ab8269099210d40cc80990a71114e16c80050e721c0218dc8eb02fd0afe3ee8d010b0617f4301808d057e0c6c19642c585160f5c144845303e60b140e5421f8c32220c7238e5b0b1e1e5c3938769110a352c6a685f31dae087c4a445b7824a12822a3caad0a8e0fa40f781f10b6e066222ec45d1569118e76c888488bb118c57e845c90eb04944aa44c9818a21d2228c11709622ad45288871099225bc22847698c32220c723858f1cb61e5c39388851dae1d7473887690c1a22444bb8701119d21961b2854310c91ea654187a88b9b101c2e682ca81cf2d44073497b94861e3a496c4231a6d233e4be83f28b53311c6688aa318b61afc06542258b520e4210dcaad05ca086c112885d125922860b0816511421d120cac1950eb9201669b8d55102a20140ee42239a9635340ee8223043e107242ecd4b1a9a088c10f821c8a931e0c7774273880e0b9446742558cbe194c42e83028337095c12a40d78c4e209c20382e50fbe0f5418183df0cbe06ec1394061955a1384554862715660d7c20382e506521f7c3218303037603340678655044e10dc4bd80d70a92238c38a87790e8a094408e80610335246648c8ab292fb248c288497b83e207bc0cc84371141255638a873e8403311c668895505b2001410049799e021bf24bbcdeb155a2abc70084251195228611488e2900b180c16c42f7914219ca123c6270d3e20c440241c3817e070a07ac565155e1d2c551808d0816159455782c90f122124061804505ee091c07a49759c1224da044c40b011125ce7338e69076b0ed41de8ac0910f08544434971888a110c3bc82ca910f1c9c443446d88de11b424f807286cf102c1b3495782ca05840d789570e8925b673a8e470f2e396c10b875f032525a66b6883292cf2acc4b2c40b019206bc181496399a2)) (q (ReplayFast.packedGroup 6 0x2ab4172848716420d7c25b82990ef211440b8418785a2165c38a81870a462a9a0c3c45b10be089c133803906260c94181823503a211440d08ab5072e26241ac84e28137299404d81e906c9026e55387230e4a2a945548a65155a0b94241848708e611e4276850112f60f1455580010da211443438ab508ba1de427082d108b6048c22f825d0296061c35483130136087403f820c805b11cc23c8aa5091e2a9c3928aad15660b94552831507e202fc0e181ef00590c565548ab3154e1c9455682e5090e11e455286270dc20c7455183150bbe2acc18a8aa5155a2a9c23c84870e4a189c370831d1546079c39182e50caa091c31f8ab306e611e45568aa7090e1c9431386e114861c8c17289b7138a1204321845b063a2a8c0f3848708f21cdc1e58229061a074425881a1030e2ad44b582510a1a072423f46438c86299409c812d101918fe532892f101a000422887788bbf0b4442f871504ce00e418983250595123e532892f091d0d9631f8365145116ee0f481e7033216ec1f98aa286d30da4324452395462ab42708ab50da20a640b8448f869e0d945174315955a2a945598aa708f2121c24187250c4e1b8418e8aa30e461c7417284731642138456c8305156a246c247831503ce2ab41728b21019e1b9429182990d6612dc09285de862b2994406812d0272227c19283148dcb100c14c88950d651b865598aab037a2a8c1f980c9081e0c0c1b48235033212c4521887504951a3e0f78199046a19222e6cab30b9902ae05280ab0f85028e05587a30145157e559868e83f3157c0fc46d7905e07e22b1c55f0ac50a26417856283e70a240f941d5851207522bac87d0ae91b0643e8e4c8d7721f472541bf837e220205ac0b5110118d66b788328c37340c43f448f8f96123a30cc227118104d609a8ab086e70dcc559460985ca207a2fdc935156505d60ba8ab08bc7202c2f145978b2e2aca233c467156517b63cc87b2802b02cc370401180220052130c71504c1120641c8480857f0afc55944a38f1a128a2dbc61b0bf512e618284b8854f10ac15344c98bda1aea22dc165128d0fce0b284c8834307442db86f08217116c1f9403f807e042c0d045f3921e1d3a2d6c6fb07e5120648784808b37211c3c588208a8f35540c8419d833a213a1b9caad05ca151a058caa301620dca2cbc3550361160e4868ac289ff29442f441c589fe07121b2c36508b9151e1aa83e90c8509a672482690a31151673082691c8d12fe31884be89e718d4279451195460a642688871072e223a286c983056609dc486832c89a31b9427d40ef95460d6443580ee870b352c6a683850ff511de16c850888df162c4bc446785ca0d421edcab307e202fc0f387d90d82059411a83db155d065671e819488b7347c37d43d586aa1f121e2c80b10390f06172840706061604494884285d30d7c556840705ca1f14321830305d21f5432a88df05350b163938ed71dde3bac7808efd0a420b121c9c30509c212e448d8ab4863b079c42942e991aa2abc3ea82e507bd06f65558a6d0c72214437484d082df101c30441498fba21fa06bce211105016e02d8a83155a016c06b8aa90f52249449e8aa5156a13843cc8a430be224bc185823f0c4e209c37987f308b611f408881bd028a1b5c1e2816f10420f040a48a7082df1c8455340d7955a035c55a8aa900b6087c559816f0f320ba20b7caa900b62ab45598aab02de2a9a174caa9104e189c5528ab509c20d7c2ac886d08de202455186d5154d05be3c586d5057e2a8a06bcaa900b62acc06b8aaf06be13ac5538aa30f321b5206bcaa9104e189c5288aad15561e2c39f816f155e0d7c06b42bf86be246212dc18b0f51087e49e84290f5106764968d5480df15941648407128a0bc4424405b955a2a940378ab300b62ad416384e1033a07940f186010e8a1de41748aae833b2a940378ab300b62ad418e8aae827306ec1f487e082572acc1a580bb87d20f7202dc12b1a6e016c552806f15662ab455486270aca290c79a8d611a3e394c39b8f09155e0b2420382e5154e087c0f4879d0f3602ec5578e7d15662ab4134819c8177214c2e280eb04b6227c45a8279118a2a8c0e48715027221c4133880b02e20e5c05d85e5020e0e4a10fcaad155e10946688183016a15144408d1f1a5a153c6b0882f1bd6158c70085731a862a94559850109da086c6ac8d6d10661be47068e2310fa15d46718ced154e0b9420382c91cfa2aa431385651ca61f7c71e8e4b1cbe15f40ce80eb04b6227c45a8c470e2a0afc0e7880110fe106c4a98d291d9a34fc3b18d5511ce087a1c9c2db02a10c7620382c9155a159427082c708ee07444a3884884d31f7c71e419d955a2abc2128cd1030602d42a288811a5a153c4178deb0ac638042b98d43154a1404276821b1ab235b441986f91c1a388c43e85751c96397c2be80bf0192033462385830b521af43ee850b10fe144442783f31ad225dc0e286191106163c2f687970eba085c0c9821f08f23b3440b895703c60742095c05b00de2aa43138a431e6a347c784842312f61e4477285f10fa60e4c0b781250e2a2acc55685651ac22a9455782c9080e0b9412d80cd019e04ac76682c70b5a11dc13487788257338c5598aad154a02fc06480cd188e2a8c62d85830d7e1f7443f8d29033a3bdc233881712ae04aa134c6010de1) (q (ReplayFast.packedGroup 6 0xba609f84fa84a30afc55641399c1a388c2ba85770739047e5578aad023e2acc1f88aa505ca0c5c19280bf04bd047e08f8ab3124a2ab439b8aaf154e1c844ed8aa9104e189c3cc88010daa25345518139155a0b941a8411f9bd635846688183016a347c696805b124a2aa421c8c47039e03dc55581e7154a2acc42986bd0c361bac4b486f90b5234dc42788e71be6206c005854f0512383c2b785750a162a8c14c8c5b155a10847848aaf1c020b9428084ed084a00b40e18e0906d22a9c671821b1dca24dc02f86c112ee15e47248e611cea047c433817110e204e473e826903120c5c3cb8e710ef20c941a2833f0afe1d7408c81d107aa053c7668e3d02b2094208fcaad155e10946f58d6100b6249455484391556079c5528a3f1566214c2d48d3719a2311c0e780f70d7a186c42788e71be638047048937005a3b9428084ed0436338c1728d1f0e6e3c243f688e5023e05840e88ecd05d1047e492873713b62a9451f8aa915662abc55687ed08b60b9447284251bd6358402d84391556079c42985a91a6e334462381cf01ee1af430d884f11ce37cc7008e09126e00b4772850109da086c67181c306d2156c3138d1f1e12100c3bc81bb0b8a099408f892b1d9a0ba61b98e3d1cfa108455684251bd635840c180b5188e073c07b841b0c3634bc6958d45083225a437c8e011c1a388c36085451cea1e5c005854f051215c42ba85790ec62a8c62d8aa70a16017c4bb82691ce21d74128869b0c460ba2197c32f07aa03521cece090d7624dc72f896c87272aa468f842311f50dae48983d71dfa3bfc1468ecd0a390d967308e74864734dc555880508a6205218ac0b3015a13f2186c94319ed0b8677b82e11df10b2e67b877719f109463938eef0b163b5c7758f030a420a2c0f981cb12260f5c77e8eff0d56175428e86030ea605fa123c7830ea23bbc1468f010b161a420e1caad088a110c55982e50ef206f206aca510e6e189c0dd832b10e22a9c25185b702e20de41cb85f701aa041c44641bd9566101c16541bb955a06ec0c38898823f150429e86a881371b34257402d80b62a9423c8473005a2994497836503d22aa46688183016a338c6768aa5155a2acc784805b005a026c4298c5b01d2106c30d8d2f125e3cd46f58d6112f6290c69b86eb12d21be408f81bd16120f020decf0900b600b479a8aa5155a2acc04d8a4312f634dc6f58d6119a2060c05a8ce319da214c62d80e90836186c69786eb12d21be408f800b0a9e0a242128571154613b4280821b05ca39f455384210496070c38a8c470b52347c31386bf109e142c473805f1be60fec40d89370aea1b042a285791cea1e5c2bf81bd10be099c01c830d06260fa47008977067e38f4113826911d605fc1234189955a2acc1728188848f39c43ae878308c506f673e8f09155a1384766872712ee2214134839e823f37ac6b08cd1030602d40058ce319da2acc552885318b603a420d861b1a5e153c1448aad084a15c427685010436121c23c80bf0b52213c4738df3103615d408f81611bd63584668818319da2acc552885318b603a420d861b109e239c6f98e7d08422ab421281171d9a347c285805f07f624dc36085450af239d43b187970e4e221476b875d1ce225dc134411f902e2ab204dcaab0cce2aa2016caad15660b9423c8aa700b62a941b481bd0b762aa423c8ab3155a0b941b4802d0906121c55384ed0a021cdc5528a430136165c2e2811f063a09945518627048e05940b08745046a100c0aa826b113a0ab4200832b044e14ec55a887109a20eba123caad15660b9404d8aa5154e11e42438369023e0c7455183db0c4e092c38a8247155a2acc1728597154a2a9c23c848706d2047c18e8aa30b8a290c016873709c20c1455a84ff0d720d642888188848f116c42f826700720c4c1928303046a12c450f8876837b2aa45528ab3155a0b9402d802d072611e41b4845b03320dcc39b86271486091c23c8ab3155a0b941b48aa51e12016c016839308b6066452188c90c4e37ac6b08cd1030602d40058ce319da311c0e7841b0c3634bc2a7828906e638f473e84731dee121c55384ed0a02108421280c9019a1de45518c5b0b521d1408b81bd0d7e34ac68f8ab51d9a086c6a284190a1213fc6aa896911ce1be46f9857110360b3435d85790ec60e7469b850b1c02017c7048977126e392428c85451ce239d43ae87970f063b5c2c38ef11e02148414581f30396244c1eb8efd0a3e05fc2fe835905d1091e2e2885f0656089c123831d154609440b08745046a0554532826b125e28c415689d30f3604b41d7425195662a9455682e511920c74551836908b6066442f862704961c54133803906260c941654247873a2aaa0c4c139113e061e1928316823f2acc0de8aa3081e0c0c313836b0e8a1b8204dcab308f2290c55682e506d200b42438aa70e6e2a9406480bf019a1de4551874502ae12c408b81bd0c4e19540928ab5123608b404d8125156a246c1168aa3037a0c140c48323034209444c483590a21026e1b98247143e29fc53e82990612143438a811f04a221c42888685075d00b6559847308f22a9401689b31396270c04d8aad15660b9423c8aa706d216ec5598aa70e4a070c5548aa70e461c743928aad15660b9424384790c4e1b840f3831d14862a8c0c38aa308f2079c55387230e4a) (ReplayFast.packedGroup 6 0x112677e8f35112d110624a8b0509210636734860d031910e63df867486fb0fa4151837c88570bd45574419954a20d424c4415956610521b4c42705ea0da220ac2f507b5100e13686010491030e559840f01850fae55a86cf1482169a1eeca4114510b0e3678a410941091e79a82470f0608543a6862884ff0b0c13f41ab955e101c0d543db90f22aca1e5c80f09150f160ce88e6878316140eb43b79ce61d72188c7071551006e55684d50032006c18843af8d9e1e4a082cd290dd6351408243ad955220d4451439f8caa09aa020c1af0d0100f601e804104d5011e20382c9008d0e761728aac833b073c2978ced12c234ac1f5819d15510dd64b58ee486972acc3dd840706960dd41ef42f3883e0bca1c9cd370b590dce3808aa508ea2a9a1b6c26d0c021712123cee5048d0dae26a867c86d3133c33e42878032006c00e828686a328fc2c88a26868f10342ab8460865f100419d42bb867e0aea191c2cd0aed0c6e4f685f2861318943e342bb85760cea16cc60f11361aaa0e1c91f03850b164868290852f21c43a04283956a16842508213052d08ae3cc8a430325030e06183dc842b22a438742018eb63bda0ffca51037107ce2aa841483bf03dc4b0861f0c35075e72984c90b1e1d7410a82c483ab347c69481d51551064e5158b83144d063e6aa863482871fc41dd4053839e014a09cca21143a274a083ce230ae9025e38a844880c3017c2118aa880a703dc4b0402b831e2a9a008caad00c222c45538011115e16c45598aab0f42211c55782e50db22a0c32f8821104e2aa2008c01115561e44554401180c22a940838ab311522abc1b68aad05ca00445908aa70ab20afc20381bd008e0e6406680cf0ef2024c3a285990286046404b813900a622c44578a21143a094c0278171097200aa0a1c1f103de066417584b682730c94063410780c2041c09c8b3d155a3c2476688a915661f3479a8d6119c62aac0c98919017e2a8c35f896308462aa209ccdeb155a041c7668ab500c222a47298e7d156622bc3e688b11e6a358439b8cd10306338c6768aa71a6a2aac05a800b154a24645518c5b10a203a420d861b1a5e350c2a78105051225a437c86c702e204e44ae8f09017e256c14185a902ae3b9442786d311ce17dc6f984df1036383c2b78575155e10943e28e3d0d7638041788e0903e607fc2208e671cd229fc53e81431df1041e0308ab30f9a041c215842d0ef22ab409cc95f1565041e083806111522acc3e68aa5155a13844ae8303019a256c4ab811d08be11c4236811704561bba083c061115222bc3e688b11e6a1cdc3638aa91e122a9c0b88e7d15663584668818319c633b469a8aab06f22ab46f589191546316c42885f701d2175c083841b0c36257418180bf0b52213c4738df3155e38041a3813883272acc3e6895f155904e670489371ca62aac2118d3519a2060c05a8d1f1a5a350c6ac89690df2383471186c11cbe163c0058551051215cc2ba857b0f2e085c0c9875d0992145428981df05b2075c3018e3d01e604e2030caab04022a9c5528813061200b455a8aa90f220c6c0308aae86371c845418717104e1bcc2cd430984022aac3338aa885e32abc700842512e908e6178836884031b1c02d41df9a6a0e4c55541d786962aac55282d9040216a467b8cf918ba102c1d681d703be0f9c42882390ace1722141c4850506120c2f741f39c1a388c35d8e5f059a3b942bb8763027237cc473884f1cea0b643cb8cf719f2180c39381df1dde0ffc23741cb83e6072a10dc21b155107ae0f581d085e7064449681c4805b1b1c016421984322aca058c0af01610ba673882148503132410a42518efa3832121ce730429086e3138827022107f619c82f283ab14240ce41c390e21c0a0ddc1d503f9022e2ae808a83130c8c43141878e7a239a092c7730eea2b0a016c02d15662ab455782e50651047e074841a81ab388c35d402d955e2ab401681ef156607c417581e715562aa402d8aa5154e035455181c310a20da40cc87450ef20cbc32340d5955a07bc0f882eb154a070c1f9868e805b00b455740879db23bac7818521051607541b581fc805b047c5418aa51566061c1288aad05ca13b45908501023e016c7848d61005a070c77283691432287c5088087147e2ab4172836915462a9c42880d50caa03343bc874515520edc31380b1046206242ad86f103a2049426b87f10ba21c7c43989588313189c5518639147e090c269813f0ba212c443985e9061223441ea82ad050103565518aa710a22ab4172859701aa2aa2043caab1a6e021c10d80cd0ef21d143f281d11d9a39f42108aad1bd633440c180b5188e073c07b8ce30836186c69785a91a56351420c89690df2213c4738df31036109468f850b00be0fec49b86c10a8a39d43cb87270016153c2b185710aea15e43b18eef0b1628fc55186bf18b62a9c71e85e91cfa2ab42128deb19a22a94700897704d239c43ae8ed71dd63c0c290828b03aa07f448983d71dfa3bfc77c851d09520c6a043caab0ab62a8c50f84f314fe28fc50c8aa7155a0b9427685010e6e17140dd8597039209942f48aa90c4e0624196887111de23cc0b883510e2a20c412586e702c205944ec823508061fa418187c9055a021c1d782e909250d465548627147e2a8c0b6887b02220e5c0584187955a0b941ea83e9030d))))) (q (q (q (ReplayFast.packedGroup 6 0xe6429c808f01320194114816103d5019655a8ecd00ca338c55988a9155e101c55683d51c7a10947008d6103e233440c180b5047a0c7462d80e9029234bc2d48d2b10d225a46f586f91c1a388c35d800b0a9e07e427c82cd1ca6397c2be87cd1442287445888af02e2113c1ef83f90d7e311c7848a151cfa110c3a189f7018200ac3e08d37061a042c1e280ed12ee163c26485170f2e1d7410b878313ca0c844f08ed70b0e3bc47808521051606ec48983d71dfa147c28d8e69070622ec48286790d0a0a8a032cee500ce34dc10187e703ee081c2d281d300ca122c35184df086a0f9c25e40679c7a2abc55684251c02060c05a8d2f1a5621a44b48deb0df2383471186bb0016153c0fc84f9059a394c72f857d0ec61afc6238f09109e239c469858f0f2e1c9c777858b014e02cc05687c10c46242c07980c1071e019c1be89d4814f0c3408582e1014d0df64a08ef8854719a432e4295821625da139cab3155e09cc55641f183e22acc55682e5155d07c65578ab314462de445888af0f9a101c19483df073e0fe40f8423d847a2aba030c41f00c108f65568ab304e62acc17284070f9a0e7c3e68ab305ca101c5528a2316f222c445783df07f207c655488350c4e16f42ff847c81a7034c352406180c20e4a0f7c533052901fe1f683f71dfd01d603a807f06ae079425641858ac20612011c35f004503ee67b8cf900320ffc3bf8aa6809b2a8c046841701f601341cd41b192661d0a009c013001a08840d841d7887614e206bc0d71c02144a053c0ed014d018e0318ab2814f25dc0eb40a18a020612031c1f10142029c29b852b0a6a0be40f7823d116e1b4c55884070b9a0f7c0318778847b079c5558aa90a6e0be41ed81f10b6e2a8a031c06311c507c629b852b0a6a14940f482f903ce07c40f783db15562aa455184070b9a0ca41ef80cf0ef20fe400082c111c608f41588aa505462ac41be85d30c4e290c34983a3144228541c7808f120a15145518aab09ce10444288aa68a8b053455680c1045219941b3437d956222a42e9423d800208f417c80c101a22ab4430837c847b062c0a6823d09cd0df641a85bd0ce62ac40bb837c8a83275417c81a88a7b1e9430e44c59306131229dc2ed098d148e30081d102951456330867888e71a7c418847284831b8c120451181721b6a286ce67120239a2282caa513ce060227fc40705b6097a27cce01155e12dc2b988cd0df113ce1728aac83532abc20381a88667102c1ae826a854b0a941998ab489632a9c67184750961138e0828968872320941c844d9844e03fc31b44d38e12142a260cab301922a8c5538451155112fe2828ab48973097427284c0896f15bc7008e0c8837073c20d41898cb2195c1bc406d8312239a035c06b00da0e8a258cced12c1015602a8aaa895f059c06485ed15511286132826f15811016551840b0e910cc626f87d70995075617381d480872ad436681210ffa1fdc37384a0804f211442a8ac2804b2abc1648559008611142cc8027004a0cc21d3ccf719f21dec3c08ac287431aac03342bb880a0e9c1d04197880e0aea02ec9f7106d016602c805d032d019e700877d1c1a15bc34c82cd0d76397c2be87630b0a39d43cb87271dde3c04290828b0376244c1eb8efd1dd63b5c3ae8e7100ce396a151caad05ca0fa411082a30b3a1f1418f8316838b188c0e240679be6019a24cc6cf0e8d0bce68f82f2883b170c551406785e2391a013c067004e052a0efc857083a07720eac4cd0ce9071634d88f5097d06464208aac800b032c68f850b039e077c0ea8aa9032207143da81dd000a0dca24ac40707bd123e55980c915462a9c2288aa8890f24bc3d844738c4e18b208ac43b08e5043e08781150f8d0fc667c8cf71a9635343da880307cd08de3da8486845310dc0a5822902fb0a9447140238ab208da010c02100462abc173821d057a13d40be41cd891e22bc458892507e2073450d83e287e322bc55987cd05f20f8c40580d101822abc556840707e1124606481b287e30f7c1f883f90b79123e556848f154612441f14493880e2aba248c55f15660bb445787cd101619442f385bd0fa20f7c2038aae891f1f3420a8aae890f108c0ee8aab0006215c0a74485954e17d43b6822e868f09bc27c834689071c44553447f8e22110e49789f713b50bfe4928442831b0bfc001818c88f32aa4521862709b111ce26a82e70ce90d46457835088872904221447195660bd40de446f956a1b3c4f385a688db1a9c0a743af875e2ad2231c5651091118633d803980722ab2204c409030909d630b862b04e910ae1648530835710ac0d5439b85920e6a22fcab3035e17ea187c7d505620c3a21ccab1015a02cc11888a9097506fe0df8cf7016a060c6688ccf161a33e2179c2f3155107160ce81c483eb0bd421c419d83ea06721e2c1f507890b6616c8ab088a31e6422842c385862ad215dc2bb155d0f561ea8ab2862b02dc18a4443945a2dec513427f85c609fa18dc83d063508e62218238831b063473341df83be052222ecaad07d2165200ec1e70d0d006600e801906e5007e011801f06e50e6e2b2839a88b704fc265402f867600bc198433385620a8c1998ab088a72aa4367880b106a2002063c0c7155d0ae63658180818f031c164833a8507279c14142a185420ae2127c7151056093a228ca830da9) (ReplayFast.packedGroup 6 0x311c35f8169049106360c68ed683fb035434b81fc855334fc1454263855e0c62078c0f11545098602f8051021509661fc83e90655093e6fa83fa849b068c4918753061909265518c5b09de0a8a120cef7133e3be2117c4d50a7507c672984c883cb2ab42128aae836b038c0f84131893e04c20bbc0f709623342098c131091904ae0958ab282eb0b242b28417107d015e6718056822307f4071ce011c1101c60388ab281bb2a8c02281b480fb151c30a407180e22a941b44071848201c403e82f5098e1b1a03ec07102f216cc03e877905820f1c556407d8b66101c17a826a80f72ab419f82ab062501c621884330ef20bd415a80710db210bc49e8aa90f522ac2038c43100f601c437682f5005e0ad455884330ef20aa4232807d154e27dc1fc86d9080e03740e4811101c622f45544111954e1c440d640e385a2038c38a802f156204445538711090904460a882df007212940258aa9148603fc394872d0e5608ba06ec2b515622aa4313843108661de403d80710dda09240f482b515620bd436c8aa9148601f41fc82d10e2a168c15482270222054438a80e301b717ac133407d886210cc3bc82f504f101ee17a843108661de413c817705520ad455882f5086210cc3bc86d9085e24f41fc807b03d22c440f28aa90dda290c113817500fa05dc38a80db04ce04443cf407d8f52093203dc2f5086210cc3bc840704d6093c55380dd055209940e483f902ee0ad417a843108661de436c8241005e0d842d981af04b227dc1338039155a12941f7804b089605dc12c82670bd62ac4554807b1486174c03e82270f2a098c0a8847b0e520b4439a8260849f0bd4203843108661de415482b5005e09ac1fc81770ef2093c5568ab105ea1b642d98249154e212c386865313ee13fc22c8607044d0aa621884330ef2101c17a82a9035e09aa072c1510c6e17ac07286b709650ad63ef8aac8553101c551808d008a16e2120c4cd155901260e4884b049100be16484f50552109c1208049067a2acc203802e85530bd45594049810a159415a8ab3080e0b2402483a506c20aa455642b5956601c455682a9884e0b1c37681d4854724c4337819c854310bc26340f781ee186c671841a8517347c554883b0362108c69b892284e705442d088c6831b1d740c68e70848b2a8c62d86bf02d104ae20382e50255065e55782e5032d090627a8440847b115431b423b816a1baa114c41b1245047e554862714a20eb202bc05719da186c2588cd1023d014e5528ccf08ea014a103c19d1262334423a8aa680cf1534033406b801602d42a786eb00d507f671286ba83eb389436041f19c4a15d20f5ce230d81077e3be84b6839f1df470741c38df212da0dfcd570c6906c66ab88e6835706fc69740b5816a34ba005c0b50015032e06585088347032c285419d819634aa07bc1cf01ed02ce0e7852e810f02cc0434183879e15020bec19d05e505262368aae827f1d142914139848a08a2031c0631565045e3858240822b0ccc559401380262aca086c2a9155903a6171817c817b02a41a840a7916214f204cc3f50971025645381c2812702bc28840878c6e1b243a340678a9e019a03bc7cd0f522ac2035c9690dad019e27186d680cb24f4492827080c70bb41a6405781d214ba028c7b500321e1c0ef404f8fe2071201ec0b5001634bc2a74025804a2a8c15f8aac804b2abc0128ab309820e740de4025847a009401e8157156622a43e68aaf080e105423882f5019a033c3bc83df03fa0b041bb8aaf05ea101c0b385590356045427a836900d60ad401782b700a2013a012caa7007a055c55981f1143a22a445888af0f9a05c40128057154e05c40ab8ab303620be45568aaf037a03340678229156a13445544057954e05c46688183016a002c17c821918b603a40a48d2f0a9e3b947848d61155a37ac43082890b5234ac43489690df212dc55982f9155a218435f8c470432316c2ac8ce302ae39f47298aaf1c02101c02382c90cd610941ea8063037a38341ef80771c7a033406787791c460fbc16686bb0b32253c11482a11cbe14e41808ab51d9a0dcc2be80990676094c1e287630e6e13b402588d3070e163c5558d370f2e1284085872712ee3bbc26483c10a2e162c3ae8ef70c1e015c043402582722abc39b8407059213cc0de83df06762ab40128301102d015e02b894a807b22a40338f0900ca1b4c55981f1047a285451187cd155e00f41728aac807b2acc55784070ab20b241cc808f0cd6011c55581531ac239f47298219065206f41a583df073e00f462d85a900ee166404980e9012a0524169850f11ce02f411d8161154e14e449f85f710a2026403581d3021a029c1e140bd99a2060c05a8c5b01d2052469785a91a5621a4005854f0a1e18d40fc81531c7a2abc55680bd0b322aac0be82290332045c09f81a3082102f655a8ecd154e2aac2fb8851017a37ac2d281d3021a3b9434e80f30741029e482835880cf08f40b38aaf022a2ab2032c6d302a62acc11e88a90f9a15740f3806502ce0074557840708e20d1c17a83df019a0ce429c81670cd607d404c8077066901965538ab30da622a44588a1d144208f41398aad0f9a2abc20388af02e2113c1ef83ef07ca0fe41ea8303019a17dc1cb81f1063a16a462d80e90292079c2ae81531ac2334473e8b7919c6011c164866b0b32)) (q (ReplayFast.packedGroup 6 0xf5430885f114fa29fc26c81450b05050e55184c9098e2a9c0a18aab005e290c492814708a2050c5558565155a0b9c1648a430c4e059c559840706d610fc21e87bf109222d436c82d102a61f84113871510e2202c0b6831108f20e5c2df8676828f2a9441a86cf13ce1c440e6846f114a141422186ad05de05443b5876f10160eec15185f10b260514486890f028e2b0a0a1c0a70f222ab41738a43124a128c5598109028610fc3df88b50db2133c208414386d62a9441a86cf13ce06dc0a1839086d70b9c1b544cf8fc2054c438837889932ab43ef8aae898f2abc55887df1559131669b8d3f15560aa441d8aa90032180c11144c18eda17ac24c44bf8e321d920afcaad07be0c0c5598a7f14fa394c7728aad07ca0fbc1fc813308e6057c22444ab8ebe12ac31943918d160e441cb88ac87ab24940e6859e80ef2a0c413882101220e7c379807687831e5c10b83c107ce0f52232c3c308c903160628aa2859f394c16744bd86d22aca124cc4701ee1af41244497899e109c33e445995660324022841087e3116451242f395660324048418f9a6e34fc0c783f105e50016002860302f911665c08a2a87ab1e5c10b854907a910465598407100d0a2e6238459092e0a2a102cd37188e03dc62d86bd033a1042101c203040a0e6225cc71d09a112de153813e839703540e544b180be0fc408544ad8e2a0e3222cc28b08ea0fc466884588943129c0a640e795561e4453380e70c790a860b384cf0d8e0a8224bcc7318e21d4c358830c882334fc036419b8942066c56043f782ae12fc3bc82b104710f9e1468ecc87c303cc2bb8ecf156a0a340f283e684ff08841f483e0846b033c3bc823504fd0fd61648559092d0e861f488fc81bb22b40a840bb881e02ea062c0c501b90d1620382c7074104ae73e842503d60fdc723812b1c790a0614083f4806b0d1401a42cf81c60b3c2b68410880303242078090807f020401f814e85eb100412f4109884e07540bc82f5080e16cc13580e90ef1020655181090101057e0af85e0894b103c1648040893f1f3445484ea88ef28d4459422999c608a455341e1988e078201ac03504810916623824487cf03541f343738c1a0dca22fc107036a109434a438f92420f9a123c0cd019e0f4a0d1c9230cde068a0f0caa318b61afc269413b82760e3a0c6c2151dca10843af82470a923b342c4818d03c108a65528ccf08ea08a21ebce5307260d5c1eb44138caa22d21f6c4130ebd0dce4488372822b045422f43c19dae0f0423b82fd03761abc04e43d3858e04fa0d1cc470346248a126cf0107d9068e2fe81a3049a02dc1e9448d924619bc0d143cf8ebe0f3a245c75f079e1524766828d07a9121676c83c0879f3b5c1e08477079e11f67808321031911ee4f3871113b511de1d6858906423b92232c0b91dfa1192236c40b066d112673e83d682ef02cc0bb440d94d210320d5c1ab0dd510364548a2a87db0eb422442cf9ca60b3c1f642b794861e4453382b6830b10340c244338af2391c219446587fa02740dd41cb8af224dc3b185851c8e0bf41b281ca80eb01d40a7446394c219a2218cdf303ea0e4c1eb43ed8aee10c20e5c1cb0f2e0fb20f0c2fd03c109ce36789e704e5116605e883a82bf25cc0af841287530bac1d4444f9e121482225cf0107f9110e55a89270d1106367728f011e063bdc77c860f1dd612ac0c644318ec610c21fbc57906ca07b41fb41e183c2072a220c57908670d941eb43d58b120f521e7c2fd079d0fb642d83ec886317841fb442f813a06ea20fc3ad05190e9676b83a488230d5c72d8763069a0fde2c2879707eb0bf442d81cb07db3c040f043e78bc20f5e3b187970b0a216c1eac2fd1e020f3e0dd81e18a4202720aec1e11ce605720fdce7103f50f1e28e8efe87871e0c2c343c18f063bc21d6c7270b0d0e963938ef08747398473b43579cbe15ea1a6ce5f1ced002e005854e85fb3cd42c640b99e6a14b204ecf350a510036006809c810f02e404340bb81762aca171c34d15510b061718aa883ab109c0ea42b585822a8a065c2b5154502f60ce80ca814b029405e41fd83fa2aba0cec0f70339098e16685788483138413140bb85ca02ea10dca430435045655982fd022906961008241034a0d5a044c0890295089655a8a510426168411243a18592118a1c9ce5307250e7655983ef07bd0e4e2c780e31cbd07d6729857b0aee397c1678e3d0651038e07181f486c70d7c1b18592870f0d7c1b1822a87031c842cd437d86be0d8c37b43779bea0bc2049cd4d0126352a17fc79905fd07c60f8875c86af3bdc77c82010d56267c320435593e227842624351895208dc0e0434d8ffe1b241c6433588520cd21a5ca6510390a2e23b828a81af035c72342ff95060bfa154cd3705510d1e17284c103790a0e55a891b05050cd61aa85430c750cce49b81f486570d5c09f42f39a6e34fc17981be83fb09440fe40519076014414542e39a6e0b8c55543299be60442154c93105510c761fd80d6806f00dc2304319916a19da088c1cf02210b8e68f85cb05c501f6491807c861334dc69f8aab031e06fc02882f39a3e248a171c28b00a220ea16fc2e5155d0b4e2608d6085472ac407f830882d322bc51f87b880f3089c03c815080af338c553805702d20a8a160c05705690ade1c0802514610ad66718aa718b6) (q (ReplayFast.packedGroup 6 0x1594136849f018a013437b8345067a24f438d404580222aa42118c4701662a9c02980b5154a11d46678ce3083624c4434800b12d207e427c8aaf1c022ad41468ecf00423c247728d35030e094422f8d1f1246017c6fa80ed1cfa0b3a01dcaab00821594046826d008a0e6c12980fd0076015410581e908f1020e7008aaf1ac22a9c0308aa508ea311c0298ccf00222ad41468aa91d9e00847848e531dca02cc5518c5b0d7a1afc0508931098a37ac4698d37047601ac18481df1be609440718393036a0d5c67181ed021616144bb828080c3004455a828d1d9e00847848aa71dca2ab462380b300c2020c5418e7d1ac2025c5568011156a018455580831506091c163836d07e62aba04bcaaf1c0205dc21287df047601ac2b98ce3019638f44b482cd048a13146f588d304a210c2041c061155600445548ab5098e2a9c556808308a22a8c046824704da0224414821f01e9022655184f6810701845568aaf0592020c1f9804081072ab455784251c02018462380b31ac2004455a817700d615cc67181ab12d20a3476780211e122a9c77280cb048a1314128845f1c0209446f588d31be639f41674061955a004455a82c7098e2aa45218aa70f2201845418721104e11442cd8aa30cae1964379825b0da60df4411815701122aba030c01115521e445568ab509c2131c521862700c2102c0648aaf05920b941f9896709ee0cdc45a88c5085a047418585d3010609c4091837a8067053c0198003012d022616483f3011101866b080111552108c5538021098e2ad41468ecf1e12394c7728aad188e02cc5518c5b0d7e05dc05a800b155e38043ef8e3d00c200845568aaf0fbe38f417284251c0239f462380b3154605dc05a800b1ac200445548791098e290c3138f091ca63b9441a8deb051215cc1668d1f0e621cfc082873512d2099c42688b507c21954456406199a20924434896903f213e41668d1f017a20ec0fe8357089217841a68e671cd2183472d890b061a391c1bb806119c502862038aad05ca131c0538aa90f222a9c52186270e22028449c893b03160e5c2f385f7094e16f432689bd07f2243448783df0f9a28ac198876f04f502860538a430dee0df408b88af07be05341cb83f90053179c2de40119566008449284c7154e00a40088aa50e22279c0518a8303062abc02282c900821e8405280a081472abc0518029155635845538c470022014c059823b12d201ac0108aa508ea333c2638ee502ea38f4671841b0552077c16681431551028e0088aa5023e131a033c76b0ede08f2008caad00522a9c2638011155e0b2454183f300821e840528067155102863d088470b6a028c37a4067904e06241c0401195522ab455784c7004200a416483f300821f7c71e8e01084a311c0bb80b3016a358468f80670ae60b3408289691a52047c3c886271cfa0b9414380c9081628fc7848ee509ee160445a8965118a0c2c1b685d31bd6020c0c38011109a1754469814908620f2c2168ecc80af22c4346404188162aac046826d10520102014caa7154600a42288aa880532abc0148d6115461afc62d8021098e2a9c7728aad188e02cc2128e0102be2aa47008407155a0b9421280291a6e2aac6b08aa30d7e316c0108f09098e2a9c7728c470166189c671817700ae09140d5806b098a063c2b9825108be39f43ef8195048e027c36c8303116a1c5405041959ca6380471e81fd06ae2a8c35f8c5b188e3b340ca8ecd1ca638040fe835704a224944f382c31bd6234c6f983931c8e10c41e08e5b1dee183c255419599a238041288deb11a637cc1c98431078203ec14a81f082bf333c02986bd033a08ec03584c512d215cc128845f1552050e7008251154a1c447848e53155a106441a85eb1bd6234c45280f31be607d41c98e7d0fbe06541e040a186c220b41e9887112a6054c4058800805300a4554409f85ca06da014caaf0f22131c3138a3f155a1f7c172811f154a068c0148ecd048e22d436c87e10be2254c3e984d68053358462380b3154e131c01082c9155a0b942038143023e334407b80b5154a0924434896918b61af40d18d1f05161e446f58df3039e1f7c71e800b0ac6070c16681f5065228fc53f8a7d1cfa3c2477281b30aca2a9c263802105922ab417284070286128c73e8aa310a23c247298ee50f9a1b4c1cf83df0732080c2fb83e507de023c0fb80a103a6057c34e86a3013e095c14781d9005106ce2f887d308f220c41788e531c8e0e4c0d983d6836f091c163814705a1068e55684c700421f7c71e8aa7154637ac62380b3023e334407b80b500162a9412488690ac635844b481c3059a1af421284231cfa1afc62d8f091ca63b9469a81871be607d40e78d1f0346017c1fd89371c8e0e4c72d83c10ebe07c47338e690c1a242c18681c119c506ce72d83c104020fb20a3c74502ca058406684108287128c3c88aa3014e21444928a3f0b260d8c41183d1014a1b4c1cf839902e217dc04787cf03a61a8422389db090227cc13d402987fe0e3a010cab3155e2ab417681430192102c0148aa9028613d455682ed05920dbc01084c7019222d40d9840b0992189c5218791096a0c2c041837b0cda10fc4b24029955613ac046826d0b6620a4252804500520b5c183806282872aa45598143156a2abc0848aac8287050c55741458ede07343678a430c4e) (ReplayFast.packedGroup 6 0x347c18a82f7059607740e040619d9a003c51f800b115201843ef8aac80c338f42f48e7d0016003c2108d610092311c0598c5b15461afc0bb823b12d200dc668819d154e1af42628deb1be6073c03581df036a0ca42bc8763155a34dc2128ee51a3e123467184b1063a391c1b2879710b61624700897704d21d7c23e8ed701723bac0dd8465013a3bdc77c80fb07fa12a41e3823702fd01463d5836a806f2aa4005800f115228fc5568049155600dc00685e91c7a12f47848aa70842358462380b318b62a8c35f8177047625a40358e7d1a6e3b9441a8deb115a070c0ee82cd19c6032c12284c5065215e44698e4706ca1e5c10b848b0a3225dc02f8d1f09a500de55480511c7a358462380b300922a8c0bb806b047625a4005801114fa29fc5c2800f1bd6070c16688a9147e3b345538421155a2acc1728e7d1dca189c14c88350e8222b41588037139a1e9c02640379e12338c0658245098a37cc1948061155a069416c83ff006e0fe446d406188820bc472340518fbe2ab2009c9e7147e0a6441a86cf07d622b422187570b5616f40a885e70bc5003e55687df1561003655982e500260fa425b800f02ca033c018800d01220c9c1204013956603340094049801601243338aa880932ab43ef8ab0808b1e441ee401195660044554402194861e442064011955e002c02284211ac2311c05986670092333c07b806b047625a400880511bd6070c0108e3d059a2a94553847519c6106c1548df3039e03245568ab5051a3b3c77288d302563c24555802f156900866b08c470166011400586670092333c07b806b047625a400880511bd6070c20780c9155a2a9455a828d1d9e108477280211e122a9c671847508360aa46f981cf036a234c0954051955a10946b080450016199c62380b30092333c07b823b12d201ac5528d371556004455a828d1d9e10847728aa318b61af435f82071cfa37ac69f81c300a237cc0e7845f00c21f7c55640619c7a2a9c671847502160fec0e58f09021101260248aae80ab0c3c25d4049955a002c0248011008a199c4548a43156a189c01dcaab00760fcc13682e5011a0b1c1e9836102de20a43ea80c28093004455a83691e122ab421280450016199c555828d1d9e10846b08ee5188e02cc0bb823b00d625a45538deb03863804426810719c6032c12284c511a6091c0954011808a00443138aa5001622a441a86cf0636164c3c289e714c2296401a880b154e1c441d988a5093608c4148890d02d100d65528835097d0046557800b008a22a40088aab0b2607a44298aad001601144548a430022164c4928aa7084a1e1452c8a61155615ac0f48e7d1a6e189c2108d61188e02cc5518c5b0d7e05dc6f5823b00d625a40e18e01109a041c024895106d23c2401a8e3d01aa15e402a88a9154624943c28a5914c2189c18d883513ce1c4423d89f30cba23a447688dd05360a14196866309310156668820511a6391c1b28797042e063428c897711ba338c196810b121a243c1d34049955a10946b08c470166002c02288a900222a8c35f817700d6290c2c98aa71bd608ec4b481c3047e1e743c28a6114b2380442681071cfa10847728ecd00ea0124784805519a208146f98e0900c238f42f481cb0c1e0d6403b403587d20b9401a82af08ba0c5c11083df064a0c7c098407791d223b446e829b05aa21c41cb4055924a0c6c41a86cf13ce11ec35989f301a20304455404980ea3b345518aad001601144548a430b26249455382e50f3a07a411f862709aa059c02a89b90cfa33441d787bf106a1b3c43880490d660e5c1c685f7083a04041c840759d9a2ab42128d61188e02cc00580451152004455186bf02ee01ac4928a430b262a9c6f5823b12d2070c11f879d0f0a380442681071cfa189c2108ee5009a334402a82051e120dfc6f98e0900c238f40e58ef91282237425d40618fbe2ab202acaad084a358462380b300160114454801118b62a8c35f817700d6164c5538deb047625a40e181e91c02213408382e51cfa34dc55584211dca13d426a81670cfa1a1c3df8ce3056a17141258245098a09bc68f825d11a607840f585790ec612c44bb82691c920e8c174875f10b63b5c775824d1dee04cc2348341065d013636789e7094e1aca022cab1155a1f7c557404185321282010c42705ca133433a817b004100ee06482a707e60cac05d403589c20fa417282a7021a00d403a8595027d008617281d502f209fa008ca690f220fc2005cab3154e2aa4005845115462ab42058aaf05920b9400887990e42211c247807680232aac13680c50081002e5598c4701662a9c0308053016a002c0088aa9154a20d4010871108ea333c2638a430c4e2ad41468ecf1e12394c7728aad1ac22abc700842505ca101c01d8a7d14fe1f7c71e804501920a1c27b8ce3116a231420d82271262019c43489691bd607e427c884d059a03541ab84490bc214341c1892101a611342f585dd0bb2049c3384045955e008455687df1c7a10947008c4701662a9c02980b500162a9423a8ccf00222ad41468ecf1e12394c7728aa318b61af435f89311bd621a414489690ae6213416680d506ae11241a68e5b1c8e234c67183c480772abc2038aad05ca0b245548061154a20d42638083019200ec5568083050e03245578d6100c22a9426380111552290c55a80a1008a)))) (q (q (ReplayFast.packedGroup 6 0x28c0dd80ab1dfa0f9c1e3400d955a003455787de801b2acc0088ab115462aa4553800d009e29a431c8aad155e0b9442880010c4e290c3c8802506be038c20380b107be040447887d4801b2ab455782e500020044551806915522ac43138a430f222ad421480250ab20d7c0718407058e011c33581bd07be033c3bc83f90faa06642e982270772242c0068aa509c2020408c811d00650376552863705720542034cab300222a8c5538851155e2ac451f8001004a2ab41728aa90f22189c25180690c7229a42f4804f01ba0402034cab115521e440008aad155e00445518aa710a228fc01285590592038c1af8407023e01a4335839901a6023c1ac81d3009603b2080c5d102a21b743f540d381a62ac206ec5f50162191432a8397055a226401d400d906a003406e40fd814602ac0dd40fb94fa0c6a07ac655072e22d401d40ed85ca101c0d483df04a60c0401640e380022ab432a8ab305ca06f2069c873120a0b52068cdeb1222035a065caa90f32086a063c50104de0612062cf03089d02e678080b881873c0422740bd9db23baa05dced70a3d02ae7848916814b3c2417e40a39e12149a050c10706ad025e16683568123041c2bc4083833e2aba040c147156501de1f283a880d319fc554406587422aca030c3471565014e0f1895080932454231403f93ca05aa01dcab114a2222a01bc14b054a253a01ac3cb018d00c621d836a8043059c117401180020afc556400f954a2ac44f38a51002500060008aa880172ac416284d88003003c00088270f32002c55682ff15062ad45538451091e004455888a90042189c521821f0f522aac2b486f3006a1e643798ab111522aac5218569156a087c313848f08a22abc5588aad08ce00c43ea833f057a1274155820e806b2a9427087f300ca2abc559826d155a119c207874b07f200fc33b4031956609b45568467081e1d2c1fc803f0eb100465568001091e003c2368ab2801f00045518451154d00363c887ef0c2500060008aae800720d42604001955a01240068ab515522acc172800f07b610043e68ab10c4e290c0188011155a003455a8ab305ca003c2008ab100162aa4521846707b61f3431387d511de0fe411384210ba638f468f8e7d14fe29f41468ecf009234dc5558d611dca311c05988350f4e2a9c3888067006a0c54113840f019209b455a8aad10a60fcc1b684e103d2000403485c70c3221b409a80030bd6034c19e84b306ce020201ac053047601ac6948deb12d234fc0e182cd002626d44f18f09070a20ec6f983290882391c18e805f045100c601d8aa480272ac431381a7089a08ca007cc471ac2012469b800d156a3b3c73e80311c7a02cc0bb806b047625a40098deb03860b340058421001e3c2468f8d291a7e0a3477281e11c0206c40fe88d3086500c63ef8aac80272ab43ef8ab0801f2ab40068ab515660422006c00b155a2acc172800d08ce0f6c20083f90f9a2ac451f85e9062a004c552800f154d004e5598aad001a0124555885307e6078c4b2400d95522a8c0188013001a19440058035006d00c6554800b0026018471e8aa7084235840248c470166316c55186bf02ee08ec4b4806b001a19440088e7d14fe29f469b8ee500ea37ac6688ce303861af410282cd1be60ca42bc80311d9a12f47848d1f091a12c418e8e4706ca1e5c10b848b12ee1462018c00b002610840308e3d1ac2311c059804918b62a8c35f817700d608ec4b48deb03860b34553801114fa29fc006865100ea334410283290af237cc35e8ce3115228fc2f48e7d1a6e3b943b18d1f091a12c418e8e4706ca1e5c04180111cfa002c009842100c238f46b08c470166012462d8aa30d7e05dc035823b12d237ac0e182cd154e2aac53e8a7f155a2acc172800d0ca201d46688205065215e43b18ee51be634dc67186bd1a3e1234258831d1c8e0d943cb885b0b12195403b8b85139a059c26a836b05a210f438a825704ba00c42e2826f02663c0405c81bb013a0ff477e8eeb1dae1d7c4bb851881073c2422083cf1dee3be407d83510a3101de55982e507ca0bd2018c627147e22a455681e90c0220740b68031072e015446b80aa80eb22a451f85e913ce1c4441a807510e21f8416a866300ce126203ac62708a501863ef8aac806f2a944f388a9147e17a431388350d9e120c20c849b0bb6198c3f084fd10e2202c0874013955a1f7c558400d80162acc55682e5001a100423383f907b61f345588a3f062a17a40098ab3155a00340248aab10a60fcc0f1896480272a94553800f8e2218dc28286cf1551003673e80491a6e35840058ee5188e02cc5518c5b0d7e05dc11d806b12d2003c2108aa7001a2a9466784750d7a067426281df006a38f41668ce3021637d40888579006e004c5598109155900de78480ed1c8e0d941e0875f12ee146201ac7df1559004e551800d154e002c0078011170a2aa4552871113ce28fc01a88350d9e0b0c1f5801308861d5424d880b038a1fe40a2400d954e003c01b8cd100c22aa46b08049188e02cc62d8aa30d7e05dc11d896900d6067435e84c503be2ab4555800d1c7a0b3400584211bd60ca42bc88d31c8e01d4671406180c22aa203ac00b155a0124555800d1bd6189c4548a3f0bd238f425e8f0908422acc1728e7d1a6e35847728c4706ca1e5c10b848b0a32027c1238715116a) (q (ReplayFast.packedGroup 6 0x2ac43138a51094600ec0b8814d006617dc03c4011956a10dc09c80e902c200441ac8a43044d011e5558a670c5d00de061828c8047008c55940338d3a17d428a80d90ecd00be5588075046220d4388800113ee189c1ac815109d218c40e280f90bce0a6c3fc89150bb20a440c087b70d861eb416a85c105ba053409689d8800f2ac452885e9000d00b61e68b490359008e17284948023101c55682e509c20d7c0de83df0ef20fe408e8190801f003c011801100272ab45588ab3155e0b945218025009220d4388862706be06f420383df07f21f54009847311de23cc2ec4023801e2a94008c049155e2ac45598407155a0b941af8a43004a000449781e70c4e06f41ef80cd019e091c1fc87d50b3200dc55a847311de23cc0b080690dce260c0d0400f955a003c32a8ab306be0c0c2038aae801f2ac43138001155a00945218011143e2acc1af800f106a01d455782c905ca101c04581bd07be033c1fc82db0b321d6414188650c75003e5598aad155e0b94203800e80232ac4000892f13ee0adc008847b0fc62ad4557835315660be441a8ab114860094313835f155e156c0f38aad037a011c1ef823504ca0fe409b82110eb2089c171835880232abc0088aaf15660d4c0074011955a0b94559400f86be156c33582c90116008c5528ab1148600940f38627155a06f41ef80cf07f21f542cc85d3006e0ef402d813702c204641fa868700e61f2426d88e4801b02ec77e4007954a1c445588aa3106a1b3c0168419001e1414318869b038a243c486866302521dbc07c8033053500065548ab3000e00040068aab0ab6079c1af81d700222a9421d8aad155e13d4017847108562ad440b82b113ce249422b83ae8023001c0008aad00622aba003cab300de00040068aab154e004439080070e222a945568091155d008e2808022808f2acc1af855b155e0b2417284070cd6031c00e804680df2aa45598aa700221c843888aa5001a2aac392800103ce1a1c003835f1562290c31387230e3a1b4c2ad8aad155e0b2417284070cd6031c00e804787be0e741da87d4806b05f4671402384de07ca00ecaaf09da0d0c19d4011801a311c0088aa30d7e316c0bb80b3154e2aa42288d6100d602d4375896900022aac0f380071ca6156c69b8aad155e380427c842505922acc1af82e5080e031c671808b004600040038aaf059200345558ab3080e022c2ad835f0cd62ab41728aa71552004455184511482021c0488ab10c4e00941ef81bd073a0f941fc87d5019e06e41de859900de00d40b0801c80472ad4767828d0852008c16383350e96152c01a8d1f0a7e2ac471e84ed0b96134c0d881fd012e011c12380530e8a01dc0cd4047988e02cc0088aa30d7e316c0bb80b5001a1bac4b48d370b96134c0d881fd000e394c5538aab1dca2a94667804708ea098472d8deb11960d3428b81ed0486161442d80c301fa3bf430281fb02ba024c31940918592101c045855b06be19ac1ad8099057618241d58745088a14c400ec01d0869021e5548a41155e2acc2038aad05ca00041af80e3154e00445518aa5083220d43ef83df0bd6229416d8ab107f205443138025044d01a65208ac30dce20e40b54007800200345558ab3000e2ad45568aaf05ca01a40298235037901a60068c4700222a8c35f8c5b02ee02cc5538aa908a2358403580b50dd625a427c8ab300022aac0038ab5066a2ac42108e3d155a2abc2128e01051a3b3c69b8ee5154a333c23a81db1bd60aa4194861504c623e41b280a303da0ba42c2885b018603f477e86051cfa1d7a027c1c910961712019c915158500b655289e70e221c4a003caaf15662aa4553800100222a8c0278ab1004a01a400380b11d99001e55780e31cfa2ab45578425188e02cc0088aa30d7e316c0bb80b5001a1bac5538aa908a235844b48e01009e37ac4268ab1084201ac27c8e3d01aa02443b1802d000e290400080250bd20b2c0348d371dca01d466882050c2a23e41b2879710b61624051875f0066181406280fd1dfa0b843da8ce31a3e05fa03ac835115900b60088aa3154e2aa40278001156200940348627156629040248299155a0b940068aab0ab623d418a8439010e1f5448782b110e2194432a839700ea0c5c016817103de226427d831f0b9d021e0008ab1004a003455581e7155a0b940088aa302b218c434d88f508720a6c3ea82b1055a08e418b83df04be1de410e85330155001e5548aaf009e29040008ab1004a17a40088aa3154e01a4492804905322acc0a886cd0162021c391871d02e21acc43889e513c20b5426188f304ee046c090865d1062001a043caad155e2a9c554804f156200040128a410bd22acc17282cb02a21aac0de8ee51cfa2ab45578425188e02cc0088aa30d7e316c0bb80b5001a1bac5538aa908a235844b48e01009e37ac4268ab1084201ac27c8e3d01aa024476687630b0a0004012806915660a6469b80bd0d9a24944f38835010e1a2c1fb8810817b3344102861511f20d943cb885b018603f477e860501461d7a058caad155e00340008aab05ca014c11a81bc8157058408c40a38a3225dc671810a80d329042f48ab100922a944f38711106a1b3c07d8003093617e406e800f0ed61dbc1ac863101f2160a027c7df1559011e0068d371556004455186bf18b6311c5528ccf04c20342019c0bd018a) (ReplayFast.packedGroup 6 0x2141cd400980222acc5558aa51562003c521800113ee2ab400a885514be002403c82ad0f9a0c0c1234015802a00a432a8ab3155a22d41728aae802b00a432a80151d9e2a94556801109c239f45598d61188e334407b80b3047625a40358d3715562ac40078a43000224bc3138e3d155e0b9420385810db2231413c8081073e174c11383ef05a21c5412b82671a3e338c01c85cb08360c4c03d8deb00da0d0c42e88eb03860ca4491805f049e035c01d834b0466235446f81e90bda17d4027827c807738f45588e5300b6025c72d8763069a1e5c01b875f1cce25cc1c4826f081100a65528029155a00445598aab155e0b9436c8246805300445598aab154a2ab401487d1155e0b9413c8246806f0e9420f80a5037600dc04e4029955a2ac43138a43002e1c54552801115662aac557809e803b2ab4123805305d622d200bc22701c100565598ab10002189c55684b9002a194432a83970da600ec3e88aaf05ca09e200ac01115662aac5528aad002a2abc17286d9048d005600a8001001e12e45528aad00222acc5558ab1148624bc0aa80a911621a3414c879d14fa0ec42f88275011e159c52b8aaf05ca1e243a28029002e22d412340179562189c1138889008d00560088ab315562a945568aaf05ca005445a8aab155a2a94123401595662ab4024806f07e6005c4b340119ac2311c66880f7016601ac11d8969001e2ac40008ab5002237ac0e188a91ca61f341908ecd1cfa2a94521892f0d7e38f45568919040a0ca404b8763003a005445c8e690bc21e5c1d680a50376027406183a50ebe396c5578deb155a109447c8e010c29007600887cd155a00743e88023155d00760078ab100022ad425c80110da6194445888af148624bc313801d107200fa00ec01d14fe297c516874301820d9c33987af045900765588011001e2abc55684251d9a39f44548e531c7a35846238cd101ee02cc035823b12d2000455a84b90da637ac0e186bf154a1f3448c82050652025c3b183210c4e00742f08797075a02940dd809d01860e943af8e5b11f2380430a401d8bee194407987710d3a037c2f284b280232ac4000800f125e290c03c801d00221b7c55a89890d7227943138043065a016400a82b1060a056c5598aab13ee2ab455782e5080e01a453288d9130101a655288e5155a016c1cd80850291010e55a800114861ae44f28989125e005436f890d117e010c0398a570aa50166484890100e500765578aad15660b945588ab50c4e000425c83970076195445a40118002003c5588a43002235846238cd101ee02cc035823b12d22ad46f581c306423b3473e8ab315562a9435f8e3d155a01a41ae8b3306c21d1403787d1003a00446b08c4719a203dc059806b047625a455a8deb0386000400784b906423b3473e8aa51562290c35f8e3d155a17d42fb80f3029a2abc7008871084a119c42682d5040a0354118861504c6394c47c87630bc2396c3cb875f010d00765578e01084a0b94233884d1132081406a80cf0ef2185430088f90d0e01dc72980971cb61d8c1a68797075a02940dd809d01860e943af8565018e0b2409b801d1cce18cc4b9838b09ca097402c820c810f0eb41d280a5018610ba03cc92f14fe297c51740778bd20e5407781c9069101be00084b91562189c01d8049029a03240a9836c80d3004455a8aad123201243e88023155d012600084b91562290c4fb8627065a00ec113836702e205341ac85f70bca030433b815100f20a4c41c883110aa278422a4011956a2acc5558ab1001e290c000892f0d1a0a64327879d14fe29f41d885f1011e295c00886df0d7226244f0865d00e62434037865b155e0e6a008c001001e2ac4521879d0be2295c32783b104ea0a64729892f0d1a29f453f8ab3015235846238cd101ee02cc035823b12d22ad46f581c309720c847668e7d1a6e2aac55286bf1c7a079402487251366084c11282cb0bea00441ae8029008e316c1028329012e1d8c0348e5b11f2093c0858ce280232aac0088aae80e72ad40928043013501be5588627065a19dc48088310dcd01a6766834d0f2e0eb405281bb013a030c42d83a506ea1d7c24488bf1cd101265588a430f3a193c1d8808f04ea0a645598155156a2aac6688aa50d7e3584024835d16661d14014820500d217d40a88aaf01a60e6a034cecd1cfa003c14c8e531c7a358462380f7016601ac11d8969156a37ac0e18329012e1d8c62d864f0f3a09d40f280011562290c2f88a57125e1a3453e8a7f156602a425c83211a6e2aac35f89f7008e24341d38ce30216093c47c8e5b069a1e5c1d680a503760274061885b074a1f6c3af8771099501265558011155d011e558862700020cb4113835902a20d9c33b80d901be1c54418835505a22b0c06781410c021b140e340298c4e2ab4136885301921a0c1b686210c960c62008cab10c9e1e741d8808f1566290c3138aad00461f540b7400f801e0044558802500022acc023835f1556012407385b715660d7c000850715622ab403a815100520534557886f00460fe43f0404995662ab432a8303080e2aba014caad00521f440118aae802300440128ab08023003c00880e7000100465568ab306be004432a8493060500460078ab306be2ab415f8aa515562ac43138aaf05ca101c011826b07f2033406780110b6e214400086e913ee))) (q (ReplayFast.packedGroup 6 0x1e5c10b8ab1154a2aa421284b1122223e472d800f00020c841e18893002224745548aaf155a1f7c5588a431c7a338c5538ab3080e39f468f8aa30d7e316c00482e7084a38047298c471bd625dc28b851b090a02e44da81bb06d213d40a48213013a3b340cb87b511d6112c76c807e80472ad4084401795522ac43138a43155a002455782e71ac20b4c0658653104e1b6445a801680332acc5568aaf001200ec01b80191ca638046238ce318b634dc55186bf154e334400281771a3e172c05980b5020a134c0df8aaf155a004455487df1c7a07f42128aa500020024559892f1562008c6b084b1122223e472d834d007a07e427c80971cfa1e5c10b800f064200d40198633012637ac013403b956a042201bcaaf155a00245598893006a2ad408440359ca638046238ce318b634dc55186bf154e334400281771a3e172c05980b5020a134c0df8aaf155a004455487df1c7a07f42128aa500020024559892f1562008c6b084b1122223e472d834d007a07e427c80971cfa1e5c10b800f064200cc28d89770a2d00ce1e18485017206ec04e8369001b112c766800c805f2ac431380f48047004402b802280072ac455a8a3f106a1b3c00185ed054500ae0048001155a0bb425784910325008e00083870022000455682550456209c3cc88af0fe9003e68f800f155100862f5802a801f1d7c1b9800e80232ab415f8aa300022a9c55489f7004220d4388802d155e1f7c558862714860042010c00900422ad45568ab305da2a94150402180122abc2388655155a008c1fc87df057e00845588001154616ac55389f70e2200b45548a3f0002247403a827280071b3c00089e70e22000c3974021955a2acc0048aa5155e11c406680cf06720084363402b8d3a19ea004c009155100a62f0834d1cce39a43068e5b12160c3403e88f8804f38f45588c471546316c35f817e804b2ac447888c280472acc1af8022801300240128ab3154e1144551840b00022ab454182df01920194558822b011100960048aad00c22aba004c009155a1f7c5574015849e035a004c009154d00465598407155a0b94558835f004a008c1cf83f9002d003e729875f076e399c73488910a2e241411b808280132ac400a8a43000200245518aad15660324007878f09ed003e0048aa31566032455684f700122a8c00787d1155a119c557400f9562189c00a8a43044e12d43f0800100f20024007802b15662a8c0648aab04da03c40258405011a20d438889f7004e29f4033802903d2214c0178ab10c4e290c11384b5106a00041e680e5015a03fc0088728805f0a4c1b8849b025a17fa014c00100f200a42f8402780f224bc38889f708fe28bc51389e90ace07a4033802680572acc55180c9155609b4078804b011a2ac45218001125e1c444fb8627155a22c4346879d00f229f42f8856714ae00a448688b505221884013402995662a8c55680010ace29f40648aab04da03c4025808d0e2227dc55884b5044e019c01381e30c4211645574027955609b4104845a803b1b3c282401580122a8c15f8aac802320d4364873302060542007caa5001e2abc5598aad00122a8c1f98ab100020b940648a430db21e3c555858106d9003e0048aa3057e2ab2004c00113ee0024388802d155e00240078aad00221f4455982e5002a1f3420383de802b2ac40078a43001200045578011002a38043c78aad15660b942128deb1c7a358462380b302ee08ec03589690ae6213406a801d0caa22d200ecab11c7a01d40798263156201d40008a430f1e2aac03c8011121e243441a8711125e189c01385f7053e179c274864d0d360d6417d828300522acc3e88aad05ca09e4066801c8053182c52b84771206058c51489b10f5a1ab2013cab100222acc3e88aad05ca09e4066807501e6119c62d8a4300020a74700878f155639f42128deb08ea24bc35f8e3d188e05340138029016e21bc16a88f11ca617843cb821704e63b3c01b875f1cb623e430a8035199e0072014cab1000224bc521829d029a009c03a80f300221f44556846718b61c4441a8e010f1e2aac03c8e7d121e24342128deb08ea1afc71e8c4706b200a455884e915662ab401182e504f2033c0d7835d0c021cec39a80810d660742014cccf005e00d472986150bc223e43cb8e5b042e1d7c01b8ecf13ce1b3c35a85050ed60aca013c29715690056000800f1562290c3c78aad155e00240088e7d0fa210946f58475125e38f46b08c4701660a64327879d1ca601d413a846701e60a0c0bb823b00d625a467181c3048a0c8c15483290bc21e5c10b8e010c2a23e472d875f006e09cc767401180020a7441a87111562290c497862704ce17ac2f386d300f2089c3f084b5002e05441cb88ff120e04b41e484f100ce2b0c01385ae80132ac40078a43000227dc3138aad154a0024374878f10a2029c45787cd156605c455782e5080e008c36c839f07f200cc008801509ba091a00aca67125e04bc02e813d027500460b8800113ee2ad41bc802a801300445598aab154a00245578aad05ca22d41234009954a2aac5598011155a002455782e50db2091a004caa51562189c5218aab00122acc00086df002224bc4fb8aad096a2abc00a8a6511b2260404f8113024212b200ac407155a0b945588627148612d42e980af02b62a94270805b032e2ac447283bf029e) (q (ReplayFast.packedGroup 5 0x2ac4528800f0d72125a007c00300022ac404a8a510c4e0a6445484b9029a05cc01c85e5001b08c402a400b955e2ac40018001042a001655680090061000e5578003000a0024556841705ce0bca001c00315522ac40008a6714861e440028aad00122abc173801100022acc248892f1451000e5558009000601c455740038002000c0088a6715662ac455a891d155e0014556800905ce12440228aa880072a9c558800300122acc5578005082a16cc1ae80c91556004455a8a3f155a0fcc0158a830805000e552800915662abc00284150b66105c556806307f20b9c24880c900062aa2002cab315522ab45578009000a1e443ef800b00022aa4008879114ce2abc5598aad00120b9c3ef892f1562290c51486d9019e0334028400b95622a941f18ab5021100166718245154e39f45598c470166316c55186bf02ee02d468f8105155200f45568009155e0b9c2128e011ca600045558d370b96134c0df81f909f200140ad88570a8e00346678cd109aa20d43ef8ab11c7a005c313801d03fa025c02f8deb12ee03cc01480150a2e146c3cb8e5b076e085c0058ef708d619f2006c00f1a6e338c555800510ae007c006400f956a2acc5568aaf00120422006c0010642394c7008c4718b62a8c35f81771a3e172c05980b5020a134c0df854704a200f40fc84f9155a2abc212850312220ccc0508e7d15661f7c5588e3d002e23e40418e5b0a2e0d340078243042e002c6f5817e80170f0c0048ab3155e00445568485017206ec04e8109001900165538ab3155a2abc0048005001600645518aa9155e2ab43ef8ab10c4e20d41ec879d00022acc0048aaf155a1f7c558829d139a04240264019956a0422005caa3156600140048aa7155e2ab43ef8e531c0238f46238c5b0d7e05dc68f8d370b9602cc05a810519c6091426981bf002e0b040fe84251bd6185447c8e5b069a00f40fc84f9012e39f43cb821700462a8c5548aaf155a00443ef8ab10c4e290c5598009002e000414e883515560b9c48e86cf039a0c6c1c6834f08ee00bc52f80750016009c00d8018804f00041908aaf155a1f7c71e8009156639f40088e531126088c3af805f12ee145c28d80330031008e55a8108803b2ab40048aaf05ce17ac456841304cd006e556800905ce135400d88e50562096200cc711003900165598aad155e00240118aad155e2a9455187df1566005c0028aa9155e2ab43ef8ab10012135455982e7003623941fc81ff0db2033c0668050800b38046238ce318b634dc55186bf154e334400281771a3e172c05980b5020a134c0df8aaf155a00643ef8e3d03fa394c44985e1007a07e427c80971cfa) (ReplayFast.packedGroup 3 0x45578ab3017e03ac5564001955e00043ef8aac80032aa40028007156200245568ab3019200040bd8179022900060018001125e17b41a5400795662ab400482ed043200160048ab300062ac400288a91552290c551800114ca2ab40038ab5099a2abc1738aa70c4e27dc2f884870f36273c4e6800f106a0104016802500160d64209800c801f002455682e7154a125a002caa71552000c551800500262a92006cab100060084230800c8017000c06d8232800b2abc002400780062ac4554800b154e22a4003400b80122abc553800b15462aa44da89cd00022ab400482e709aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080004005000000000002000000004000080008000000810400000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080004005000000000002000000004000080008000000810400000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080004005000000000002000000004000080008000000810400000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [46, 52, 59, 87, 103, 122, 157, 204, 206, 218, 235, 243] 0x8080004005000000000002000000004000080008000000810400000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 23 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j5.mp hpred)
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be3446788f)) (.fork (leaf 0xd219c32849) (leaf 0x128820))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19a2744888d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d439865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee15c1b817)) (.fork (leaf 0x1622bc4782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62744d893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10aa13) (leaf 0xcb58f240)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45588b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2644a893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xbc5712e0)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e440879)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63dc79873)) (.fork (leaf 0x1be2844f81f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x12581a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c234467891)) (.fork (leaf 0xda1ac3184b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a224447889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb355f2bc)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63746d89b)) (.fork (leaf 0xee1cc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622bc568a9) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd2d9e33a)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x14620c11803)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13225c4a889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc3d802fe)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19224444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f636c5d89b)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xdfdb836e)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b23544c859)) (.fork (leaf 0x1ea1d432855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xda19416825)) (.fork (leaf 0x17e2bc4782f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd619431843) (leaf 0xcf597242)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c69853)) (.fork (leaf 0xe21bc3582f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2b45582d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce31c53867)) (.fork (leaf 0x16a2744a815) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc05792f0)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23746d89d)) (.fork (leaf 0x12622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722d459895) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145e84286))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdcdb2362)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc78881)) (.fork (leaf 0x1722a452889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11b806)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x106a0b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c457891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd219431825) (leaf 0xd65a5348)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b22844c889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc758730c)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15623c45883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17a2ec5a8b3)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844e891) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe2dbe24e)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21e434867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19a2b44680d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1b235c6a8d3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1cc32855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d81b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xcd593242)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1942682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5d03a)) (.fork (leaf 0x1762bc5588b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16a2744c895) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11d80a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x2022043e879) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc71873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xdbdb035e)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a233464851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1622a453889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239462865)) (.fork (leaf 0x16228448889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb5563234)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x132834))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbe15c27847)) (.fork (leaf 0x1622bc56831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2844e895) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xd4da2246)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa212423809) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644a889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11f88e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0x11e23445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1de39c578a7)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe0dba372)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21a432829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ce39471863)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x138840))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb155b2b4)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc33857) (leaf 0x131832))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xee19c1b827)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3345686d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd159b244)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3544a855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2b45288d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11e88c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18624c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1be35c4f897)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e891) (leaf 0x144858))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xdedb624c)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5)) (.fork (leaf 0x1d22e454889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16626c49883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xb956b236)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f636c6589b)) (.fork (leaf 0x1021e42c839) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac32863)) (.fork (leaf 0x1622b454831) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xd85a9248)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61dc39863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c54869)) (.fork (leaf 0x17627c4e89b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x120890)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744688b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da394668c5)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14e29451883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe3dc024e)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21a433865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba36c668cb)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2bc5588f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d88b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x121812)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5a034)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbd5732e4)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021fc3783f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17e27c4b88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xdb5af24a)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12a824))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1131a7) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16224446889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb4561234)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1dc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1622bc56891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ba2744d895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x123896)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x109147) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644b889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc4d82302)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19226444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da394568a5)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844f891) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xe05b9370)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21e434865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2b452825) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee3cc738e3)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21dc39857) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x122894)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1bc35867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2b45582d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2644b893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc157b2f4)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18622c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba3544e895)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x146685286))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdd5b3364)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43584d) (leaf 0x12b826))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc60881)) (.fork (leaf 0x1722c454889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13625c49883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb8569236)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e43a859) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1b23542c855)) (.fork (leaf 0x1e22c457831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x124898)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61d439853) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2744d893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc8589310)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1f63cc5d8b3)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e821) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe35bf24e)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 6 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a433829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023846f8a1)) (.fork (leaf 0x15e27c4888f) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235464859)) (.fork (leaf 0xf21d432855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1422741081d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xce595242)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x72064)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbf57723a)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2022043c841) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63cc59873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x145683286))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdc5b1360)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a233448851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ca31452865)) (.fork (leaf 0x1a22c448889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb6565234)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc54831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x114a27)) (.fork (leaf 0x13a2544681d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x103163) (leaf 0xd5da4246)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3646b857)) (.fork (leaf 0x1021c434831) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc6d8623e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15623445883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17a2ec568ab)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422744c821) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x12789e)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e2344678c9)) (.fork (leaf 0x104169) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb255d2b8)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfe1dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd1d9c336)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11620c05803)) (.fork (leaf 0x1da2b45282d) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc357f23c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ba36c4e89b)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f89d) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xdf5b736c)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469853)) (.fork (leaf 0xda1ac3282d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13a2644a893) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xba56d236)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x104a07) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac33863)) (.fork (leaf 0x1e22c456891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14227c4d897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xd95ab248)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1de2fc588af) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x13e2744d81b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xca58d240)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1662ac51883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xe45c124e)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219c32829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x130830))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239464869)) (.fork (leaf 0x1762744d88b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xcbd9031e)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5602c)) (.fork (leaf 0x1762b4558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xbcd722e2)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021fc3785f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d459893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12589a)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234467891)) (.fork (leaf 0xde1ac3184b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e639c718a3)) (.fork (leaf 0x14224446889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11a804)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63746d85b)) (.fork (leaf 0xee1cc2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x20230440841)) (.fork (leaf 0x1822c4578ad) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de39c678af)) (.fork (leaf 0x17a2744d895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x123816)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x104147) (leaf 0x18620c21803)) (.fork (leaf 0x1da2b44682d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc4581300)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1c23746689d)) (.fork (leaf 0x15226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x17a2d4568a5)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f899) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xe05b924c)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a432829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1d239c728e3)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x122814)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3382f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b45588d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc0d7a2f2)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2d44e895)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e634c59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdd5b324a)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b435865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023fc70881)) (.fork (leaf 0x1d22a452889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13625449883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb7d68236)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021e43a869) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1622bc48831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea19431825) (leaf 0x124818)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61d439863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc7d8830e)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15626c45883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227448821) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe2dbe37a)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a433849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023846f8dd)) (.fork (leaf 0x15e2444788b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba36c6a8d3)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a859)) (.fork (leaf 0x1ea1d439855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xcdd94242)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b42682d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x6a054)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1aa2744c895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11d88a)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2022043e861) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62d459893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdc5b124a)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e234466891)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1722a453889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239452865)) (.fork (leaf 0x1a228448889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be36c6985b)) (.fork (leaf 0xee19c2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xee19c2b847)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ba2844e895) (leaf 0x141852))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xd55a3246)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c437831) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x19222424809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xc658523e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746689d)) (.fork (leaf 0x13623445883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1622bc568ab)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x14585a))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x12781e)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb1d5c2b6)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc2b837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd1d9c244)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1de1bc35867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2944682d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x18628c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x14227c4e89b)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f89d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdf5b724c)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3284d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x85)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x1822c456891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xd8daa248)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61cc31853) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2c45788f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xc9d8c240)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2744688b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3946a8c5)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe3dc037e)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21c434867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1be36c678cb)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2fc578ab) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x121892)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5b036)) (.fork (leaf 0x1762bc558a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ce38c63867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbdd742e6)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762d459833) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdbdb024a)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c2344668c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15229c52889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a224446889) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c4578ad) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422744a88d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd45a1246)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11f80e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba3546689d)) (.fork (leaf 0x1922a444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3945a8a5)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xe0dba24c)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432849) (leaf 0x129822))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ca2d452825) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb0d5a2b2)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x140850))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd0d9a244)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba35462895)) (.fork (leaf 0xde1ac3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b45282d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2644b893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11e80c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ea3545a895)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4e899) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12681c)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023f478881)) (.fork (leaf 0x1d22c454889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16625c49883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xb8d6a236)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x20238440861)) (.fork (leaf 0x1e22c4568a9) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x142854))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd7da8248)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c4b857)) (.fork (leaf 0xee1cc31833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc5388f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2744d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x120810)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2444688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ba354668c5)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe35bf37c)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21c434865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023846c8d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d432855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xced96242)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c69893)) (.fork (leaf 0xe21bc3584f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x103145) (leaf 0x73066)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c63867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbfd782ee)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x20220438861) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e638c698b3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145683504))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdcdb224a)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023fc7e881)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb6d66234)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c457831) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13de74282))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xd5da4346)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b235c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc758723e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623445883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17e2ec578ab)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844e891) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c64851)) (.fork (leaf 0xde1b435863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e639471863)) (.fork (leaf 0x14224447889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb2d5e2ba)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63746d8cb)) (.fork (leaf 0xee1cc33857) (leaf 0x105e04262))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1e23bc678af)) (.fork (leaf 0x1422744d895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd259d338)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12620c09803)) (.fork (leaf 0x17a2b44682d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x114197) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1be36c4f89b)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4e821) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xdfdb824c)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1da1b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca12422843) (leaf 0x87)) (.fork (leaf 0x1762bc568ab) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16a2644a893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbbd702de)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021f42e83d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023c440871)) (.fork (leaf 0x1622b448831) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1be2844f897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd9dac248)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2c45782f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1762744d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xcad8e240)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c6789f)) (.fork (leaf 0x15a2744888d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de39c678c7)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3545a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe45c1380)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23dc46442df909a04da16ec15309750b5646d85870b610b4e1c3842a84eb09ec13a8134859b04ec14b8791101509be142826e8583052436486070bfd0afe4f789d6857b187c34942b986420c7409c42b7942e27a44cb8a26856b002450e89a1140e28b2159c9e514020a72156ca451026205437186eb13d2279452d86f1054f1bbc14b42a58e7a1d1452d42a3900e2bfc405429d93ba2c444ec42999242248c09b4297902e204409d428f871211fa138c88304e10a1e088886304e3221409d426f84fe04d2136c61f124617fa135c69d15d21a5a134c2e105be04d2133ca4703922a640e24265872a247c52641119496217c088886284c7122c371426185a20b3409a425785aa0b4c09a42539d823b420cfc19f1a6509460cf8d30849f067c697424d833e34b2123c19f1a55056e0ad8c4e848b056c626424182b6312a11fc15b189108ee0ad8c4682c30584620423982c230fa11bc161187908d60b08c3a8467058461c416782ce308a118c167184108be0b38c1e845b059c60e422b82ce306a114c00b1825089e0c38bbc843f061c5dd421d830e2ee2108c187176d08360b28b9a82ef05dc5c541f782ee2e220bdc17b16f9062e0bd8b7a82bf2db40c5815f16bd079e0c58b5a83c3230458388c483bf293c505879d12a5077634e8ad10d35073e2ca8a230e55073616d81348397187434d41c38d42183433641c18bca179c52d41b58f0625943da41b38282151c41d853a834335143cf8d46833f349c0008d28833b309430a8c2682fb2e4c5ca81758aa2291204ac095148d059e60b81491831058661a8c37028f18845238147149d05766128a93184d056e621814d188905666018c01151a2f5a041cbeb01dd002e0058bfd17d6055c0058181030e2ff40418bad177a2f3c005818702ca2ff40418bff17c62f945eb8bcb177606745d5415797822a2c5e1408397d62e8c53f8ba48017067c0418187177e06045d8817d174205dc5c8815b02b205740b0816702ae002c7678ecd1641002e0058b2e82af055c59e416782ce2d1a0b0c16116a905760ae8b6482b305645ba415b82ea2e0a041c187030205940bb817b17a62f545e18bbd175a2ebc5d28b9d17162df40d0815f02b62d745af8b59169a020c5a541a196da2da42e1419f830e06040b28be717d22f5c0c78bcf177a2ebc0cecb9b172629e45ca418f97ae2f045438bc28317062c5a4813d1695062e0ad8b4c830f2ecc0a58bb4830305940be8b9e82cb06040c3816502be056c5b78b7116d22d745af8b59169a02045a5418782f62dfa0c0c177171905f60be817b02ea2e020bec177171d05ee5bb800316f105de5c28141170d05d60ac816516e505660ae815916c505760b0815d16a505860b381611689059e0b381751d9a3b2c58f417580162cb20b3c157167505960ac815f16c105660ae815916a105760b0815d168505860b081651d963b2458e416580162caa0b0c1571671057e0ac815b169d05660ae8159168105760ae815f1d923b1c58d415f80162ca20aec157166d056e0ac8b3f02b605747628ec3162d05760058b2482b7055c599415982b2056c7638ec51631056e0058b2682b32cd40abca3d1661002e51c8b2280130024562800a82ab0024561800a82a70024560800a82a3002455f800a829f002455b800a800f0024551800a800b00145358006829b001453480068297001453380068007001453280068003000453180028293000453080028283000452f8002827b000452e8002827728fc51d8a56827328f451c8a54826f28ec51f8a52826b28e451e8a508267002c51b80088263002c51a80088253002c5198008824f002c51880088247002c517800882432894005411f9426002a08ec9af0015046e487800a82331ecc00341178f62001a08ac7af000d044e3d6800682231eac003410f8f52001a086c7a7000d042e3d2800682131e8c00341058f42001a081c771000504063b5800281ff1da400140fd8eca002a07dc639000d03e631b800681ef18d400340f38c66001a078c631000d03b6317800681d718ac00340e98c52001a072c627000d03862fe800281bf17e400140dd8ae6001a06dc571000d03662b7800681af15b400340d58ad6001a069c569000d03462b380068193159400340c18ac6001a05ec561000d02b629c8002815714dc00140a98a66000a053c531000502962968006814714ac00340a18a52001a04fc527000d027629280068137148c00340998a3e001a04bc4f30005023e2788002810f13b4001408389d6000a040c4e9000501fe00384e7000901f600384e5000901de00384e3000901ce00384e1000901c600384df000901be00384dd000901b600184db000101ae00184d9000101a600184d70001019e00184d50001019600184d30001018e00184d10001018600484cf0015017e00484cd0015017600484cb0015016e00484c90015016625f800880a712e4004405184520022027c15f000901260ae8004808f055c002404382a20012020c071000100be0378000805b01ac000402b80d20002014c0610009009e02f8004804b00a40004023804e0002010c0250001007e0028023000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1e043fc451f901a201c086850f027514765228613148a27b43a386e88a131ba452244f38c261ba2207ce4d081e393a278c821027513be0a38095037d13b626884eb8aea15dc09b44e9948a27bc37244e79c9a101c72744e5948a03ac07286e489c71a5c07480a502751386526893515f624da26fc4d90de20d8226ec85d1495136e3708a4481d31a4c074869689b31bd437c829689af022c09c41cd85ae07320e4c1c9148d13563348a4281db0394076869489a727f452244d18b9e12fc267c5d90275110621a844114b113360a181be899702cc05b813489930e9c1d28134898b10dc2218a58898720a4416813a897f173c06085ca83df07bc0fc8aa10e5512f642f8a4a892b12241c7847e88e324c4526440b8bde17c452d43ed92ce258c4b08965027617a42f58a5a879f39344b48e4e878b09c418783b3911a224409d43a3918e2b8446442df885a2abc21342d591e223f452d426584ca109a0edccd103b6334a021c0430271088642782de83e31ef409b41bb92e625b452d4037909a00da081ce99095e3a6a01cc103006f1ef446040358b02213c46040339d223a4c1e289f11495009e4b5897114b500860108a46804b240420540239912327a010c0330072008c012803711b600d452183350692000c09e851900420b4c18582d5149207c41098761092a1a841d9860f0d2a29344d583fc8043008c010802703760f3c28c80330072009401b88db006a290c19a8349000604f452789a308e2262c4cb8999084e10a413284bf0d4218742628a4f0c3a1a844d1851911b60cd41a48221097a11442ed85dd07460fb43af89070f321a7c1d0863d0985131634c86950c7a1d542bd8a450b66150c2ee81370f320fb225fc035148600dc09e8023004a000c019803908e226642138265132e262c19a8a4f134600cc01c803711b6000c3dc84bf0af616ca261c0a7026d12fe52785d7097604ec14b87930fee044c4ae44b78c7a0af2238ca4f1346146446d8a43066a0d2416a8a4903e2084c3b08471096d12f619a857b0b6512ee2ed85dd080512e647f88ca896f236c24a42218442041a25ac3990967115c21244b190ce292a256c9a707f912963ce89a305f1126622c8424892b1ee42bd87f30b66175c14b41038202040c3f8448b81b203542d7442191b61082242c1ef1491120620a8a5888f7255c57f895a87c30f84521440b8ebe102a1fcc82707f10ff62128ab908510fce22b83f287eb39f40a88e7e879f00d45218335006e00e4012813d0902290c001851912120fd44cc82d30852293c4d582af05f21e4c3cc83cf0a9229121e7c13b079e150c52243cf826e18f41e743f587fa242422988db0a32121409d83f508f5120601a8a43066a00cc01c88db06910fd61fa89ab0901114e46d8452890b1524522448186d6236c1fb82f888f7242428c8a4f134604ec14b87930f72203a23bca9f03dd11c635083b30d2911be524821306b111b63dc88c688d737641918dda88d33934727897712f204ea1fcc5dd12210f6e09d878110cd06ee5228519004a00dc01a8a43027a000c01c81bb07f20b4c5278999085226ac4c88a4d084e0e540088543058204dc3db884d0f321dd447f846883e3292452181f10e9e0f6c52244698fae203a231c9d915ea277a1fcca43066a29141edc8db0a920fe216ac8db14861ce431f83e907b506ee0118033007200d452182d511b6118c0dd8a4686ab36d46e241bb949206ec1aa81ee88cf384c0a78e14883b3a7420e44658f0e2932231c033007200d41798a4288a715ec3dc88c706f72c441bd442b8586292a210c58714461ee446143bb87763a9a20ec3bb1d490f4e1e98a4a8837258c4b08a5a858318f430f82c0881b25cc52d440b943a28b2201ca071402296a200c7570ec20d6452343ff92b2293a1feca43066a2914306830a87d70fac2e843fb8226045c3f743f98a860c921fbc10502121fba1f5cacd0ba5092e12583ea87eb0ef409d8783149a0fce1c3842487df287c503875d14590e8e1f68a4f14b60e8c4b9895a87db293c1f2895312e6281c52d43eb8f1629321f4ca430cd203b433343e5949e255458a895887c303dc078866487670ecc52143df921214641d043dd8aea14ea1edc5870f7216cc3f980d3052d0f5e36085fe87a70c04553830287a304ec14b87b70eee1fd21e7ca430d42180433743cb9c9a101472743c59d22124474943c3935610921dfc80d15a2202a1dec7f116061fba1ddcea102a63a8a1dac7bd109a1ddc3ba43b381ca03a433243ad8a320e0a1d5c6cf0d9a04da1d4c29913a90e8e500893f06c2296c4c586b713650df6425837c8743172c56d85cc87071d5c2bc85ca87031ce42bc85b086ff16042d842e38f720b8a1acca49034e07b216ac8db06b21ce416a437d909204da1bdc57b06ef23fc461437381b203c409d43698d262bac34a43619026205452d4359949207c41aac74f069316c456d85ae866f1e7c52743358e862912194c0db02750c96521830b0c0e183409b813b0f7a1ddc3f8430b9486199c57586648613280c5048a5a860f1e5c40142fd87a22a9c1e942d393320b4c55e842685f733440e88cd285f32014581880285e71ce416a42d3932226641698a4c85df290c33287f301ee0a5a176c78713d624c2173c1f114910a1e1438a4a83db07b452442e587ea2aac1fb42e3908a)) (q (ReplayFast.packedGroup 6 0xeee74f83ba80673a3c01946619d1a00ca2b8ce8b0ae1197e744857087eb399c1fa45519cca0fd229ace610a69094672f8250849f3814127424d9c060932233ce0108ce1544706446788ce38622b0cd850aaf06846b842419a86090211fcd41047d08de69f82368aa734ec11a41a1848e154c2ab8d39034235222abc5571aad154e2a98d64833f34240cf422d9a0e08b2108cd050421157668081f6848f1974123855d19fe1584687455d8aba347232ecce90cb3335432bccbf0cab32ac328cc9d0c2f321c2afcc73047708ac6304233980e062a115c53d0abe08ec1198c29180a08aa2afcc5118a514f65f78539978a2f620becb5902f9094e5ab817c844f094c11385391d6d089e1138ebe84a7094c29e85391d6914f61138ebc87eb0fd473d853d1ce10fd61fa8e848a6b14d473c853d1cdd14d61fa8e8284a3094473b853d1cd909461fa8e80849f093c2a88e10849f119c70e424d849a1544707424d88ce386a120c241049a06846a8424d8aae357a120c5531ad908fe11f82410342353a120c5571ab908fe2a98d6a846f08dc11f81a11a9908fe2ab8d5a846f154c6b44235846a08dc0d08d4a846f155c6ac42358aa6359a0cfc19f046a158468b42358aba3492116c251045a158468a422d8aba348a108c24f0422158468942118aba34820fbc24d03ee158468841f78aba347a0f3c1e7048202c4616823683cf314462b418b831608fc11a822d1855062e6288c5482fb084429a817d03ee062c0f3855e873f185c5224395873e293c1ca8919149918ee73982291ce9150648e860b0d92178207ec7550b9e03f434a453b80021f043cc87748a5305042a0853a8a4b1a84292438d800214a2092c149071a04ac092452794861a94293440b8282024403a43ed92c2258c20583ec804b050403d82c900e900260048024876b00041da43ef80120fba0e1c1c3148506d600281b48c7327b448d89d684db052413646379806177c600463586262aac18a46338b361b0c0d944c788ba00241b884c68c6316cc56a85b88c5f230456f88c88c5b29143758ad70dd10bf617e8a4c8583248c16043f187e2293a315c6e7148918a63728a44800f001c3b346278cde290a312c0010ee9188e0a889b28c4324cc526461b92aa293a301c95d149d18064ab8a4e82a7054c50a45ff92a6293a2fec95b149d13060aa84c08bf71c8452445f990ca292a2fbc86114950ad647e82b4847b000411e45f590c6292a297c0030a5d17ce0a78910879b0f3452645ed8292049217fc2ff14950c061808a4a860b0c145254385829e0e12181c3031495179e0a6863a8bcb050403a45e3827a00c2139c00504e50f561ea8a4c82e705cc521416d82da290a0b7c16f148505c60b88a428bc305242ff41c5838a291a0e3c1c7148d173649a8a4c8b8f24dc52645c38cca290a2e0c66d148516f63338a428b5b24e452645ab82aa289a2b7c6e3148908be4978a4c83e707cc52441f583ea292210ec1410a7505ee00484c6816308bc0588c0b1802300c2ef4157978216645e140b18ade08745f58157043a2fac2b780b102f62f745e282110a6a05f40fb818b0abe079c5ab8a6f16b1055e5eb8bdb02ae05ea058cbc101622f0a2d4ca490e422bbc392416b82d6290a2d2c8d70b0e0782145c28b052204d22d1c7350a9e16d22cfc8bf160a23122c4cc830d523212176c2ed149915fe47f87b9101515d61c981348ae7002426344f5827a1eec28b84f483971a840e5426b84d603a4352813a8abf157c5b5421d843a2fd2019c0331d2d15c60198e948adf08745fb417d82fa2e5a29ac535174d0aee6cb82bb1b3115b621e8229070e10b22b5cdd9110e376a2b4c8db006e23043df81368acf1f1414688c08acb1acc0cd813b0ac7001409c45619a1a063c685452199c232f4662445b9b2e20646cc4229934a116c527421f873a11640d84219852e148409d420d93d2279452d41b1885a2ab421241af895606fa0c7c75b149208645234187949207fc2424181836206bc09a4167827a13d20b2ca450dd62b9c3734161948a27b40aec60b0dc5056e41d8837026d020e18f831b14b1002e0ae856102b605840bb8c3302ce087c106800b02ca06040c38c13180230545e0818f01062f0c601859f1729020e5cd8baf01062f0c6018ba50b79020e5de8bab17762f445f1808317f108361068bcb045205645ef421f8452056410f8be317f6002c60a456198a2316a0aecc6f18da158462e815d18bd15860bb8c2f04720914118cc5118b105de1188561043a2fec0bb821f17c91586608821d17ea2fac6078c03151e300210ec17717c22f7c0c7817b82be2f1a0bbc15f041a2f320afc21d0ac2158c0bb817b0abe057a2b1c17d1731158629a8ba88abf2d9c28d8b688abb34640038d1a8aaf354c0028d548aa735843e28d628aa3381c4848e088a7b14f45268e6b132639a229ece69087e39aa019c0331d26134c74840338066293229cceb102aa3aca113ceb900123aea10fc20d17a2089c29a81811759083610f853902fa083229cc535175506866a381a1149e097c6a241bf837e291a29bca4513da184c3714535974602545d245339b22368c6d28d971b32362c5588d828a631efc46d84fb0fe114b60a581388a57236c28287bd0fe114a612c828b0479149e27f866e8a4b187434c4523949a0434082892e8a43) (q (ReplayFast.packedGroup 6 0x164c289870891d7162462f4205840a1f2c2b7404d809a00842f148e9930a260c09d48e586c60d123bbc7770f1e1892431c8630bf9238e1a7834491c3293430888df8efa11c246cc25d06d60c5a46ac58f0b2604da467c03b0bc517462e880990b952336526813b0dd61e0c08b87f8917305d42a78302915b1764280875d11572b4c2d948a98bb6177452d48a794961e24452c54f0979227e09d850f09a1226e5268a4500e201dc30886eb01f61422447c7430a0a0d2221fc993087d222e52189910c260c2a21fc43f1499221e39f874906c121ee3f9810f0fe121de28385e290eb1d2c17340f18ade03c4315476b948a1d0c3b5486d807e178a435c0a3013e16ba433c6a10c3a1a52432c0eb0d29218e08685fe90c310f421347d7852e1f5a42fc43d1499217614b813b0f061fe242cc91313b1215e11488068fdf205c3f74851894211fa0e1ca430d4218340e18acb0c4d212e524821303d920d6350813a8d471a8c34b482d9caa395c1e58e3d1c8520ae24682dc9053123c26048279b7a062e6e68dde82bf29143148ae30c5505660af815903151f2e0ff87cb148920966bb8d8a8323320c0c88c84865f37641978dda9047291452182050f62183407b85c0904338c4721481f948a292c06a854d09d1207664186b319091e7e3cf8316876737641d98dda81ab037406a85f490371dec312480b8346069409a4801841e0b9a3ffc80715fa20223fdc50f100d1fbe28189990ee51fae64186ad19091fa669a824b1a6d1f9e69a87891a6d1f9666886f719a51f8e10181fd14b11f6648482a30a1d1f5e09d82190f022b2c3fb47d59212201c28c47d18c22259c11747cb8c26290a3dac1ff148608142798a448f67151c09b47b1948a08140ff85090c1a290a3d7c0f30a111eb66e88de28e6f0a3439b47ab842a0d623d4c29702761e9e3c8880c8f4b182c09b409d8b7a02742e047a39c8a39523d0c69b0a6a0eec32f8231083a089a3c5c63d0c8204da3bcccb119891dd640b85110786201a3b9c7f315ee1fd23b8c45908491dbe28c84a48edb1534434476b8c1a15ba396c5010fe61cb40518ad30b6d1da62a1821c8ecf11c407985ac8ecb09cc09c44f789ee059a3b1c5d515b2173a3b0c7f1013e1fe21edca4b050e09c42a683da8ebb14042ec85b68eb710f416f47598bae15642e8475194961e1c4fd84bc8e9f156c10e4747889e10c23a2c8e70a0a1cea39ec5d906e51cee2a787430b611cde23084248e6329240fe820b03e51c7639c871c8e5f04ec08b810f045d12464ff849114951bfe525854d0dfd1cb6051809f0b651ca62b780d50a111c9e2eb85490b691c9652686d70dd51c8e385830c8e4302d405c81348dfb1ccc321872a8de708a421444f189e21bdc37d872089e31bcc37d86fd0dee13c452d4721904604ea0d6c1ad03561a7a38fc7330e3b18fc3954719948605b454881728e2308a422b88028e1f13ec0b3470d8c92191c09b470b812a024c2e540af86de02bc1a246a7933e1a9c34b447b88f6293a271c803100e042427146438c8a190c09b470989fa059a383ca4b0a8e27ec37f4701949a27ec3c386208dff292c3c382b68ddf152c2eb85b48ddb04ec14b879310191bae52685ad0b8e1e0c374c61102751b9e2e3811308e11b9648a8917026d1b8e3be86248dc3292c2a6862b01ba17d236ec43b084d1b6e3bd853a8d77245435d46d9894612bc4ea46d792ca259c09d45298aaa14a2367c395070e0e6452686bd93da275a0e4c77d0a75071e52381c71502072235dc77f0a7515d61c885748d7302542ad83108d63090c11e418d827e17b20c4c189031a04e2269c0c706de0d12248c4d309222932355c91304ca10ec52646a98b1a087234fc293052a04d234ec91b123a04da330c91b0f2e189232ecde31bca11ac6e68db71b790ade52588d30979055646c81550e8a0ada1f8ca4f0956050c1f846599b76373a32bcdbb1b9519566cd8dae834306846c346519ae6361a2aecd731b19154e2ae85528c2f335c675456599ae33c213ac275198115866568cc08abf32b4663423b8476327a059c0b318f5155e6318c7a8aa302cc63a424798c631d211ac1f70ac236720fbc1a10aae36220d0c1a103ee08d41238d3c834306846ba41f78aa207dc32e8d028aa314f432c8cec8a7b0fe432b8cd887f309d432a8cc284eb09d43288cae84eb08ec30b8ca0847708ac2af8c8a845702cc11d8c76816708cc1158c648063003c006813d00aa09d4018407b91c6053c1fc4075828202cc03d81a500e914e635681950ac90f7652486490eae164438f43d78c8e245c0a4861f0c160f5a11cc84b0a860504365855b07b9057e0af82388317057c5f8818b0a7a3022119c15f046614e45f940338aa200ca1fac3f50cc11a6e2a886608d33392472d46919c963962347ce491cb11a367148e3a8d1338a471c46859bee093a341cdd51bd11a066eb8de68cff37546f3467b9b6a371a33bcd931b4d19d66ca8da68cdf36546d4466d848235fa0cfccf7033d19ae67c819e8cd333346714667999e3392332cca71971002e0058c96848b002c64a423997e208ca0afc23902be2f2211ccbc517b9089e754822684633aa475740b1816231fa0f3c0b118f9002e058800b190105de0f38c66816319941188245047202c40bb8c308ccb079c635466383ce31a2113cead044d) (ReplayFast.packedGroup 6 0x29d61cd839d132929865248485151207d20a9c9f502a5199e3338cbd19911f9e52689ed08e11c8e469883911951a2652289ed0e51034e2d980d30b6112de4d184b68bf7288c242425389461c8a0f7c1ef0bf5093e1278252846f093c3444211842208da0bec17d19210dd60588c9284a70dd4129446786ea38da120c4671bba37c211fc23f0fce09046c04a35847e35f2253c23f1af5119e23384a6849b37d41264995819628d23a5c74b14891cbe5228a4d1486184c4ca87290b82142405280f70e5d295634f8a54946701c451949af851604d42ba89ae925f24bc527492d925a2932411c1ff10451b863708a4493cb0dac48488c48e9f20bc2a3874e92b720e44ad49a591ce2982477c2d913c92256490879507691c7e222871e90eb1904477484980e2225240dc7b7103520de39a88748fb31cd43a582e68fab0dac3ea475386d61f6236dc5790ea6176c2e7466190921982354c6c30a8e1aa2358c9eb1226275a1c5c8370db5072648a81c884b70e2c12d86b08dbb0a0436e4847908e1d3a48dc84d1235267627e899c89cf393472784e7134929ce1c882c504860e32499c9331495102e0d280cb05b6102a35dc8370d75155e0ce8556918b235c2bd88c4945f28bc5234a7188360fb439f85b494df08545234a6d9416277a535ca430a0a0c2c4c8843f149a15d416f4a6993de276a533c39b073a04d2532c6c513ad298e386872a92b7288c4ad4a618a9e297252fc5010fed29763c389fb10d1295e303856e94ab1f1446988c694a720cc505885894a3282c14e458b918e0e8c2c582e6948309bc51fc43b084d28f66f9824c947714643494a339466293251cc0570bc528de0c781ec946b033409a4a338dae18443104a318c161782517c21504cd28b60c781ec9457069c4284a2981961792513c0bf018604d2331c6630d11188e35a8622944b0f3c5274a15845608ec011819118e1284e46b88c49423377c2538def08cd159e4698566906b16d456385b68d4b1a9441a4a0f81f204ea4ffc3cb08d2293a4fecd97156236624fcc95303e31efc0f849f791fe27ce28c88068f4f23dc3d349f191fe172a4f4c8ff11ae232a248c491148927961638a4b107a169248cccc519b523265218505123122fe065869e914b232456e88be85f727bc45241db83b60bec52c49cf9086211c09b49bf801a0a1401e89a6937716544d849b7858e128c24a49b3949e244c36b85fc9363211447d859e935f096416286b0935b1d0c30a49ab8186178a4d3c1350996178a0b3c5170c8213e40b349a5881229624cec64109e9185646d85050b65133641c88d71181120652384ab0999103e7268e4f081e12020ccccd1066e334a0cbc19703322962097c12f0c2a290a4cdc3751c692666049804286032a9418049978a9604ea0b8c59d0b3604da021c31315520c42014c1710052010a4c9c25502710c16525830514ee0bfa3cfc79b0f3d261612f825d1307293c3018ae90c0125f6049831292bf1cd4522495d8e6a153c2d8495b8d8a27bc4f0400380060cac09c495993de15ba4abc79b0c4925564f689e09237246c4a849538b0e236c46049518f7a1b8a4a5c9a303bd237e52681370d3a237a4a3c13705321e6c3de862485e7141417949439226282c4f04941922625021cfca4302de04be097839f14992506505837d13c124f622d8d9e91fb1fe43b0811502751d3e2c7874e835306a452346a38eaa1a8a0cdc2c301760dac4714195990632140ca819b0271229e049830c899f175c267404782d6011c0b647a18a32173a38fca430876293430989950b7919163ab871e804b02440124591807e05aa28ac5910c8a14543844789829a04ea34dca4b13de229a342c99f102a1ffa336ca490b0e288c2d4463b8c761e82019c63b0065198e47e868484a318ec128446791fa119a0cec19d0cc5154e3f38552846f1f9c11b423f8fce08fa0f3c7e70cd905f60ce81e682ef06740bb40b382fa067405940b1833a02c20fbc19d0fce05f40fb41a182fa06743f381a084eb06740be827487f306740be83f8846b05f40ce87e7046a36ba2a8c17d033a154229ec17d033a14f4675423b833a05f411d422b833a05f41154233833a05f41194159833a05f40ac466580161992346c63b0d350fd631d83f48a6b18ec29a425384a61a32344c2530d11093647e824c849f23f46fc824e894f094c712437584a6389a125c7890496292a112c4a708aa0dd4112817a9277050c2f64939826a073412d830c805305ac0148170926f292c09b88410ef612f249ac521195232c244ac0730a1a1342449c8951126277a19bc6fb0dee04ea12fc25f066d206e3cc881a926717dc57b85f4908320fc420813690b327ac42c48a591ae2292141c5191346200a13ec27d050604d21e9ca4b069e0f4a498cc030bbe3002413ca4b1b7211ac413492f8dae244c23d492d92261b5c2e349299492247e10981f492331d0c2de48e99c9a23a4727491782fa0674115858900452446222890f884e2af4214490d8f86242e47b88ca91f31edc3dd8136848b29344f5877f08e1002e0ce8245121631c43f488f90015242e0f3800a8fd3064462e42539c3e0e54710419d984a094c6128c270fd2067452247e9825e290a129ca4d073e309a0bec17d0a0e094a3f3c7e70fd2292a47ecdfd11da37ea47cc177016123c622b843091df)))) (q (q (ReplayFast.packedGroup 6 0x4ae09589948cab15ec47d88c682af24d40ab8a148c7724d40ab89168207040c31d42cb8596195233dc2cb0cf50d5616583548167055c05941a182ae24d40d0427582ae24d413a43f982ae24d41fc455182ae154229ec157126a14f211dc157126a08ea115c157045505660ab8158804724d40114665926a1992005c9350016329c65d43bb82060eea20ec10308392d8e1658db096c324d46524b5f926a328a5aec2cb1b652d6e47385070b612d66473875096af1e4c3768acf10112d5643582710276043c2fc44df8f3a180a153c4df054e0d82025c04b0bc52d4e2bc8b51899e16ea5a7c11106e52d36527861d01f62c025a5ca4f0c3a259c5804031807e00c25a4c12b0bd908d6527823509b603cc0728b00913f15e44818759113d08d607580fb07fd07de49a82cb02ae07dc32a89fd04692d1e30587e68dfb146425f84e28b93172437e45658aca0842532c9ed14c92d1624883c70f0e16b25a1c8ff0f412d0625f8aec94d320e453449fd93fa360a081c103148d14866658520967f29144088817052e2cc62a48b2186e616e2395c70d0eae1caa2dcc5b5159216e2583c9dd0b56100a3d7c0fb0f5d277e0ec8a4686e715bc1b9862a92e304ac0c6496b949620bc46b85f4926b32640d48c9a914311142134893997a332449a478f895205ea3a0c99b1c89185e3e087c3026d17de52689650b5913f645487410c29009e0138a44876b235c43442c98c2e154a013ca4f004e2a3c3c783b4804f1b143658b3111a2291c0d486c7149e2cdc4ef802712d6224c09e8067149229cc16485f714910b26521878b09fa09e421d82c889fb1efc27e84f511421fda4b5ca4f149a25943c98982804f293c4688b370d8e2c844b586c513be285c4e68a1d149e009c3c9898292d72a545218874912704643638b1c85932ce403ac091059201d22fbc1870eb60e4c2654027949e234459b86c7023217dc52381a900fa01cc36b8a4d14e60e4c5838119149e25ac4b885851126009c454873f09f616ca583cb2312d625c42c28513004e22a45834b239492085451381ec93bf1b1c5988b2313bd2cc64268a4f11a229145478b30967b161446d87bf11852cc628989a30f262cc259dc5850f86059a59cc575084d2cde4d187930f86145c4044a818f26202218ac31515020c5a468c109022e260a013c11712e2009c45488d111e617ca2fbca4b0a9e17da59accd103aa334a48cc1d91952334c65889189667292410a80c703d90466085811913052cc647f87c3101d2bd60d48af515092cbe21f84288c4b04dc4e78624965b055c5f58931045508ce1198156965332cc6628a0e8d8f04140898982835306a43638a489647291459189830232291c5948b2d11a6292a596c9d309612cae2538d8e89bb292c473854f09b92ca603e8a4f00e6260c36b8a4d0d8a26dc0d48a48964f04d4592c09106192c8e3c98a4e96171b0436181368bef292c26e8b0b0bed08ce1198930964313ec3df88db0fed2c7e1c7875a963b292c46984b090eb1efc43a4b1b932a0dac5714b19888a10a2381c74b0e062982580c3ff160217f258bca43007605aa387c5170e1d229e25588a68e1f161438745a994921cd42d44b1394921b142d44b0d8422336c6774b078eaa173a559c30d15660c3a57fcaff13a92c1646b8b0485f70bec5254b058a9e21a21baca4b0a9e2c0a092c143024908461ba82108aa70dd42a9422d86ea08b2335c3750cd5067e1ba819e83ef0dd40fb41a186ea068211ac37504690f56526848907120f52581ca4b13de12f257fcaf313bd2bf64f188a893d315ec4f44afb8af6236c465485788ae215a57bc62b0ade16bc04c837295e30c4c188890904be203202bc51b00ae23fc4034a57948a153c52b4aef9492084c0f64aed91fe138a572c4870981010653f86e701f604ea017c02f008206fa571c34b05860d12570c43f087a21ec2828a4295bf0a8c28886ec95bb230c58888c688a723fc2294ad591ce2b2e28285b0958f27bc41989d8958b0a3423083fc857f20e415f4ac3944621144ea4ac18af21cd4395456b8ad6372255fc477148d2aee14b82190a061dca55bc5130b050cde19b8a44955711142134a85949224a4542884a90a7214c5898aaa8d7f320c35f8c848fcb1f945224ab18a321d5c0744a0f99ba32a42b04855813a283c2e0485390aa214c1174aad8f86145c4014aab90aa214c238461b949e17fc589861a8747234c3dc83a2955323ec46a81370f7e231a097c12f14892a9e52285470d9615ba552c8d315252a8e3c886a4932f265c5254aa194461b143224a9d8e962a660c781f4932f265c1434a978e9615ba54ac44505bd26ee51189ba952723dc2364a918d9606ca547c6c90d9604da261cd97098636622f7c09306de0c322f4c5e90bde11a21baccfd0e9633ea058c37501622a3463c40b181623242546cc83190a2a7463842cb9b5a36ac165883d14952a2e52289ed0add160e2c1870e9513291436289ef0a9e04bc39a856e950f29343098787045e2c4c23840e1814204ea056c0ad01c204da541c22908ae17f227bc7bf09ed29fe526862115f2171a363c6c71489295e52289ef0e861b2452b419198be155c5218c8d191e0644638824694fb292405d81ff08ef292423b82e68f571eac5244a7b8ef6056c3124a799bbe37842b58dc90cad29de2a585d70b6d) (q (ReplayFast.packedGroup 6 0x22444d288d30f0e24442138861087e14c43b0811b169e291a08dc8ff0a321c4412f811b148a27ec1388797151e2ad208dc49f062e0f7c19e8400821f043c5578293052a0d0c0c0857b090a07b43a5818f0b72036c5e2410f949e291438182cf0a9e22444d289fb0f72290c52488d30f0e08a40878b4f148d043e2bd88ad02360e541d283a7071e13dc5d689950802043c52489950a9e0dac1a282f5148e0c5423b840b05521d2c5b3410f91fe146408784d0823715ec2a789fb1556109c430843f0a621fe43e888fd0236036c068872707d61d244808a71045e16b436985290dc92d9e5b38134978b27dc28c80ed052d25f6251897c977f16645df4471826e1b9430584709787234c3dc8b778af62dda5e0c599177f23fc46346058f3a23dc1eb8604977b187430d4605955a04da0b8c59d0b3605c4372877f12ad178630285e089bf0a0406580cd09922aaa118ca4f1416137a113c231044d19b652486c50e6a19b234bc61109b21422002c0050d2d026604c813a977713ec09b4bb991ce13ec4ae415d948a1b0439a815c976f05641234ba79b1e17966d18b58811b02342f2491f923e29223d1cdd30cb21e8a5b4cd6f15112d86163808306252d761eb86bb02e12c766e98de295af05c45d94a898aba116c5c64a0f8b362eca2fcc8d3163a2b5c2fc41d995120f32002ccbd148e07640028a0e932f01dc037899694f7320c3598c84937f1ef40368a7a8cd7004400789be847f19ac11f419f833e08fa0f3c66b03cd0eee0cf81e684630eec118467b96ba19ea5afcb5d1b852d665ae8dc082fb05f45b040b181622d82116ccf504592d566478b5e895f12bc5234b4596aa292a58dc27716352c065798b6881ab03545254af180862bc2537c39505bd13a62748a4a911b2234525492d925a292a3dfc6c514dd1c3e3df870e95c310fc5a2485390a6293255bc649156d1196222843f087a11941de4aa188762b82519c595154113de03b8a32872f0e5c27b470396b2292a28ac1a90e05142e5808a4e85cb0b9452742c58f76145212dc2c504b502b62858826812f025c0564553974e154a5dac4bf052d2ece469890a8f47378c6ef87a292df25bc7274bb191ce257427d8b0a8a7b14f42a94917922e3932594ccbd16512b660398ad8975f16042c281368ee7133c3b984d0975b2d2c5d5c2711349008e011855e975323dc5564ba7995214f25d2ca8f158d2d3e52481a71665062e0c5824c832306445af4ab5948a184411780fb0c5121b609786288dc329140888b6901e21b8213ec27d10d90f7e448831707be0c4248cc29713ed143628685d491232d6455a89a4800b008c0028919032922363c0888d163900c60618030832f065c09c44e98a9a224449941039c5a040a272c49109122d3a153ca45054e221c31540f3948a27bc27285fd01e603ec2744ba392da04ea5d0c8a90b7114b67268e4f08d2106420b852c821f1e4c50a8115021e21a2278ccd109e2334a5cdcbd718be290c5f5893102ad1ba652789650f26180a270c6e909c1076665e8cdb141e2e6c0cc41d599a2334c0cc81d903aa158a233c4671c892e7e0fd81f8973b1e641414b9b903a008a5ccc96d1151026e04d85b096c7097c559493d927a2d8a5cbca490176061a5cacd8b17190cb66ec8ddb064f0c9c1968a5897270b0c041863497230b0c041831687bf02541ef4b8f99e608b2593cc8d16bd2c960e68b2685c30b845924b8d9b3e2d8a5c5c8d302e207820e0c1c10dad2e261238022970f02540d9421991ce086248bc9171c9d2e160118cb28bff097c2ff4b83804615822b8c2b909ad10762b8841c970335e46c54b7f899e02542ea4b7d9b3e2d8c6de41b9836e06e4186492d93d624b253cc40313c1052e6418c85032a052c35945918b22290a26bc3170626095426b421199de08424b8c0231966331213acbd717d624c413a423d84b208f20b9c12f02e51e8e11b824d02071a3c4cd87a30205245e20b84190271086614b82188d5314043f9450b9b7e373453c89171bbd13de0d5897089b31364153438d871a04d2165c50b09ed001e0038a5a8577156c35441a1834207dc16582bb1add194632882ca96f71dec4ab44b18216041425840d5948a153406a815e8f671ddc3d9811096f3221449949df99a2277c669405183da01442424a6f949206a453781ec8dc31b8409d46a1842a031c0f6463189fe1764318426b839604ec286826a8c4f290c350860d0c4d2dce6388b7296ef23fc463409b813616d20aec54f13f605725bac8d70b612dce2a88b7296b3153c5ac432b9bb20cac6ed4b73804623ac0ab43b38eb204ea001cdd91bb60cbc00183b2925b1e1c25e4785949a01c403b8611125917de52687850bed1ace35686b30275227e3ab889e95b3133c424850d0ee72b642ea469799a2336a050c4cf0b69026604c80a10d2d08663b9850104312dc64738a450a9e0d2428080f116422cfc3c08a15021621a2076c0ed09b6219607b886496df044406a813a96db022c1874b6b906a16dc283816a96af2d5c09d4b698d921b2c49b404b96d22922010c02100952da60fd820b03e92d9e43b85b096cb0684165497585520c3a4b7c96f12ea296a56fc58509f616c2567c29715bd28564048acf101924d641788f7118d200652481fb1001245e2358db6871b09a41c6465b8cb615ba32fc65f0839) (ReplayFast.packedGroup 6 0x1d5c38e449d91a607c4317437186e212742b946e592f622a216bc4cf106908f616b823c8d670d5433f46518a8a20d21edc9ef07b5038643d80e08c5b27ec32840f7948a18342e080f70c590bb64c8861305d91a563628a23057d19465268991150d18264f78530881329344c88609123a0bb2203c409080e296231ac8fb0b2a167a319c54f05e5181672e8534838325844b181c088e327ec23845ef8532255a2f0c36b0689166e40b87528b07248440d453193b62c544eb451799b608b2274c4a7174d139628085d90b650e8e47383a289bb288c53444b9949207fc05d8abe89632c2426e44a59b4619ea23ac25f10050e7e38c839f152d108e1c9899487b31e1c3f843d5871e1d6a144c74b03fe153c56f423d851208f21e6c7eb103a0aea1d1cadf02b50e2e6c1845b0ca1078625e8869058607821bac2930722109a15bc8e706e90786191863483b30a0455541818ef60ada087c8d70af624d205aca43016a293421e838f021e109c3e288d316ed043e521810f1492234c05a8a4d071e10f4522842705260a541a184a5030212144f7874b0a9e2b7c52389b70af622b4370410f948602d40f0810f149e29143dc8a231416256c5078bb30b3a0a62087ca4513de043c362826c821f115c3dc8a4513de08a40ec810e83c329144f781e1148a1b14136c7611489078652289ef148a1b1405a8a4d14860e8c1c78a4707aa0b6452788d3087a288c23a81e1079a16742cd812f05321394136838b17150f561ea8a4d163e293c2518a4d071e10f4522822907b21ee425c821905c2108c274829714290f5646987b91446161c46043a3948e290c05a8a4d087a29141ea82d9074623fa1eac22908ae0f6446984b106de229c1ea821889630e8c484897d07aa229a0d5c1ab02490f663ab851687ab0f641ea84e90961145e3dc859511fe27dc28c8bb483b3293421e838f09120762272c6490e1a0a6440d410f840e0a5c08744b9948a153c4738a4d0d8a1cd42bc856f115a168c09784e50799086616c8218894b29240c08b9682c7058c49d441f92061dba1eec79d12060a0a1c6c76d05f10d4e39a816485e3145c2c142e184be1e742f742bb852e2d5a117c25f10e20c5a10cc36f12f9081e2a68b78821f1ffc469810e839301c456c40b5816a1ee44698a43148e1b9451185950971042e14b86ed0a1e0a8a05ccddf049902d605a84610f7211645278a4311a61e1c114810b148a27ec4d28a470af602e41ca83a5074e0e3c27b81710b46257406d8501052e2d5a05cc57b13f607243dc88d30f0e02e439a8bb116e102e62bd8a4908de084c0d3834303ea109c3a586ef017105c6524899508dd05ae4c389610b59046e14088a0815b02b4126410b8f72234c5bb40b993f610fc222843d0fa2086205ac8d30452290c0858a470bc2293c52289fb0d6629f408d8a450bc2293c521810b148e1acc53e83d7155e05ac16780b50b2a293c1eb88d311f60aec0f88a23119502d6251836b0336238c05c80b509920e3436281ab05be11fc4898a2312b60bc457083dd008624fc04a885282d72abc22e844f148a17845278a430216291c3598a7d07ae27ec4698787045217e438387510dfe07c40b588d3149e29f41eb870703e227ec114822f02e21c3409b82cb07b6244c5a5416b89460b641b58531072a0e941d3838f083e13dc390834506a616543ab82e1027a00ec46787b3026e1b4c28d879f02d6081c193411b8f722d7434a8705149e07244fd88d30f0e181447b85470c661294434851102351c16211875713ee23fc28c8817097e1bb446588730c22219438287150a111a560e483d70e0e1bfc386813705961a545584423859e0d3c057842309460b3c1a7836f015e25f40d6886e90e71d5c47f8b4090df0bc423f48538c661b4a359ca450bc2293c523810b11a6290c3dc81c90dca0f5c5118b8a8d2b0a5c59b813a85c30e9c1ca84a3099209a404882e10086097c44689510da604ec38682ca82d705ac0b6812f0d661c044a286948a6327ec46987870a62214c30581f090a70b7c3ad843f10a51a5e51a8d8e8bc3291c08588d30452290c55e84570f7229144fd85e10dca21bc36287030d2e0d3c16c836f015e25f40d682f110a11a5e2ca875713ee146447f88cb1022205c25f84e31442286c09d87050d2d21be52188d30216291c3dc86e5074623fa258c7b9052e12c447f46e5949207fc23b8a7d177d178622b8a430216291c372822911ee1ee43c388d3148a27ec1b985e102291db63cb870c8ec3153c39a80f08dcb29240ff847714fa166455245e18f721e1c5118661141e1c3456b86cd123a18642f044b188ae215c1df8511096204ea298c2df0eb610fc22287d111f90dce442876c822b0a5c3d485110ffd043e28883da8217234c114810f0b0e14c452289fb0e062694448854f0e6a2ee42d1895d059e1404523815d0216161c39a822908ae1b143dc8b708217293c0858a4f134a2eb408d86330dc9042e2518373021604543698633012a1ee457843738d8a0dca369c6e512a204da298c10f0f72288c4a943df887e111429842f58a962214434422f922a2dea08dca4f04e221bc4398bbc821f08a45218a4917861ee452289fb134a153c0878a450a9e26944fd8a490452115c08d8293052a0d0c0c0857b090a07b43a5818f0b72036c5e2411b957a291438182cf0a9e))) (q (ReplayFast.packedGroup 6 0x14fc2aa821c8287097c12e8143055915fe1198a8682af18ec0ab8a428ae715ec47d83ea8adb1d2c39a848482fb05f464180b102ee317c62e8a9b190915960f887088a672aec524423b8476224225cc071103903de07b8a428513234c144446980d617ba1fccab5149909a61348a4c87e324543b743c1922a255a1d4c5790ae50bc632482f082d705ac5264207840e292a15bc2b714950e7603e8996871720c45bd433b93ba2c3c4eb4209841224d2172c83f0b050ab603389be83bb29240d3804a8033006c00c81948373213c3b441918b6a1d2c5b5418781160c620b1c43d0859050e4908a4e804b1f140128a2311fe1d5c05586cd0c8e2b0452240ab94462adc5a0409785720c5203ac9a30ada293a012c097149e38fc1a1829505262d4c405884b18e2339c140828d08b635bc6c187c50a3223fc2bd80ab0af623fc28c8097149e12ac14a829316a6202c19d83410686009412f8797061a28dc3854025851a23fc0a1806700d623fc28c8097149e0a541498b5310161f140b1825f0e22246c0128a4d11a60e1c52580750321058e426806700d623fc28c8097149e2d4c14a829306760d041a187c503721c4448d8025149a234c1c38a4b07e201d434f414391b615ec28c8097149e0a541498b5310160d0c3e282f90e22246c52681430d3e102c0ba84770ada1d2c5658a42815702ac2bd8097149e12ac1a1829505262d4c19d834104be23fc28c880b157607b40c7887d114d02ae38a82f90e2215fc72e89a91022205c55d81ed08ee2fac0c7874b02b2229c5a184bf033a04ec53d80b118f21f940058b27196e199c1dd867702c61d2c0a080a701561a7c1ce893b025e0ab20b1c16311fe146443a878b026e18640ee41639486317c0c3856d17ae2e6c5228ca91652293471588db126222441fc8893045a19344748a351aee0b242998a89071619ec6df82b505122b7c3b681751d0e102c1cc869f02c610b215aca45149a184454782758d3a1ebc53f42538e1e04dc30c854083bb063c10a84bf03b9050e5278387028506e607f879710161cc452784ab062a2c941ce83f108ee11341018a4508aa020c19385f91495009603688ff0a32293c14a829316a6202c1a187c50e22246c5268387004a064634f8143828624ec21683c105c90096205802502ea291452589ef126d025e5a982811ade0a3414a829306760d041a187c5083e025c251828d052a0a4c5a9833b06820d0c3e2880b03da063c28c88ff0506097c3cc8b2504a6052446a40978a3223fc141825f0f322d5c0c781b919a22d74405884b1346146447f82830f322d5c0c7821516ce11dc3a58d8308b6339c5f58159033a02c40058c7118f2064465b8667077619dc15a89f7102e20544098e87095e12ac71e8cbd11262e3c2538d8f1b4619ec13a858f0b2622dc45e8097075109d625f83cd08d22b3c433861d1486317c4d980fd097209d47168bd7173629146548b290aca0b2449881f7041a35dc5448dbf01da39742a7876c96cf23fc57682bd11aa12fa5aecb25061a052446a870a96af202c0f64b538cda291253cc20d14f116fe2df85b89683088457d487d8e1621f418643ed87da0faa59cca4d122627b43924b37887610ba3c7c78f0105279e1c886dc8b57263c4f385aa8edb292c6dc876c961310ec59c44b38a62275c527839509652bf629889d7149e0e5424c4af1922629b2570c5d710692b665228613151e1d0c545464d93ce2bf2325c64b0c9a16c2543cb73150d077635281dc8edb11ac3b6474d8f8a2a5a2d5c74d0b552b5e2eb80bd0ba522261c88a4080f7222447a807a95ab291452688cd0c161a22561cad30e4114be40b852e957f133c09d85590ba52af6521860711911c161c3828d0e091fd656487f49577085440581ec955f24241b5859e9553293430989ed0dcd169651185a484d3184c4f685c6802f1f145bb4011802e004413484a306192a5e21f842694af291452589ef0e8a153c52b85850b0224da0c8cb270b12064248cc7b912312a1e6388a4318ba16245c44a6980ce018c0328aa892af1df44ab4a5f90ea283e160813693b7236c456499f8352069c14e489191220842183c8f7060d2556362895492b32564522432981360ca2462c839118925f63e288c292df184c3f3453b853204dc110853a8b4b20e42d249638296154a4a3c845128d0bee525883905f525864f6869d13c1256e12f87971565250e4f6884512851c8e3dc872292a71ca43d7813a928b29144fd8aa70d3924d61af844691e31ee455d43018e9607fc2d8408994960c0417f401d803a006404482b9062523062a788d70b691c2609b88d50e11229e28c89f0912308cc0ce8c79164e2ca2446c43d06e919c628289910ce121ce361821c85eb239c17a41c18dae070428785ce90df1144434c4370851214e2288428907712645274829902e297a40ec0730a022d4a29eccbd0a79206e4b78e4c8fa3240c2ac887e8f670e541c789d88f470e1c22c842c8f3f35bc1c54707949620ec383476f8f321b8a3b6cb590d021e8a0cac1950b12290a3b0ca0b15851d4e0d48aef148d1d46524899510162bba223c44710511c8652289ed0c511c765248215101607b238ac815133e2022382c43d11e118b63168a4c87b326441ec46ff91ce14142d741af83e22bea0a2ca47028a06ba2a2c54515a918be2a585ba8ae7) (q (ReplayFast.packedGroup 6 0x31c0f481eb00020e0c4ca43e78f3204fa1d5c395084d0d9e1b3831b0629071652689ed14890486526860f0dae17741f78913125e12bc0e283370bce1adc201864d143216ac09085c6812f0b0c04b41c794ea0e3209fc1c7149e04fc01c8a4d0b2e29d4511891b0b3e2cf41d5884f0e561cd452243e38f8a09e414141c789aa165c01c8a4d027e07a40f581c686a729143628352838f1d5c4248395075a02540e383e307ce06fa0e3c519097e1b5c4d181c707fd172626785c88bdf09e458c459d88c209e458c450b84f22c6226ac0c708410af641c8a12838f291c25f85cb0dae13bc2578982827f04fc0e389a30579071e09f81c707860af617c8518838f07ac0f48421018e0e0c45f413f8b2e071c3ab813f0f72236c01c8a4d1236288c2cb88cb109e1c3415e80aa838f293c1c68457084a236c511897c831b259c30e83e4827f04fc2cb8a230f72236c461413f8e6e04fc05d8420827f1084285822905f2143c09f8a9708b200e42cb818d0bae1724522418d949e2ce4522413f84520be42878039149a291c0f581e90f8a22fc406813f031a20440e3812f12be0cdc52289ed09a9142e06381eb03d210943e288bf05060e0e52784810a3202541c140e98a1e1672017ca230072293430180e9005e165c2f780c70a15180e5278913141621144aa8a448233293c3ca811911a206d22f7c757137607241c6889f1206146403e879105f20b343e283c28b931cd41c04117822e14fa2dfc8db152516b65dd85b68ac7293c48986e8871b115c146842481d316b40178039149a142c06580c7120614643ab83ad0ab6158c3b88425078603a422b838c8b5b00e45268a4f0f3a259c30e89a307c9158e3e2869f156e052409b869d06fa1b8a285c8f70841135652286c50a110fa609b81f10e1d00be0178a44838316b457385cc823b1bd42f3402f8d8a165c39a856306ee00bc38d811d10861caa08ec71b0c6900be2de83a7074a289c1bb84cb0732158c1f48395007229342cb811d11b600ba08eca310b9217bc47d87130eb2288450d8a4f0e6a293444c89cf1166047452782290382142a08ec4290b7e10fc39684fb0dae13542d987f30a1627d408e88a88bdf293c52685ef11b629a22f7c1370f3625422e4ca4d14620ddc47d81af167a273a2dfc42916321c7c27c8a428b7b0e543b08a23108a1fea017c3770732293c0178399149e00e41eb8a4c805f2ba40a383a7074a132c39a8597144e1c9c1cc8a4f072a00e4526802f149e1e6c3ca81370eae2d2c2de402f805e16fc36b402f8732293c1ca8039149a07a430184af005e132409e89cf0da516fe3ab81c88b7b144c3b94563872a03340658a75149e13243b044d5887e1c921f4c3e91446211436743e9949e00e41f48a4f0f8a293446d865507ae2adc4e743e98f8a0a341ee403980721b1452243d1966a158c0cc43a9944603ac4fc40398b2e00e41c88393132a132c51188db006e291439a872b01d71cd4511884f0a8621cc2df859e807303ac1a1803881d7236c2cb8a2301d50e062a485b8851f122414742c5841a2c1a070c489058e128c23f4039948a218452180390d8a0ea205ec299017900e651f8861148600e405d85050e722a5c2cb871b07d2291455e88db058a141439c8727070213942a183d1026d00e65228a3f10c2290c54b8597144618fc46d88611486141401c87330b7a2af407085430daa15942e487e481c3236c4308a430a0a1ccc2dd85d701c21b0c1d443778a86211a070c8db1486141439985ef0c86183430384d503e20382075c7b906ed0266558809881cb03940754831826e23e41784539990a320c6688cd313be1bec29c481d95f21fca075c0eb0a11028e25f85cf014604ea407c24b0492293436b89130c411fee3678a4e8feb20e435847e591aa07c446147db8f820c1a147c49f051d1f4605d80cf0e891bfe3a287430a9e2b6c37f47a3922629923b7ca430a0a222a1b8c21708ba0dc205bc0b7007a28e23b6c8450179130610184c08c4b04dc3cb86248ed329144f7854f0c551c8e47f87b915f51c5621f822908591b8e3cb86e28e1f273c1e04021852a0082384c69d13da0cea366c281086118ee4c880c08c371fcc57c87f68c3310f43d1459d902e0a8a27ac1350aea2d2223ec4af0539103640b87fa81fb0a3425a40d7835211f2060c96f149902f65058a6d15e62752040c8450102236c2c28a92811f29244058a84810f0e54489875b1499020638789a309ea22f447b87c30f3a023c4078803102e0a34040859d00ee0ff4214843f16722912040c9a3011e211447b87c30102236c27a8a1d142e22f452480fd06de031c3ce8803051a203c4088817010e282c09d80d710fe030405e8a470b6e29f4206459d8f3a200c5058711133a1874521894b0c360e543ad8a4c881b267452140d781b6221406b8a4b0b6e0b0c47140fd8f3a200c146880f1022205c40a88131416103403b80fd07fa10a421f8b391489103609d87d10ab2036c2e940fd90061184388861d01fa10341f244f5908a23dc46d87c30b0a232a23ec47d13a902062ce861909ea288c422859d121a1f0c3ce88f70fb602044d1880e8c33019c031870c8bf317a440d45ef9486190c2de42bd8a32268c15e43ef93420fba2c1c8ff0e450fbe48383ee8aab150c09b453f8fea1fe2156c2210db105ee1b6817a843b) (ReplayFast.packedGroup 6 0x15ec33786150a8614140aa82c1095a08840f881370eee133c30e842b131625b43f880ff07c917b6067828d084d10ae30e84bb0bfa00244b988a887f7024c10a8055020d0fde20581750691033e14686bf087610f455c843f148610ac06680cf0176032c46d86e314e626bc4058a45111e22b42a48a430e8614142568a6b025e18342f6893b0276051c1fd83f707c91b8e215843d1486292c3e88a44890b1d2c39984848a53063c3ab81ec88570a3429488dd11a610ac2f04529887a290c21d843f0d7e2914294843d148610ec5228875087e1afc51984770e961b8c0cd857b0a0a15242a188ad064914a6447819b149620e44f78b030ef621d451982c114be2c0423b88d50a521d2c07888f08ddb128c16c83128dc7290c5228a4b0a8e0b9452f46bf949e1afc1f946db8af6236c56e465591b6195235fc28d08a51ade0d389b68b77292c4698a430af6141415b87430a9e0c2c3c085bb0c1a133a313ca431496234c2bd8505056e153c3a186270f022d42358c38708ae09e459b46ab970a23ac2ab46a9871e10c2349c69f10c108ce1198b2716aa2a34123467b9952084465e8b828ceb290c224839e812f2fac498855080370dac00d8255012d19be1a788ed111d19962cc871c8be7157c44945a98e861dba098c78711a61fe2094c8f70b51049e28288db0fe5048e50f8129024e048c0988403067105660ac8b2716aa2a345db44b187a231e45aa840718be2eda16ac2d514950ffe2ab8b850b12317a16ac78713f612c4381419f8cca0ffa07cc00b0abe199c449819e800f293c30e85fd12e603e407d88a9000d037637880d901ba1be452d82d50be502ce1e880b28ca336945ac464d9b4a2d7a31dcda50cf518966d18b5e862328d41884603946a3642253c4a70621165e2538d90845b3374116421199ba08420bec17d196d02c60588cb48abf02c465b400b8162002a0abc1570abd15860ab85608aaf055c65942338466155a0cec233033905660ac85568b1b1b042cb408d801a0232186c06d061903ae2c680ea8bab185c312437d932a2f021adc9230c05066e146819a805301ac014421d8b1e0872090c121149102be16180ae831b0634527428f858e0a3a13dc63b149902de13d80b6863b019c1be42b184520ac207ac18f012a03d42ea40c586b60c72010c0c50041035e1ca80d687e31edc1f842f18f760bc219bc071066d060647d89cf1195056e525887502b6060409b43c18f7a210c1e046438f72242a31ac3950d561dc452743ff8cce0ffa307c1ff08ed067e5c7819e87ff0ffc0cf43d182b2067200cc9df00321afc1e846038c3e252a2e7c63f0eb6290a057c34f015d0b462a386e0810b0e3c0ec407980f2021416881a514511736547874e88d31f1414088c686fb01b41be84688b6f372441345ab887a10b227bca4d13da244c59c813b15f213da2d4c7b90229034e28280d28b3f0e6423f42fb84960bea2cbc6471581144614b82a313461444376446d91fe11b22bfca4d13d605aa28dca8310c62e8a279c7cd0fba201a277c0010bc1138e2ba875a89bb1a5458a84dc84b70a4c12d44d5915616da266ca4d0c161c020f9c74b0e6607ca25ec28112210cde03f8336890329143a184f2811b202c046447b889e21a2225ca4b016a092c25e4421872a099421e8a4d122620ea1bdc37b16ed101e638858903a10ffe4498b8e8563146c15882f8841f083c5cf43e7889a115452c40178502005a10ec84f04390eb62bf856087070d340414369909e1caa1a9cb4714990cfe3ce89a315590ce64898954863b08042258ae4862319bc33a89fd1b1d00d646d8587144600dc01a8a62861b23fc3cc8617100500461bc809304b20042123c233048d0b762c385a884cf0a5c354885c83d729343c1896503810016002821083d320a440b85011039079612f86d283a331e459341c1838229320e2ca4b01060c120dfc8d70b0219420a2c3950732260a09fc229084902be01280ae8243069c48f410d94b20b744b48407149d041618b831112121c2c52340c9819203641f540df818e1efc52240a78416085c52c409984522c62029c97b12fe296a01ccd8308b62e52017ca230999000647f80008053018c52287351616150c308856e80031084000802914ea00bc0298229005210840008a75071a00bc02984590e1a031c2cb87570a3212fc2e7813f0072029c04c84e3020a04343a680df0072293448e883081bf173406f883080a7014c21240a78e1a29d43ab8a3b0ee2014e45f8149106100be21080c7005229d41d680950a321d5c06580cd027e097c0178039149a07ac0f480a7148e051413384810956073445f893909de1ae421383c306da0d8c1b48053148613140e8835280531084063813f007229342cb8a4f00521e4c52789130eae212409085d7099e1b5c30e847a82431d5c28c85ce805300e45268a4f0842031c2cb87571092032c066813f04be00bc0f581e9095e25344a483ad0a321e4c04a84bf027606fc1868421018e293c0f481eb00720eb404a813f0f26165c3ab8519097e1b6c42485cf129a04ec09084af037e24fc526891304be00bc0f282c306220c8418e81c5067210fc014812f14fd0ce63c28a44861b292c4f5830d067210fc54b8429099205fc34987170e361924323838286731e14522430d867e0ce4186438390821ac2000c3e70842))))) (q (q (q (ReplayFast.packedGroup 6 0x290c21e80870ec20ff43ad803b0b1a088201dca330eae165451180010db22abc0278a43119e00ec58b82a9053e011c1d883b715660ae40458764809f16341d440358b0e013c1ca8051009200d452588391446291432286c30d821272028c75b1485013e522803514961a5451983d5148500d62c380350282291439a86c50092288c46d80370e5500d652286c50092288c35b8a7300021afc027828b026a013401a8a33148900d6521843d010e1d843ab847b10c20ff422e80510eae1b143a581ff039e03ac323803480a307e4105858d148604f43628a230002088415683a9155e2c5c10488cf025a0ec41db808305520a7c139826a806b07c401a404f948a28cc00784e3148501265228103009e066c1468049058613bc0008a2300a2290c2c386b714e61afc04380ff019e1b1439a876d02260d1c1a688ed0586290c1b58091081601e41fb82e90a0e0c54189804702da095424d8196822704cc02786b7051a0dac02480010586288c35f80511486021c3b6819b0e6a1b1408184ef11da161c067813d009a276c39387570b1a051c15685430ae2044c2d841478e6a1b143ab858d0e56088415681f10eee1e242b84133901615d42e781ee8227141c0234103809e0a3402482c309de0d1c1a6836b14461adc35f80511486021c07f81fb148a1db4081809108160ba4189849b08f62962081c04f0d6e0a341b5804900020b0c51186bf00a2290c0438a450eda1b140fd81e309de0d1c1a680ff09c604f402685290b1a11ec156808314b2074c2b8404f948a0a340248a4b11ae20e435f80511486021c06786c513de1a6c51189d7016a1aa2024c051148629f408184770e9629140c9805114860a34024810308ee080402580ff06d60b0c1a28347009e126c23d8a58809f0144521810308ee1d2c53e8a4500920a341b5857b05860d14476872713b60d1c35f84ad040207b40438705028e05440538133141608e43ad81d3030e01342ba809107ee013c18c84fb0c3e18744c28113128d061e0de8411082a04e44c28186837b20ac0db81d713260c62099c0511486040c23b820106d60a341618345068e01240f68151014e04cc0a38a73062602440db84f51056013420985708327292c41c88d70a9e0d240b7ca451496153c4f7850109f61b82089c11302750546146805108f6290a0a3c28d0206014452184770402012402580ff08f6020a099c0511486040c23b8049051a0dac16186bf095a08040f6804b010e1c1407f8147037a013c23d8082809f013c189410380a2290c06680cb09c5013e50585ff063101260288a43034a012406684e2809307345f58ca9148a069c0d281a3035201445218a7d19ce1c1471e86bf010e03fc067836b051a11dc3a581fb04020f9453982c3163626bc1a28d6f009a15ec476834709ca1c9c0248345148a069c0d482eb13de153c41c89d916b610a42578a0b0bc60aa418b4049847a05d42a182bf18be05dc5eb82330abe067c4498b8f094e36e41aa8cb11262055c2bd84e503aa2c346bb86030e4e11ac52184af141615c465e8dc9029a04b42b0867f09860b242f28a891ba216dc6f1824d049e01245058a07081e3a1c2ed85dd02a204cc50b82c51cba2634081404989aa141c0b7804f0092064c041882b14b10afe15f85db0b4e1774043899f09220b0c214847b0452020c19a82ff0c3a187c125813b03e223443fb42bf8af6135443b842908f60aa40418a59062a126c2b98095063108f63a58a45051a0dac2bd82c3068a23b439381a309ca06944d7804d027a0144521820103f606a435f80870e0a03fc06785b90602176c2ee850710ee12b415f88450442187c19a84af136a15c41cf8193047a10a215fc05114860a3435f84ad034606944d7813d148a069c0d480870e0a03fc067836b057e0bec5058239001210a4106851b0c3a187c09d86c7128d0bee1b580cf01fe0b0c1468429089e0aa417d43e5948a292c3b489ef0a9e20e446b80f1069214045b74335948a267c00488630bfa2e8c10642fb81060c520a8c4af080615c40a882db810629640e9c1d3082620aa15fc28d13b210a42578a0b089e08f61548b90839b29140d281a300a2290c53e836b051a031c23b874b039a01541fd89ab0bbe141c46d857b0b6507362ba8533135e0bec11e4051819e014416f40ff8952085c22e817a81cf13fc1a44051958a014420585750d7e03fc525828d107204f425681cd01cd09ae5b68138839b292c4698335039a292c3c082b7148907360e6863f14fa29142dd854f160209aa0e6c5050af6292c46981cd0eae29f43138a4484d7193c4ac41cd839609ac267862e81cf292c4698a5680a303fc52588d307260a341c8899501ce17840e6813d05b605d407f8a4b071e0e5406786bf148a1a5423b8051132a292c522869508ee1d2c146883902ea27bc08885f506d606a44cf82bf01aa25640788429095e282c45e86070276117422786310406038c4d381fd064e0aa449b8b87061d01460f6884b00a2063c10a821716020a34256874b14960e441c9883902ea29144f781110bea0e3c1ca836b057e1ecc06a895901e222f44578429095e282c135813b0ba2113c32580950406038c4d3832712e9039e07388ed02ea0cd4282834881ff29140cd82c314e60dac14686bf0e8617b41ca83870726265458d834511da14141fb8575027a) (q (ReplayFast.packedGroup 6 0x192c23983a7074a016c18f899517222d841ac825f012a02440db891b0992043409e8a7f151e182c07f813682471b240d7405f851a0b3c39a8587055a1d5c14886c516262b043228371000212d43248a4311b6293c58f847b115a2ce45268647131a261c4f6847912820dac2778221068e0d3419c81230c9e280402f8ba11722150c0f2464b94b21314325464f814e2e7c52c44eb951e0584275464d86e20a34167831d098a1d1c52c864b869a080457243b3915a0eca18ec4830639191e14680fd0eb62a5c59c8a4e8b5316a4521437f8a860dfa31fc46b163918e62358680803f292c41c801e839b24c45f58bd719620c140e643438f720d0c54b82668c6f23ec3ac462f84522d2a313c8f510f2106c4c146259492289c3d54597899e25cc31240478b2e011a0bdc45f02f518965cc84ce8c3f15ec0f14615951200ea2f5c5d90a1d14be42787228a1f143c297436586ca17aa2fbc0130bed13f62bd84fd14b517fe3ae813a835f23ec42281ae8bf32b1423083fd16221f1432a45f788c217b22f8c83314d915a605884c08a97239c2a585d70321018e03280630b0a15a22f6c28b07f915162c285448bd70d1c1a245578ab20faa2a2c58105310eb62c08544807737246de803b0aad0cbe5eb83ac812f2f5c04b432b865e0caa001ce3d149e37247168003149904b65c188eb02590eb65f58931075907861b781e0800700ec6de8dcd00050fc61f88dbc8bd304ec55f85590afa28b41d045e591ce14040f484650f8a243a2abcdcd0aad146e4d18866883311041f3842e86570cac0ca40038cc628f43a0869909fe0fdc7268e4f044e10644bc82fb0006146a096cbd7025902ae47f87b9015508f6161823c8bc713141f3842c87cb360c1f245d18cb202e427445c9921e10dc5c945c38bae16e22dbc5190af623fc2db45bb879628922d3ce2d0b4e292a2dbcad715c1169e2358681046e02e42d3404f833a013a2d9c84d0c7105f60be88928b4f38fc5278a4d1c5a0f2c274449d920612722cac54f0ed5163e17d82268b1b29240d18aee8ae335dc1fd803b09fd159e6e68b1d0aaf02e411b84e88aa310d4429453b8b1e2a42199c1571619029624480a5148d0a960a782a481ef181c07b40a59492069c542409f813e0292198cdd91bb60cc419987e2860b05643f480b28487090c18244e58d32139229ac50f092d146e50885351c6220b228bcd8308b619da27fc663147a13a6347874109cb0fdc72a82270a6a0bea120cddf048113864cd869089bb374434144c39ba23792005c00b0cd11306005866687ef3a1c34643f59d0e0fd217dce870cbd09f637980570bc500b63ff83f6805700ac016400d801a09f20b7cac902dd05ee254817a84130bec52241b98e86082207fc5810371007e07f8a4a8037007c00d430d8d422922148c7570b19023605f808c80d701ac186404d852201320abc4b102ad0d6e1ad8a4e843b1b2c10e44b18466155a20ac38708b21052059c0b3164d12b63b388cc807335bc01c449d881a1ea224bc90305f103de04e872901ee04ea247c5030081099e46d8266814b02942e141978bf217ac0cb44898b0e1cd451186c50e46213c426872a88e3292c41c8702887322a426a442b907227a21afc439091e0d7c260441d887e10f4464441588761b32208c43b087e1042111c2c3004a238a0bdc22302f506d63c988110369104e6b78d8308b613a2208c8d311e100e66bb8038881720443c68808880f29344fd85f70dae1382156c57900ee0ab201dcdc9007509de1b5827715c500ee32e803b1ba10fee6e486830cfe37442358db7041500ee312803b0c990aee6688cd3066e1bec15d43db852e2a0409d43219b061a5c1ed408b81160c8402143f7854620244848b6287e335e46c5893c87cb116c5b2433799a60cdc66843db88b617921dbc8390ace12ca1c4c425165e0ff41ca81ea866b35bc5b4855d0c990c7624b847e863329fc373895285ff20bc5d542fb8dee183426d42a987120aa2175ca0b158d0ba61ca8694858b141c38c4023804619ea15fc727165e1c9215cc925124e14fa156c07d0b91064e65e819281cb0394394813a85530b3c2448a2a853f2e3432642738b0e09ca0c3ca4b1066061a139ca2303c509ae526878708e1095621f82de80332c3400c867a841735dc1054193970a064a105c603008d06b61c781ad0415036e06d88fc84a31a7c54b41ad835a0382126ccbd198a291c28b822d003232a45c1423d85020d2c269420b871e2182104c6130ce107fe4c8812683f30e5445041ef883a3974128407f80e201dc03f84f682071edc08141e3908a04ca0ebcc710092154435541cd8092033e6388beb17ae24c42a880ce837b1ef43bd831c832f17a44ff85f11035064e662867a8027004c00784e2830f0f6c525416d8af626c20a8c2c70929051e21e890e805b05d4016856d069104ce46d86428203264446f406d857222e2033c067020204ca033c06700d601b429d41018202291c17283f114961adc52641339492161c5118a450e6a2c4a096c5611261044e315856f0e7a16e2081c77d0cc103fe473892c819f2fac31b86aa80f339344c08e4e80a3129401d863a809f08cc2038c5e809331c425840478bca194401dc9fd1b1500d600080490d7e291401a81a9034606940d381e3051613745118a4b135e04f402687571466) (ReplayFast.packedGroup 6 0xb0c46c828d063e0c6c262890e80e704642678a4f11b622b409d85590e4e0fac39f8749120a189a038c8ad125211843a582be80db0b0c036402989f61fca00fc01f144600a2037c06f00fa2cc2030cc5f0aa501763be87a480b7105c4bb8962803f00a45228a47003e27244e689b900b601744dc89cd1392016c52486b7137227344e4805b071e01c202ec05d1485016e526861114fe03ec3d78ad30c51007e5238a49003e016c35b88db035901764db8a4b0dfd016e522801f0b52293200fca47005227344e589b91492291400f86b700b9007e01489cb003e018400f8a45149a291c01489c913722ccc11c805b083e293c1cc84a100e623e43a6860b06a61b9c3e487c7099e22f426a406191b615ec549405d887a292c15b878111ce153c0cb84cf03560644097881e80b7291c0148b33003e291452689c1139203f408c84cf11b623ec45e89db0ae60ecc2e285e8803f114c5228a4d148e00a4599805b003e01742be87b9005227044e48a4d149e268c37484cf148a27344dc81630a92044c3a581f5031e2d0a02eca470052291402d8a4d003e27044e48a4f13461ba426780670ada061c2a48918803f291c0148519148a007c4e689b9073201742be8343058e128c2cf848703060e645998a49009601bc03e85490bae2c843a581f5031e085c07a84bf0bc6242418d86ec80bb0b1c251859f090e060c1cc85191492012c0f68217036e178c03083630f722e4447f847480b72ccc526801f058e128c524804b138227241b8828d06d603f423d8a17143a15ec4578a4f00b601741b38b61130a02541f641ad94ae290a0d5ca4b056e153c47387810bfd065e52588e70a9e15f456d856d02de16ba0c5c5490b85045e52686eb02761e0c08b40ff93fe152407f416b859214e42a940ff9c9a065c1d783b10321018e0318a4881c31a940dc4077869a080422340418046162429c8c5f066500de45484fb09a900a62298a45008200a452185a9149a0e3c2c38745148e03845254029948a010401b86c511de01dc17886c50e6a27b400f86110052293c03f89b7148d01de526838f148e128c4db80ff08fd00de01b8273008100a6147802904e900de52280410d8a1cd44778077008223bc1788a450e6a127c2cf849102d601044778a45003e291c01b849f0b3e121c0c183990e6a089410c831b0b0e2c4c2f180c7041d00de3dc8041006e23bc24f8a45003e167c1cc86c50e6a15e428c875702922b040c58491073229140a085430226098c3c1812f0a7e24ec128418b8e1a1df429f87150faa28542058b7f12b505ae526828f1496153c47388390dc212e203bca4f0b0e019c03b8a4f07ae20c439a8a4f0b0e150c2dc8913003e27b44d186c5055a133c1f78a470bb2176c2ee87830ac606b459c816b138a263453c4077949a0e3c52384a3136e11fc52584910a9e239c41c876901362dba020ca45148e010452185a9149a1bfc4db8a4a808301045278a47148a128c03b807f071e054403840778f7201045278a45006e291c5a782d9094601dc24a8a4d00ce058c2a485d7030e1d2c2b681f50afa063c5a141638a32058c52741878b7215dc2754163934614441ed889703d101de522801f149a0e3c0384041948e29245228041148616a452682a914961bfa038ca4b003e153c473883913de1bfc526844b02c5010616c8a47030e01dc03884a1149229141cc818b0b3e12542488a4d0c221c8c01289d1152e01044e98a4d15860c620c3c61f0f720b6401b8a47169e14642508a49148a0e642cf804b0316060c24381ab0a92175c0c3857d0b721d2c0fa818f042e03d425f89090dda0c6c2f14187948a175c2a4856d0af616e2039c519120607940c382cf092a2934081849d059a01cc28085d90a1e19cc33e86790a8213b20c3c903003e061c526807508190796037807d0bd106ae1cc8297036e23fc4f9418b85b212842cf84910732292c00f854f11ce20e437f8a4d089610f40d58431117e15b40c541b7804a0f0a0c3ca4b11ce061a0c1c4830926167a0bfca490b562234430818302fe0a540f680cb09e9062e0b783488293204414b84cf0701043628085ea803f292c2a7801e81ff292c248826c80c7289c10d81ec80bf3724235818a806f291407f8063021a0f545228063006e291407f8839149a1c0c523806300bd04363198a4280c7291c07f8a4500c6290c3a188e70a9e128c2d48a4d075a2b7c35f815113de0b0449b4063963e018c07f816d148a239c41c854f149a297444189ef0f0e0bd407e8a4f09ee140445683490afa15b2031c0ff148e29140318b1f1499018e58f883913ca239c2a7892d058e2974191831504ba293c48984a30086025411780631072239c2a7892d058e2974191831504ba293c4898a490946010c0488259012a08bc3c3828d08f614ec02d83470bc203344ca84c902920b7c1ef86d280c7018c462857b123614ec1358137120223cc4c68a71099903fe07f845281d7236c10e85d703e2135430587cf0f921f9a01bc57b0d8a1cd446d803701d61caa07fca4b148e03fc4db8a4c81ff291c5228a4b00be29241b8828d059e16a407e8b1f149e012c23d808711b615ec4ed80ff0472048c4a140ff86d6128c02d805d068e0d9c5b088e504be096404880cd1236265426481490c8e152410e85d70b59016e251836b1492012c4f683710c9a))) (q (ReplayFast.packedGroup 6 0xdfc08c8053143a044c521874311b6034c282837f0b620b040f8838708ae03fc32081c3059604ec550842c81ff282c422829901fe276436a830b087e10b208cc6bf0015044e46d87430a0a0dfc0aa88750532046207fc6df04aa0c2a029ca43058206ba015ca49000e291c42288db0016048c009875b072223ec07f813d09f629a42898135132a00ac29480530742098404a8a2881ff007c003857b023a04ac42285bf003e001c2bd811d1492002c46d80fd142e28740438a470246046462f8ce71ade2f5c0ce85f9009e157c26083bb17d624c40eb8521171e129c638875b13b603fc1c880131cba282c14688bb132a044c1fe847b026617ec029807b1b720804654823b06aa32f46bb860317d6025c096893117ae05ac19a8b690c7236f431f80728233282c4d68119112a1e6c2cb898280e71174146893117d638f46b78bd708d60b0c2f081430c5e01ca0a1c3471c5a076c11b81f70ba101ee6418c8514f61ad4357807b041a033a099ca0b07162e92095c0870ed904760058a4f01fb0e1c3ad40b3949605bc02dc54f16e900de5eb80b2800f03f43dc8a470016114c47f8025006e2c4450b8a1d008e293c0038a43173a046201bc453006e2ccc5234007949e23fc229857b0f72236c5248b3310c210f41ca839307221bcc1be8113021607b42b6818f0f4227dc2ed85dd102a100c0034047804a15ec4ed88db070e21845218b3b0e861414069837f152e0c9201bc11d0e4621340958beb023a007c2bd80fd0b06292c2358db90e4621342978a4708a6009447f89db12621ee422d8d830016339c5248d6f17ae067421e8a5f1346146462f89f701f608cc258829713fe0f342af805b0a4218742608d770072079c5c78e5d06ea243c21380370c06011c33b8e3d0726129431c803b132a38b4294856d13da24bc4e1802682570464521411d948e293c08e800b148e114c0128a4f087a243a08ec453004a15ec29789db11b6290c3a1850501a60b4c59d832481fb002c07e8a430d7e236c3a1850506fe05542bd89db031626b42ee812b1622287452f887512421ef43bb8325099e1a942cb898b0c3a183408e84fc825703f4521857b135a1d0c0c589db003e002c35f88db0a0a0dfc0aa8a5f10ea2484426832515fe262c25d41238eb6004c1c88b2281fb03f4229411991b61d0c282837f14bd03f6523802506d6002c524843d0096004c1ba83fd08f6265422e847703da014c10082c301060d141a380a70936074c18984d7012203f2089c43d0a92175c0c58191025615b2082c387071903f602689ae81d720e44f7808713b102ce020893080b7339c5eb8beb165a12c4654802280a7292452588e70a9e20e423b856d032e05bc18040039ade35dc30183fb14961bfc62f8db71c7a293c4988e2d17ae014c0018e4d1c9e016c5b440539ade0fec6bb86030ae213fc5b489311b9235bc5eb8a4b1b6e1bfc1058c5f0f5a0cac2a94037949210f41ba817f0846212a013c61110ca1422005ca4d003e009c4898a4f072a291c005884511b615ec01b87b911ee03d42df81e9142e28744de830d0472146434e80fb0d0a13ec16684d50bba176c45480530dea054c012887107862ea201bc38d08ae10943e28654804f291c00f800b108a293446d89ed0af602cc00f800b0af601445268a470af6002c00f89ed061a276c47d8027003e29344f6800b148e0c3407588bb143a285c1468a49047215ec4ed88db08ae0e345978a750a5215b431b86eb022e23844bd897f006e0ad2075c23902460cea013ca4f00fe0f04505829d004e2a3c28985e881671ee447b810301ea16fc0f48a17143a0c3411c851901f61a14166861104a629fc4bf88a916861d54343836113ed014642288db149a27b44ed823902da19545348a17143a1f143de80eb03e22a3c305829d14fe282c5018a4f08ae2cbc1a986e70f9204ec37284d4801729342d484710af6291c025800b1226293c25583950f72114c47f8519058600941d58425088610dc22a87110106097c0828317067a14a2005ca4700a215ec22988ff0a320c3401280fb001610fc597890f0452293c03f89188017007c0288e5d149a27b42d48a4708a60c3465e8beb004a24c446d87b903d2116c6c1847108d637247158ce71ade2f5c0ce8b3911d2099c2568a4f1c7e0cdc3f58787121e002c0598db9077617cc33b8b8f06aa104c33f87ad046e13a402f8dbd0072064c115809718be31c40b4891e81f7062c54e84be80a3293402883951226293c22b838d084a1f1447f86da819f009c14e407193b629344f6872500ba03ac36d405d91e624044ed807f11b629344f681eb0e4a133c0c5821d09aa1cfc3a484fb083629fc02e81c080a3114c52685a9148e29242bd804b1cba007c238846b1b92236c4f68ce71ade2f5c0ce830d06d60a3400d82c308f601f45278e3d00fe01c465e8c71009e033c04b817d01f233145c78005094e35dc30180510cfe23fc28c80fb165e117415583150646020c0da82011532134207dc9db12622fac52685a911b627b46b78bd703d61c9407d814b0b6e01842ae40fb949a0f3c03f89db08e211ac46d89ed1c5607ac39284cf0a92087426a84fb127a00ec6dc88390f0e09ac1da814306460c5203ec28d08f60b0c1b5825d0956115c487831500fa110c10b878e81eb040c42281330b0a1604547870880fb) (q (ReplayFast.packedGroup 6 0xc22d8d8319ce35bc5eb819d0056317c119855f09820eec33b83550cfe290c5248a45000e2fac596893107fe14845c78b2b0016293471680751cba10f41ba8a47153e068c0d28ca90d3e26540a387d9006e293c71e8d77007200ec7268e4f12f21ee42bd814913ed002e525846b1b92000c6dc8ce717ae06740158c5f0466157c4988beb165a0ffc2908b8f08b6360c6b784c1077619dc1aa867f1486292452280071cba018471585bb00ea291c0d181a519521a7c0a3803711b6293c71e803900161e7c3dc81e900b10186525846b1b92000c6dc8ce717ae0674119855f12622fac59683ff0a422e3c20987ad08b6360c6b784c1077619dc1aa867f148a08dc6548037007236f402f88db00bb29144f68003000e06a43dc857b11fe07a402e84e91c7a38fc4898283129e0a7202ec519148a001c0d48e4f00f223a42a484bf0192062c390875f110e0ae202ccca90006291415d82c9197a048a015ca450056150c46d888e8057001c52381a9148a00ac5268003148a1ee447f8047149e01365ce8a5e80571d0c282899113da14dc2a1802b11b60ef2015c78300b9008e4c8850511b61ee4069887b01c1006e3dc81fe8007000c522802314861bfa001c0030cda2912001c0030046291400d8b1f05d21d6a00dca450046000c2c38007035229344fd805914460eda001c0071492291c0d38a450006008c0d4802b087a03f400d402b8006001c5248a47034e008c52281a9149a013416a8a5300fa293a00dca6f05d6293a001cce71ade2f5c0ce8a49000e291c6548569077602c40118a450dfe317c1198893171e129c00d8db706aa32c472e81a713de2a7c0d2854f11ce20e42bd807308e204440598a4d03321d2c2fb802b197a138c1738c71198a030c0668b0d17d637ac001401b8046239c41c857b08da008c0038a49148e20e40d181a5051629144f781a900360b0c03b83fd0eb611743d984af00c101de0038a49148e069c0d181a50516008c41c81a9148a27bc2598a1d142e0b0c1b5857b153e153c5268787134a01f41918a4f062a03ac043857f04b228045d089950fb101ce2bd875c80bb1df40704023804619b452240238046001c0d38a4680b3001c0d38a4680ab244c52840238046114a028cdc908d61eb2026c57b149a236c52280070352211453483770d3a0142011c05d149a01640118a45000e06a42de8a23108a0a342e784b30eb6109c521841d0dbe0bca011c05900ba29340038a49148e068c0d2808b01fe01644228a4b00ba29345248007148e068c0d2808b149e282c3ad80d7143a22f427180cd148a2a7c3ec804d051a0ff4043807708f636e46738d6f17ae06746548569077602c4562804f11262e3c2538355196231c472e88db0226062c4ed807b18be14b40ea8247004635dc1058639197a2e0c1648b691b7a18fc1b5805500e503fe5218a450e86236c282837f149e0b040f8857b10ea060450e81128117115c2f6405980ba293452280590cda00d45234059949601745268a7306d60b0c2358dc911b638b41468db9148a001c6b78bd7033a29246738105149e38f4523880b153e068c0d280cd009a32a417385e1126215ec058856900b20d1c4ed83bb0a5a01545f58e5d158a31c40278893171e129c1aa867f011629242f6844f08ba006c16181fb14b2126c030408b948631742c4853d047635dc301861480c3022c08b4055800e2a7c522809300aa041c43b85df09a901760928a4513da0a346dc8a4b000e06a45248ce700fa293c4898a47053a2a7c0d181a5095e282c65484c7003611ac161808b032a16a423d8061051a292452285a908f60b0c045801b000e2a7c2638461158a10a42bd8189165e0e24221805d018e2004041899880bb291403f891311b627b400381a913b601742678725135a13542a4806f0192141c390874b02e5018608b8061018e134c4008383133101865278007035229144f68913053a282c6e48d6f17ae06742b483bb009e31c40be8b8f094e0d5433f8cbd1962331419782111aee180c4988beb1cba293c00381a9148a27b4489829d141632f41e78e3d17ae38ac01d8b6901fe0182092c007148a06a451185b30e6a161c4f6828d0966213c3954117851a292423d82c300ee29cc2718995009a178423b8139068e07ec16d407d9492291408b81c70b52291c03e81fb08ed045e22b88db148a27b41468007035221140e385a90e0a109459784b3072a22f445d872d148e2a7c3ec806f1136045a070c6130e861e2c39480e082472f5c5f589310ac1047623580b88233288c14880aa800f001c5118a45052202aa005cdbf1b92082c3d6800a815b19fc2b3400b815a195c32c824f0015001e0038a4481ff293c46d89910f7216dc4d1812704ce1ff40c6400b8482002a069c9910efa14aa015c3870eb5007e53a84988017119c2724007800e007c20f88db0056290c3a1850506fe007c3dc80070016293c2bd80d3070e059c029878b0f2e276c28c83250e2a125a029ca430e86070c47b87b9052e04a41df8ad10f2e0b3409b86070a4d00ae003801f083e001c00f88f70f72291c42288db0016292452781250af616fc0f18a1d166601d430c89f7087a0e1c4ed85191022204c40a8375121e1a4c55f837d068215b429487630742176c04a820d145205d4076401f803e001c46d800b0af600ac52187430a0a) (ReplayFast.packedGroup 6 0x29142a788d71486000c00882c7107a2c7c52689fb089617ba008ca43148a000c0828a49148e15ec13c854f11ae111400e802b072a0e3c0218a431492000c2f7827908f6069c522874b0ada137c008404396ea026c37787ed080d004652481a7148607d40c7845d0006111446b854f04f200ac1c78a4d13f60e9c00883a5072a15ec0ee84a3003a20e422580b5018a020c02180950122022c09a8591025e01c440787ed14ed00ae0d384a313de10c441c847f0056112a082c105148a153c39a88d70b0e168c4f786c504da18ac06c801d13462462082ca450a9e235c52380031492069c08289b7071e20e44f7844b036104165218a49148a29344fd8105148e15ec0d3801d134629142a788d70006137c28c856d0a521bbc0768918820b0074523891301e723fc524857b034e00744d18a450a9e235c0018839057a005c00d89c1139a2aac37480f3074a0e9c267862511822a743d040ff800209da07ecca90ad103d652589fb16960a1a070c61d0bcd037647b833e81b7161401040779b062e0403b400b8276133c005409f8d12254c04f851e81af175c2ab40d38af60b5a023c0470ad60182068cdcd059202b2059c8d70b020ca40df401180222c8a056cd8307e1028626784d10b6a063c3ec408d82220282045c5d90a1901f652180030892235c2a7801d1182064403e873f025e1ab40dd85e680fb235c46084d50e960b1203dc525159a072a015c839005501e63a1863080ef116c14f404188b6010203ace5507e901ce72a860480df39741fb40339cba00ca030c63b09b901761aa84dc80b3129434040478c761a02020cb8d1b7d00ee1ca8426807306841f24037806e0102013c0271489003e22b862e801b003c0064015802a023201bc01f07fd00b60cf851680570bdc05a402993c6280c4f04023938e1b2c3648a8f0efe1752010c4f90e75007e182804e803b114c5278003003a293421d8281121d00762298a4f000612f42d48a448037000c48888d7002d001e3a1850511b60dfa001ca450232001c5248003034e291a005c54910da0642001c0070016007452281a9003e290c3a280030a8a0baa001c007003e002c4738a450a9e27bc00e8a430a0a1d0c0d4815f091616a4526876b149e0e1c001801a803f001c5248a47034a068c005801d106629144f781a9004600a45248007148e06940d18a9f001600744198a4513de153c473800303521ee447b802114aa1a7c171858b143a285c3a5801f01e218ac4ac8a4d09b204bc03a843d070e1e9c3ff812915ee0dcc10380dd0a0e14143f082fd073e10143114021804227bc2a787870bca243c17f843f087a0fe2014ca4f05d6099434f85451549008e2a788e7087e119421e8501149a1e1c4d283f904e1008642f890e803b002c00e8a43148a1bfa00ec021149a10f4001801d134629240038a4703462a7c522800b13de153c0d4845306ea26543ec80f112b204bc2bd854b1231008600180070016007452281a91226268c4f7854f0f721fd415989f7143a285c153401d9492001c52381a50346293c0108a4f1492001c52381a50346291400589ef0a9e239c3c3801d0126114c41c81e0803b293c3c38a4513de153c00381a908a6146434f890f087e10f41fc878713de239c41c87b90af62c1447f801d01b603442e94021949a0e1c34984528017002c229401f8afa1ee446d810313da2ebc23b860b0e962a2c28485a109b2186a00dc8f70f72045414b8715024d002e001800b0036293c20f401b8036291c52285a9149a011a00dc00b0006007c5238a490036031c23b80070346069434f890f087a293421f874b001629140d48021148a27b40818007035215240378161175d008652689ed11b61ee407a801d143a285c44d861101e22474284854309b200a446f401f949e107a00ec7b904cd006e522800b12622fac6dc8ce71492000c0038bd7033a291c0d181a519521a7c058801b000629240038a470346069434f800b003a001c52280030016291c52481a3034a1a7c54f81a913da007c21e83fd06ea0eac4878229132a293c11881df0fb21e7449589650a6a039200fca49000e291c65481cd197a33147158a4513da002c00181031b72116c6c18ce71ade2f5c0ce8569077619dc1aa80b10a422e3c2098e5d149618e40d181a50d3e2a7c11c893117d606a446d87b900aa07a45278021121e10fc2108499003e299c41b813d11362b5409b402198e20cbc011821118be00e40b58dbd0f3e18fc32c8237023a017200eca4d087a243c20f8a4e8037290c62e8233165a12c40ab8893049a006420980391b7a00745228a430e86141400381a913da14dc4c884810a920f8414b801a803b008472e8a4d149618fc6dc845b1b06339c6b7819d0ad20eec33b8355070e1dc4638841f0b1214f43cf801c8043107c527401d8cb2169a005cdb91496339c524800308b6360c52280071ade2f5c0ce8dc908d60b0c0158a4318be08cc2af84c1077619dc1aa800b018e0dbc46d87b91cba200452381a3034a024c23b8ca90d3e14643a58201112632c41b28b8f08260074049836f044a172200eca4f1c7a268c00e8003149e268c5228007035227b4489829d095e0b84016818d100622c459f401d949a38b43498575004200740568dbd007232f46628b0d0af622b415d401d881e245c254801c8017292c2358dc91b72)))) (q (q (ReplayFast.packedGroup 6 0x290c04380990be2118c4cf8009142e00e430e8b4d0bfa165c03e403980020a1c0468a9d039100de0168a4d071e000c0158a4514962a5437f8a42806700040738286805b000416a8a4480570074000841e803f08dc003c74109c2007a000ca450cda114c0038003005609e40008277019a032c01685a9148900b65848a4c805700045218a4b11ae295a010c8d701b5007e03980750b1d001e522801d0002290c1608b3b134614640358007026d006e46b8a45003a15140108a4513de153c3a1801d12420a6454780f1016500361c983910035002e14d881904f90006522866d0002003452580030016004c5398b1b08a5002e00e89a3001a292c0018a450cda00041248a47088a15ec47f851911b6046422987b905f20a041a581d906ea27dc3c983930fbe20644ca84d5053611dc2678045060205340364005940e0022000ca45000a29344f6801d1226291c0068a4b0006007c13c850b08f60abc15582a108ba00040498ab3095e126c4cf829d0d8a1efc0258a61040229640418357070a03ba000c01f148e114c001851911fe15ec28582ab055e291452689ed001a292c222801d058609dc18a80010646236c03f89db036a13dc07d80c90352002a00fc453003a268c52683cf1c5632f40068a4b08d636e45eb819d195202c452280051b92000c11e8beb1262146400f806b11261de40158ce7005a2e3c35984bd1c7a00cc0918c5f05822cec2aa8ad8806736e452582110642014411b868f00de089c17d80730e82017c05682c919a2334c19b86fb123100ae2bd801d14461cd436283690f4500460018281088a20e401d89d8801b00340198a450006291c008802b144619b40188a9509c60e4405f8532805700140018011001a0de45238093148a27bc00e8a4d122620e434a866d0d76142c155802b156612bc42c899f151e0a24530402b948a11c452640118022114a00dc80b16450046522866d003a268c006836f00060a045238093000a00cc52289ef0a9e111410a80df047a031c41c803b11ae14644ec85f5095e1a5445d88af05ce0a8c401874b10d6097c07883c4801b00345248a23006500362298011148e084c522848913de153c00184450502046c214801b13ce0e4c4ca875111ae20dc425803f001a0d240d481790cb619d200dc0331176235c0018281117a0074008802b148a16744fb807f00862462008c453000a000c2228281007629142a78a4711ae20e434a857b03b22c64008836b0556013c526837507262c6c4ca84770e9605bc180401192622fac6548a45148e2f5c6388097000a00cc0018445003a0a0401d869519ce00dc41c801b1c7a076445d88ff0af6285c50e88d7197a14644d189ef0a9e0a0c3c9801106ea0e4c4ca80a108ee1d2c07880ed035214a2008cdc919522f5c5f58931003e1de40ce80b111260cbc1168d830d2e0014522869519ce007447f82830f26268c4f984f1059201dc2b4823f06222e04030857b11ae31c40018a4d1c5600441e78c5f08e2014411b868f00de089c17d80730e82017c020803900860f32027c83908e20b0c18a83231349010e3ef8a768067001452289ef003a20e421585310f861f04547402b800611143794005948a1224524800500561adc523402b800a000c1c787b91496235c36e837a800b29142bd8005149a184c00e891313da264437385c712ce133c4d64005948a00142448a49148e11bc0158003148611141cb838f0d6e1ee452588d70a9e27bc41c803304fe0df2015c00300560a04229402b800a290c001859d1486000c52280050912292404c8a4d148e010c16381a713da0484100874b03ba15ec0158a45000a1224001801d149a291c48981210e9615ec46b854f00b6026c37787ed080d00ae03383a5074e018c0b888ff163221bc22f808308e602240158175009d019e4508002805700ac4e689d30f862292027c8ff02ca03c406489188087000c52588d700861f14140883916ed010e5238a45000a12240018a43088a292c46b854f149a27ec01983a5074e05c40fc80f28067292c2188839089500be59d802e800b2914002866c802f29143098743003a136c01986d70c42171c4c485b91152047c37a86c7099d001652384a30006069c0028a4d071e10ec0a88a4b1072292c46b8003002e109a01ac57b13b500ce26d857b01b216e2002c005148a2cec0198543005d00ce52289ed0c261d0c015856e805f00740338a0e805700740338a8e8023153c46b801d13461d0c2db857b069201e406984070ca601ea002ca450cda0074522802b148e001401a8a4d07ae000c0088a4b01fe1d5c52287350b0e1b140e7864904420ea2015c003000a00445258a43088a292416f83a5074e2c6c2294005948a19b4523801114961adc5268005003a29141eb80aa800b00744d18011149611ac6dc8ca917ae013c65e8779148e31c462f8247148606740588893148a37240018a4919ce069c35b8b8f000a00b42bd8a4d1c560c8435983cf00a208dc01583a5074e0e643128e3d17d6048c347893102d602b46e6805f0e8201cc019822703de39444108a111bd6137c2b6807f03162462015c003148607642294011948a19b40088003020a00ac07f8a450006161c46b895d0fa600ba015ca43020a000c2f78011148a09e4015838f149a27ec0ae854f0e6a235c1d1844a80572aac0014011820a) (q (ReplayFast.packedGroup 6 0x5647f8519173a0a0c3c980148033184c47f8519060e1e2c37e8aed0b262a3c344401591aa005200bc5cd026d0056151851b0145004e52688750c26292c4f787070201001e65e8a4718e2290c62e8007176e0062007c51911ee037425b806b026e23542ad85ca801727bc2a6821d02b5001e0248c71148631742c48bb712e1000e24480a5000e292c4f78a4708a602ec54287530b1a069434f801308a6291c2448a7d000e292c52180bb001e163454281a50d3e000c31a82ed06a21b741dc800a802720e457e400f88a6291c24480bb0b1a2a140d2869f0006293400783fd030a19aa001ca470912114c53e8a430026264405d875304260b9c0038a4b13de285c50e88bb0005004e0038a4b1072114c5238489017629f45218753000e292c4f788a3115e22ec06a8453148e122405d858d150a069434f8a4d07fa1164114801314fa084c173874b1486001c5258a4f05ca27bc085860d154e297a009c453148e122453e8a43000e292c5628737149a0e5417640118986004a003c453000e122453e8a46800f0294244845301761d4c0038a4f08b2290c00a8281082a06c410f8635165e29341cd8269155200444f68613148e11dc3a8874b016e1a243d7885511fe1a2c04f401594860294244845301761d4c0038a4f08b2006c4f6861313221ee400a80171486006c00a84530f72264430989ed091202ec3a98007149e1164451801c802f291c23b80250e9614742128afd0d120e5444e8016802b114c0038a4f08b20ff412d82950029005e44d8016803b291c23b80250e961474212868905de0e54247401b8912114c0038a4f08b229341fe8293052a023c52340158912023c5234011916a22ec35e400f950a023c0d181a51111001e5238489000e0d7422980bb14fa0a0431a875308ee290c2a8820303fa004454281a5050202ec1ae824908760ff40078229007a19ac3dc829b1032015a008ca4d0c5a09ec4f68205049605d40bd82c3002100363dc88ff0099002e21d8a85034606943dc8a4104de0e440058574800f291c2448007149a27b44898453017629f411184770ea6290c3a587cb13221ee42cd8318800f122452380a5000e114c05d8a8508ee16343a981a50d3e00541fe845f08a2061400f40079ade006c6c1800d17d60f4407e848919ce0eec22d867711fe1ee4074835f197a291c0528a17143a2bd454281a3034a32a40588453017629f434f8477148631741fe81fd02b208a422f845908a2224c3bc82bb1c7a0cc45c78b0d1656209414f8059003a014411182c301060d8c3f1840f0936001c3dc89ed13220814001817507a5001e7168237000e017c5be8db905ca0a0c52f825f0d7214ea00eca4709122a140d281a30d3e0ff422f80bb08ee114447f80a50f3a0204158801d003f07f434f80bb06be088c161808306c60f4c3f180e3091a090c4d3401d94162b1c3a782988037122452384610035002e265803d0015006e54283fd03460694145401794862644177850310b9005641c8608801f15d4007401181060c0a007c58d1481003652380af08a50026526861311162644281831880071ed426c8130800300245228a43000208e400e80031242297a001c003002200240068a45148600042bd801d001e1ac43b68a1d0225004e05c801e8013114c0018011001e09e4430839100262c6c004400f949a2914006801d13da00040078055108a037c2bd85bf0001003e006801d149a244c0008a450eda285c50e857b13da015447d8a0b01ae00540678017003a00040068a0b148a29344f68913002a033c2bd88fb01ae000c008850b001e276c09d40179486184c01a86a50dae005c09d86d101c100565268a450006004413c89110b5100460088001148a08e4000801d06b6185c1ee401180220e1c00088f7003a000c21d879d07c6109a008c01d001a293452289ed0002020402a8103151d003600680090d6e291a006c00d148a16a4526400d948e069c00d83a7074a004400e8a4d00122914000800300421894006803107ae132412b8141002a05d446d8adf07d1008600880030a16006c1ca8a4d0002003c2bd801d148a23ec06b80210af6276c52240218dae04ec3ca8145141a281446d81eb0fda261c4c68438803729140018011149a2a542d440118002007420f400d8e961cd453040098022292c0158a450012235c52b8001149620cc46b801d000609e4505854f148600c454a80871632244407587bf0d2a08a452385150b32003404d80f5149900460008a4b005620cc52289ef003a282c004854f0f3a00443a188d7004223dc4b58111073a006c523899f174a024c3e089a3077e2d141048a2f046900465218001149620cc4f780110b4a235c47b8023149a291c00e80011416000c016800d0f66030c3df402d95560a1413f866508d1008e000801d010220cc4f78af100460152008c01d0002282c06f801080572914525802b1486235c00088f7105e000c01684690b0200ba016c02d149a000c21d838f084d00b652282d5000100ae015800114961ee4087402b800602145268a4505aa0002004ca451496153c000801d000600ac0168a4d006e282c11c89ef1066235c2bd896b0d6204440048743004200cc41a801b174a02f430e879b143a285c2cb86008013000452589ef0a9e25ac440857b1066235c0888003003a1ac45058279148e) (ReplayFast.packedGroup 5 0xc6388a470176183c62e8177148616240e8817d171e03e46c185170036114c5238a4b015e003a00dcdc9015e0b0c2358025044623941b68beb0d66006c5db8007064200745258a4701760b0c1a788e504460db400d846b1b7238fc527860f148616246738cbd004238ac23b890f040607f421a84e71952076c0088b8301a100766b7845b104a2df46e6801d06be0f2c0088e2d08ee0ff448783c7079207f422681c4801f293c5238453003e0e1c00788bb115e228c45e80bb0c1e290c28c8021133a1d0c282823901ae008c575878b021a0c1c38a83248047290c4ce823901ae014a010c387050228fa00fc453148e02ec30785a91499003e6738a4708a602ec3078c5d02ee000c6388a430b12074407c817d171e145c6c18a4b069e36e471f8a4f001e35bc209845b0c3e372405782c308d60094472805d17d6001c4128b7d1b9a006c00e83cb002216a4716401d948e114c05d860f0b52293200dca4f034e0e6451587310306121c1f38424801f339c52384530176183c62e8177000631c4521858903a203e40be8b8f0a2e292c1a78db91c7e293c65e8281003a38ac014801d08a60a045258a4f148e02ec00f81a7059e0e6439888510306121c007822506ca1062007ca4b0732114c16781a710a2121c0c180bb0e6221143078a43149a0a040018519001e14641cc845301760a043078a430d96008c22986c90d96185c28c828100360f0c183401b88a602ec3078a430d921b2c28c8564801f003c010842f045211341f386a3029e006c0328069004e25844c4898f0611006e28c87db108a006a014cdc9015e0b0c235822311ca0db45f586b308ee243c5db8007040607f421a832109ce32a422081db17060b240568dcd0022069c1cc831c801f14640d38a43004612140078846804f290c526861313da0194034891d0a8225840148aa91412009c04e80e4804f07cc0c780a70d4e0a92011c13f0fb61e2a00fc845003a293400f86bd123a293c36785b308a60a0409f801a8043146442286cf087e23dc22980bb0c1e290c526861313da0a0423b83c30e96208c04e872f0d1204ec2918804803f007c21f8a4708a602ec3078a43003a293430989ed0d921b2c46f8874803f114c140890f149d006e47b851911aa006a00ec4530502293c21d890e803713cc32140198e9629343098945018229344f6824510b62a3c102400f8a32290c309868913da100400c87c1001e18f43c588d50039003e28c88f714861adc00d8a4f1346003a00cc3dd149e0e6400c401d8ab627c200dca430732243c54b83c30e5e17045518804803314644f688f7084a0f0c38888570032009c3c880a90145))) (q (ReplayFast.packedGroup 4 0xb0422980bb015e088c00a87d50b3600340028755102a204440984d90d96087409d820d0f61003e52588d3107227bc3dc89a310ea003447f840d05a100262298009148e02ec3078a43000e0b0443a800f0336292a007c1bd002d002620f8007949e001c22b8453051a291c05d860f148621d41f98008800f003c41c89ef149e291c22980bb0c1e290c00988d30f72009400380af121e1efc3f780d50b2a1f5a003c453148e006c0128dc9149e00645268387079638b4673800318e202ec3078c5d02ee290c2c481d102fa2e3c6c180131ade2cac22d87b9001e234c07c8517107227bc71f8cbd17d623fc28c8875176e001c3ba8825053e011c23b890f07fa1d2c10181fd08661154388885719520cb40848b8303320b243cf80411b9a0044154854f0dc1006e22980bb148e11dc3a5800f149e0064526860f004a290c43a851911ee0e1c3dc89ef05a60ff41e1871110ae1f6c0848017151e18f407b401980261ee40078a4708a602ec3078a4311a614141ec4013801e293c52384530502006c22982810176183c521899100260e1c51f401388a602ec3078a4310ea1024009801908ed006e5268387147d003e00784530336292a004ca4d13da114c05d860f148611dc212874b072a09ec004877d151d003e2298a4b069e36e471f8a4f19ce) (q (ReplayFast.packedGroup 2 0x288c16e8a488007046422980bb148e11dc10180070012000c012860f1486066c525862d07fa07f43a58a4b0582002c43a845d089e18b441c89ef06d6009417282ab000a23545478547036624cc0788095064e1044376830f007611f2002c2e514bd000e22980bb08ee1d2c3078a43001e1ee400189a302aa) (ReplayFast.packedGroup 0 0xa450006000433640038006292436280031492))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a00000408000a000000004000800008000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a00000408000a000000004000800008000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a00000408000a000000004000800008000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 87, 107, 122, 157, 159, 175, 182, 205, 207, 219, 234, 243] 0x804000800a00000408000a000000004000800008000000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844e821) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2ec568ab)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc5382f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62744d88b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc8589310)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c436869) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca15424845) (leaf 0x85)) (.fork (leaf 0x1d22c454889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846e8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb8569236)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19224444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x20238440861)) (.fork (leaf 0x1822c457891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4781f) (leaf 0x141852))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x124898)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16625c49883) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1d239c728e3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x102a03) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2844e895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x122894)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234466891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2c45682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da3a472865)) (.fork (leaf 0x1722644b889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2744888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4e891) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xdd5b3364)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b43284d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16224446889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c678c7)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3746a855)) (.fork (leaf 0x106a0b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x121812)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c234467851)) (.fork (leaf 0xf61dc39853) (leaf 0x12c828))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5d03a)) (.fork (leaf 0x1762bc558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x15623c45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c456891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xdb5af24a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc53827) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb4561234)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c63897)) (.fork (leaf 0x12622c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19426845)) (.fork (leaf 0x1622bc568a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123896)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc4d82302)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x11718d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x114a27)) (.fork (leaf 0x1c22844f891) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe05b924c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a32c4684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224447889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1cc33837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc4782f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xca58d240)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61dc3a873) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45588b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a844))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xba56d236)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11e23445883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c457831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd95ab248)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1181dd)) (.fork (leaf 0x16a2644a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd1d9c336)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11620c05803)) (.fork (leaf 0x1da2f45682d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ea3b472865)) (.fork (leaf 0x1b22644a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc357f23c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744680d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f899) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b724c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1be36c678cb)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda19416825)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ce31c53867)) (.fork (leaf 0x1422744d895) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xce595242)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc31833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x7506a)) (.fork (leaf 0x1da2b45582d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13b846))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbf57723a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2d459893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3945686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x102169) (leaf 0xdc5b1360)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622a452889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10415f) (leaf 0xb6565234)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee35c69897)) (.fork (leaf 0x18624c41803) (leaf 0x132834))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc56831) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xd5da4246)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c69893)) (.fork (leaf 0x1ea1d432855) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2744d81b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc6d8623e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19e27c4888f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2dc578a7)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c4768b1)) (.fork (leaf 0x1422744c821) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12781e)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c629451883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e2bc4780f) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1722dc5a8b3)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1dc39867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x420740c815)) (.fork (leaf 0x1de2fc588af) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239c53867)) (.fork (leaf 0x1762744d81b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x120890)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c428831) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x87)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae2644b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb956b236)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19226444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c457891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xd85a9248)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c6588f)) (.fork (leaf 0xde1ac3382f) (leaf 0x129822))) (.fork (.fork (leaf 0xa611421803) (leaf 0x112a23)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1121dd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb155b2b4)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021f43a86d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a2544681d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2944682d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239462865)) (.fork (leaf 0x1422644a889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44888d) (leaf 0x134838))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12689c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3446684d)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16228448889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1a233c668cb)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021e43a839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xcd593242)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc31853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x72064)) (.fork (leaf 0x1762bc5582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da39471865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x126645274))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11d80a)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xdbdb035e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622a453889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xb5563234)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee35c698c7)) (.fork (leaf 0x18622c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc56891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xd4da2246)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d439855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11f88e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1da394568a5)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4778b1)) (.fork (leaf 0x1822844e899) (leaf 0x146685508))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe0dba24c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a224447889) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3946a8c5)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba35462895)) (.fork (leaf 0x1ee1dc39837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xcb58f240)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233c64851)) (.fork (leaf 0xf61d439853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x107145) (leaf 0x5a034)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce394718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce19431843) (leaf 0xbc5712e0)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623445883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12581a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1de33c6584f)) (.fork (leaf 0xde1ac2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb355f2bc)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3785f) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ba2744681d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd2d9e33a)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d439865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da39452865)) (.fork (leaf 0x1b22844c889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4c821) (leaf 0x145683504))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xdfdb824c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3746688d)) (.fork (leaf 0xe21bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a625449883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba36c6a8d3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xcf597242)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x107147) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13225c4a889) (leaf 0x128649276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2744688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x107151) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762d459893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10f1ed)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xdcdb2362)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c437869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e460881)) (.fork (leaf 0x1d22a452889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c6785f)) (.fork (leaf 0x10e195) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10915f) (leaf 0x11b806)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13224444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4d897) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xd65a5348)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa34c62855)) (.fork (leaf 0x108175) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62744d893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15e27c4788b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee39c5b8a7)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844e891) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe25bd24e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b633c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec578ab)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2c45788f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x120810)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c434831) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7)) (.fork (leaf 0x1d22e454889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846e8d1)) (.fork (leaf 0x16e2644b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb8d6a236)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c457831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xd7da8248)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1a625c49883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x104a07) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2844e88d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xd0d9a244)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2b45288d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b22644b889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11e80c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2744888d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc59893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f89d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12681c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21b42682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1a224446889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ee39c6b8c7)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e43a869) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x121892)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234467891)) (.fork (leaf 0xf61dc39833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x6a054)) (.fork (leaf 0x1762bc5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbdd742e6)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19623c45883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b448831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x142854))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xdbdb024a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0x12a824))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb4d62234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x14622c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xea1942a845)) (.fork (leaf 0x1822c4578ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd45a1246)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x11f80e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63746d89b)) (.fork (leaf 0x15e2444788b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17a2d4568a5)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c48821) (leaf 0x146685286))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe05b9370)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba344668c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba354668c5)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b23544a855)) (.fork (leaf 0x1ee1dc39867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2c45782f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ce38c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e2344678c9)) (.fork (leaf 0xee1d439853) (leaf 0xf15db256))) (.fork (.fork (leaf 0x103145) (leaf 0x5602c)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbbd702de)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623445883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4568a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e25c4781f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xd9dac248)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16a2744a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb2d5e2ba)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x140850))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd259d338)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12620c09803)) (.fork (leaf 0x1da2b44682d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1da39462865)) (.fork (leaf 0x1722844c889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc357f2fc)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19a2744680d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f899) (leaf 0x145683286))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xdf5b736c)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x12e25449883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1b235c6a8d3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a26c4a81d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xced96242)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61cc29833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x101147) (leaf 0x79072)) (.fork (leaf 0x1622b45288d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca38c62865)) (.fork (leaf 0x10d197) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbfd782ee)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2744688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x107169) (leaf 0xdcdb224a)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10a16f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722a452889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x139842))) (.fork (.fork (leaf 0x10815f) (leaf 0xb6d66234)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c4578a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xd5da4346)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1b635c69853)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc558a7) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc758723e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13583a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1de39c578a7)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844e891) (leaf 0x148689288))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12789e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3346584d)) (.fork (leaf 0x1da1b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15629c51883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12223c46889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235462855)) (.fork (leaf 0xfe1dc39837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba1540e815)) (.fork (leaf 0x17e2c45782f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de39c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c66851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x4e01c)) (.fork (leaf 0x1762bc568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x202384688a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb9d6c236)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1922a444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc48831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4781f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd8daa248)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233c6584f)) (.fork (leaf 0x1de1bc35867) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1141dd)) (.fork (leaf 0x13a2644a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021f42e83d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c244)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1101d1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2b45282d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1722644a889) (leaf 0x13c848))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc2d7e23c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4e821) (leaf 0x143856))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xdedb624c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1a228448889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ba36c668cb)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e434839) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xcdd94242)) (leaf 0x2023045f8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc31833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x73066)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11d88a)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdc5b124a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10416f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6789f)) (.fork (leaf 0x16a2744a815) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xb5d64234)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x14624c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xd55a3246)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x19222424809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219422825) (leaf 0xc658523e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15e27c4888f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3945a8a5)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844e899) (leaf 0x144858))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe0dba372)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da374688cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x128820))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23746d89d)) (.fork (leaf 0x14224446889) (leaf 0x13683c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be35c678c7)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba35462855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2bc558a7) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c234467891)) (.fork (leaf 0xf61d439833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5b036)) (.fork (leaf 0x1762b45582b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125643274))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbcd722e2)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x13623c45883) (leaf 0x133836))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b454831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e27c4781f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12589a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x11a804)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be3646b897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba15426845)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x123816)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d439855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd216424809) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xc4581300)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x11318d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xdfdb836e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3546689d)) (.fork (leaf 0x13625c49883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1be36c6b8d3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1f61ec3986b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2bc4782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744a88d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0x109147) (leaf 0x610a212422843084)) (.fork (leaf 0x1622b44682d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1422644b889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762d459833) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4e899) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xdd5b324a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c437851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5)) (.fork (leaf 0x1722c454889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x111195) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb7d68236)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc54831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4b81f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x124818)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea35469855)) (.fork (leaf 0x10c175) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xda1341680d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19e27c4788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1622bc568ab)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227448821) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe2dbe24e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x112604681e2888f1abc57d86a8888b293c52d845d00ba078a221c0eb01da08ba220ca1308c910fe435886d0459082e52988990416227221ec4750de910de523832700fe030a218c2e105be08aa191c869064510be434890288330af4161822e88273b8477842dd85ba351a1f6c2dd1a890fae16e8d4287cf0b746a043e585ba34fa133c26718b90f8e1338c5a87bf099c62c43dd84ce315a1edc26718a909ae1358c4e87b309ac62643d784d6312a1e7c26b18910f261358c4684df09bc61843c384de30ba1d0c26f18590e461378c2a86ff09bc6144371801630821b7c2af17910db61578bc686c70abc5e24347855e2f0a1a2c129174d0a161428b9686870a145ca429d853a2e2215dc29d170d09b65bc82bb04da2daa1a0c2bb16cd0ce6520853a866b290427642579486095a095ca3f0255020651f8080866323fc58c8902865f09cc1fd4323925e23f218cc6250d590c5635886150ce90c4e2f785f114cd0c3e122852d10e6149217cc0e314910b7669d80011a790b6e619861d18690b2e03c8074856b19dc33a8823051e13a40228a468307060c33b402f852200bc14c42ad8cea2b4c3394283973e2e84140c537149909be6128249184d09ae6218c45028b18c43198a4f028a295a134cc33153630d2133cc51049a314a132c58514a1035e6088c0f17c62a545f240d397f2034c5fd400b8016302c5fc8bfb025a002c13f82af1816035c5dc8bc917b6002c15781291816035c6068bf117e62f8c5f28bd7178e0b2c5db412d979a2a4c5e740d797f62fe45d78a8d1761002e16d80d7055e2f2c13f8bbd055a2eb41428b9d025a099c134826b04de09940058eef1dda2cb2005c00b167509961328b4884df0a045a9426b84de2d82134c26b16e1099e1338b80825b0a0c5c740d7855e09fc0948285053a2f7c5f08bcd179e2f245dc8bbb175e2ec45d48b971712035c136826916d22dac5b28b59025a2d5a06bcb7916e62dd406b82b485b70abc13f812917ea2fdc5f18be505922f6c5e48bbb05972e9c5cf8a8917410b265f28be3179a2a445e742bb85762d5411e8b56857709a45ac42b58b862922157cbbf04962f0213fc129055a2eaa094c2af056a09fc136826916f62df45ba8b6916d62d945ac812916ad0ad614e8b8a855f0a145cc42ad855a0a741418b8c855b0a145cd429d9706000c5c24285972209145c9428384ce09fc5bf426784d6099c5b7426b84de09ac5af426f850209bc5a8428185020a0c7768eeb16550a0e0058b38850309945a3427f84ce09b45b6426784d6099c5ae426b84de09ac5a7426f84de09fc7758ee9165109fe0058b3684df09945a2426d84ce09a45ad426784d6099c5a6426b84d609b47748ee7164d09b60058b3484d709945a1426984ce2d2c134826b1dca3b8c591426b80162cc2134c265167d099e13382691dce3b94592426980162cca133cb4104cb290c59e400b947e2cba004c00915a2002a131c009159e002a130c009159a002a12cc0091596002a12ac0091582002a003c009155a002a002c00514ee001a126c00514ea001a125c00514e6001a001c00514e2001a000c00114de000a124c00114da000a122c00114d6000a11ec00114d2000a119ca451482298a117ca43147e2982116ca41148a297a115ca3f14862972114ca390015089e4fb800a844b27cc0054223928e002a110c945001508764a1800a8437250400542198fe2001a10bc7ef000d08563f6800684271fac003420b8fd2001a104c7e3000d081e3f08006840b1f7c00341df8f56000a0ebc7a1000507463cd800a83971e6400541c98c86001a0e1c641000d070631f8006836f18f400341b18c76001a0d6c639000d069e31b8006834b18d400341a38c0e000a0cfc56f000d065e2b58006832b159c00341938ac6001a0c8c561000d063e2af8006831b148c001418b8a42000a0c4c51f0005061e28e800282ff146c001417b8a32001a0b0c517000d0566289800682ab144400341538a1e001a0a8c50d000d053e2848006829b141c003414b89a6000a0a4c4d10005051e2668002825b132c00141298992000a093c007098e0012092c007098a001208bc0070986001208ac007097e0012089c007097a0012088c00309760002087c00309720002086c003096a0002085c00309660002084c00309620002082c4ad0011040e24b800881ff110c00440fd887e002206ec3430011036e1a0800881b309bc00240d584da0012068c26b0009033e1338004817f099400240bb84c6001205cc22f000102de1168000815f08ac00040ad84520002050c2250001027e1108000813b0554002409b82a6001204cc1510009025e0a78004812b0534002409382960012048c147000902260888000810b043c000407b821a0002039c0a1000901c604f800480df0274002406d81360012035c097000901a604a800480cf024c002406581220012030c0730001017e038800080bb01b4000405b80ce000202bc0650001014603080048063017c002402f80ba0012016c05b000900ae0188000805300b4000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2f8c5f4812d05391c7e5e680a9179d15ae6fb856b1bf11c66528875b16061d7a38ac9150e27160c19846f384f609f411546f1948e1db429a84968ddf23f458b89028ccf29641fc83f7145e199a261cc930d7232521aac35504550146028802d098503960728a4889ab08f43fc850109a90c6635883188ddb111c2f786b504651bae47188e714cd19863308b7686c70d8c601447388e63ad236bc4731d651b4e1b18c0485070a0c5d146398c722eca368cdab058a36b2366cce50e56339a365cdf711a237e2364c8ff03ae16d2067c291019e0a4a362c005045d1b0e69082af1a3d1b066798cf519ca339c66c8aab19a11abe6d588471b591a4638a8a4e8183291c0618a8f01811a3e48b891104e60a4233ec7890eb119ee2c787588cd31dac3ad4667900623f2213c9eb084e295a331c143076116f614c8a7b0529166612183088a73293c0f581e3076201a42e14493884a0fc61fc8ab907e10eb646688c914cd0dc6437836d8926296a1a2c5350a720b3652380cb14f6031a164c24308e20e12157c78d14a109fe2a985d084df0c6c4688a5284d70d44201838484d30eb452b4267847a1352094ca4d0dfa2bdc37c40d390e621c411640cd9b560b346d640ab92022c7447e400b84d2198c133826b050a3104137836d068a002c094827f055e30846078c23179a0b240668bcf179a30446078b9f174202ac2cc8a46819b2e9c5dd80d3179e2f346088c0f175e2ec406685bd1491034e5e48bb7178e2f745f880d3180d0d161a28bd706e2035c5f6436d86e2035c1b68bf11812002c61146638c7e31aa134cc7f18fa198c63682688cc70a1461e83d907c60f0e31f8c68850b0f0c331836318120a141b68bf28cc7307c1b18c0317f22fec60e8c11152e303a1b1c28517de2fb4164829d84da2f4a142c26d068a2f62136c3630cc6199c142829d0cc209b2333c2831749198e31c8bb48cc32dcc2828b748cbb34b40038d2e8cb7359c0028d688cb335d44018d768c9f389c49a8e248c873a1c2038e8888e7296c75884731d5d190676882631da50dbe76c80091db50db61a28bdd06de18e413f8bb8868b0db432082830689190631c8bb685072e7c5268ba1050612e4523463f98be29443278c608c7b35643ee8d5a83c7078c527463b8c361bd231ccbaf011e2ec231bcc0f182217fc2fc82328c6b136c2d84633846618c6125822e8c3f138433b46118c4a1aaa306c85314cd1826418883b09f21814119884b14cd181642486048c0f1bec5264605909e08ca301c145011e1c4c0f1417b8d5217bc0bd82328c0317b439b84ce8be7225c52945f18de629322f7c6a5034a1aa22f6c73b0e7e128a2f0c2d9059e08ba2edc04105b20a4a2eccce519ce1d0c52641ed83da293a197ca5908460cba231c46314b5174e524858f0f1217422e7c64f14a1173614c802f071a0e1406a8099045d02ee05d822e881310042048a648b971f6c46245c994b210340ae83f28b6f16dc52345c78282078a2e2c40506a60e122e1c3b9077608ba1b4c36b06d208aa2dfc85d10c608ca2ddca53113a2c3444f418f949217540c785d08b73106414945b59132294a263c8c5098e22ea2d7c76b149916ae2fd85fd14cd16a64d789ab135226b411985f50b4f17dc53345a59cd626c473645a391ca23a411945a1920a2bc44834407880e29622cdc1230991161652c83f915760fca2bcc3bb02460e2a2b9cce503fe339a2b8cdd3110a375228cc5190ee6294224fc49f14a2160c3b986470f1a1d722b7c7fb045915b63b9875a8ad7238446d82328ad332646574567918a2b9445f40e781ce29222b2ca510c8e1d8a2b1ca5906ba108c2aa45619142294a0c3c54f030e12aa2afc7db13d21302289c34b0a25157652c835d084a15522adc8c515ce230a2acc6110c15155e52c83f115860fd22aac3f114b1150e74d82591d39131e0c984c68a830d44233453d8fee241229dce6b1cda26f44df823281d3292410880e88a6f03a45244523926612aa071ca491516038a047c08f0aaa2922290cdcf1bc5147e71882551c65145e75d85168a3b2afc232451b8e3e293a21cc35108bd097621c825c8a33127c52885750c8e12fa276c4ed1d89145e2768ec28a2b26ac4d48a668a2711c423345119342295a287c7250e3d143636d860a89c7287c271450b8ce2142635986b714cd141e73583bd1cd913ce41d8add107113c646e8a6689db3afc1308ec089b3136452444e38c5e1c5226cc5d115d2174a269c57d0b61134649788c2832f065c0d88232899f21044218a66899b19bc57f866c89971f5441844c987122acc1c544c7843208ca262cce503ea339a261c143084a06a2260c833162a20c225eca470ee612f223ac47514a512fe3c4875c8933098424c408f811e155c527446188c2296a25eca471236160c2d8427584ea09c411544bb8466128c3e78838897301fc29c8a52896f0e141c68099077208ba22ac27908a912d627286b50ced12ce0a183aa8963293c09b81ec895f1b2c3688458895b18ac35244ab91862c4c46044a78e6a128a252c835162220e2251c845107e08ca24bc5b5148d12561ae849389121172245c92b1262299a242c48d1446293a23fca2d08f91166465845888fb244c4858a6688f7295c50a87d3136e267223ac20b113a1166467823288af16e4523445584ee08aa229ca4f0912) (ReplayFast.packedGroup 6 0x100c13983f687cf390470e83e68f4737ec70547999bae37b23cbcdd71bd11e566d88dc68dfb0d0c6cd46c39b0e366a32ecd871b41196632e86588cd333ac67f466199d6341232dc53f19a9190e65f8cd48c8332fc66d450d8a1a32ba1bfc37f191518fe6398c8a8c7b0dfc642463998e632121f2c3cf0d8636ca1e7c3430cb636721a1c63906860f3c1f28d508c7318f46c443438c720d0c3cc8d168c7318cc3cb8d008c67150c3ca8cec8a8714fc37e8cd68a7f14fc3308cc08a7f14343218cb08a1b0f6c31f8c9a87b70dfc1ed8c8685970914009843105950dfe1e4837f18e909d652881670cd100ce007800d047a015413a8032866f24f419b44ef85b2213442b82cf0c651286328894d049218ac309850c892327c4277433f944a14fa19ec33f0679097e19f825e825f124409740838942020a136c26d0f450aee1368bff0576190460b43c984da0f2431c8c0088e7150c239479b8f3611ca3cfc5430f3d1fb63cd879e8fd739a473c47e99cce39e23f3ce691ced1f967338e768fc7391c72c47e19c8e395a3efce1507d91f366fa8e068f9737cc70347c99bea38123e3cdf31c091f166e78de48f87369c6de47bd9b5236f23ddcda91b7d1ece1ef8d9285bb342c16e47ad9a1a0b723d5cce319ed1ea66718cf88f4f32dc665400b8016329a3d2c00b19491e8e5ff83c884db1e8c1368bd48f472f445f5436f9d920dba1f1cec706dd0f667648ecc87873b1c766412d825a323a1a0c12d1919002e096800b19210a161a08c76825b1e8c1e183e307b204b41428c3e8f470d0463d47a1868231e21b7cecb06dd13b675e84ec88e73ab4239479f9d5611ca36bcea90dad1e7675386d68a873a142a1479b9d06150a306ce810c19193e73f860c8c1339f430443ed9c460fb21f5ce2107d5147e70f851f0c9e38aa28fc51f1c6d1b0e6cc865b8c7a36121efcd5707bd0f766aa83dc87af354c1eb46599a9e0f3a31ec3e50cb2196c6a6863d1ab9196e32d8d6a8cb319646bc42dd9a3a0b721c8cd1b07210d1e68c83468cbb34541a143e58f320f9432e8d130d86348a32ec65d1a611e6667e879799d21e5666986fd997a19866568643992e18fe64183db86fe31c21e4cc1505750dfe320863f07b60f2461b8c1306fd18fe31f8c628c832ff431ccbd117cd0a0e5b2828288272d8c141436f88260dbc3208ed686df0dbc76f4413882618e43208ed48c730dbc76e45438a863a643218e8e8a87150c751460d8c1a3a5c3218e8c8c1b150c75046098c123a543218e8a8c13150c74f43ed87da193c71743ed8a3e38ea1f5c3eb0c9e38b21f5c51f1c710f9e1f3864f1c510f9e28f8e3487bf0f7c1f3863d1ac90f9e32d8d7287bf19646c043dd87ba0f7c31e8d6287bf196c6b843dd8cb235fa1ebc3d707ba18f46b043dd8cb635ba1ebc6591af90f3e1e783d70c7a357a1ebc65b1ad90f3e32c8d7a85bb0b741e786c31a550f3e32e8d3887230fb41c886c31a510e4632e8d36868f0fac1a386c31a4d0d1e32e8d3486870f9c1a186c31a490d0e32e8d3286830d041ef812d18760f5a1a0c63f18cd0aee15d83dd079e0e4461c42bb8c7e3192141c3470c720a0c1a182bb06821982274c4e9008a291a302ce91084e3a4a118ce1b1c3208c470c83291c3508c648b8a52818b1c8c39387290e4a18243e8823309f220d4302860c8177000414c802f017608c2061ca4700860314061828f150a1782246c489091a172c52b41198492058c09e81188cf700043ff87d70f59184635886108c3f29443c4867a869f09241a7811f023116ae35a861e80eb0914052808d00e9150652d84710a81156612485588b370eec2cd45a9935226ac2d585a88df7000411c834d0461125624a8a5a87e30fc452c430f8b261b7418740e7949a1bf457186fa81c7038c07340a38496028a232c46514b5117622e8a5a88cf119c52d43ab8756295a38ec71d149d1be637c8a4c8def1bdc52647938dfa293238dc71b149d1c5e38b8a4e8f1b001c3cf43098612294a3c0c0010f591dee12c8a008ee3267452b4763934a295a3b0c99f14ad09861308a288ebf00143f9475d9336295a254c9a314ad098e13184a8818f031c52345b18b62291a2d9c5b3148d1d6e3af8a508eb31d6c5284757913e294a3a6c89b14a51d2e00082308e932274529425584aa25223a1c24902310c1e1838a5286170c2c529430d861a294a188c31114a5191612686448e67091403a40cb8196291a398c0c3148d1cbe0628a4681930324523472d847a00ca1d9c3b314ad0ec61d88a56875f0ebc52b40638006018a1fcc3f914b10fce1f98a5887ef0fdc52c43f587ea2962305c2490c15079e0f38a4e83d307a452741e583ca293a10fc007043d07ae0f58a4e87f70fec52c471f84c628da004c00914751b4e3b08a508baf1bd452640e181c2292206fc0df1491117e22f8a5a8bab175c5244525848a14922e8c5d114910f163b18a50877f175452443a18eba29421b1c75914a10a761df83c514c904b61d0812d1832306c6088c0f01ae0d8c0968c1901ae303c6088c1b0bce2fec5ff8be9053a2f341328bce86c7291c0798a4917f22ffc5f4829d179a16445e7412d8da60d8c5fd8bf9025a0d8c5fc872d0da61c7c14e8beb17a20d1c31c828306860aec330834116c629f45b2472d86c62fe43698a4717ca2fa438f829c825b))) (q (q (ReplayFast.packedGroup 6 0x298609a815d0e85164617c806701bd02a605485911491297e6cb8db51b6e1abc6c186c28b13085411941c78b1222ca0dfcc93192a06fc0e3822e94bb090c201829094ab1fdc48d8900949703bc0788a64948b0364117443994b611c421c4a4381ae0f244e28bf89483162c32684ff10f928fe157878303d528f61478ab9052d28ee49b858f11f9268e405893d120d12fe2c784be92f7093411949498da62bc41e248ed93c6210c4b047df94a6268c3a64413882625ea3d0c57507891e6e20989488cb3104c476460588261e6a118c2310fbd0f9e302823107cd182620986088a3f08c428f42db85b61e821a1c9350cb10a0e16d893505060d0c6d043d7926a0f5a319c2db050618cc68243dd926a0f723d9c9350f650d0616d8340850b0b6c142437f85060b6c1bf412d85b604b21e7c2db126a0a0c1e746fd85060b6c49a86fc8cb70b6c141865a8a870b6c141854287cb0a0c16d893507ca371a31ec28305b618f251cc28305b618cc67f450d85b60a0c28643db85b60a0c1ed43c985b60a0c1e440d785b60a0c06b453f85b60a0c29f8cda8f4f002c3d347ed88261fb2239c41308e51e7e209879e8c1b104c306464f8826193a3f1c6050fc51f8630287e087d708c41f543ed8462385c1f64a378c0a390a2bfc6051c8915ee2bd857f045928d60a087428cfb19f45284a33828607aa518c34914ad28a63608cb91985284e2d584e10d6a284a513c7410e7a08ca512ca570466217c3e88510818f032453c80c6943b1d345858748943719dc509caf50ce128466d584ef1b59282652c842d02ca15524d2c9151349280e01c88729403140c4f4883093ff0b0c01f8296897312e452645e79822179c60749fd89b61ddc33749fb85060b6c1ed84c30ad127e61f98ac707e927de405890493eb0a4c4f9c2bf058229924f8ca59081a056c1fb49eb882639943ba87eb0f3e193c4edc4ed0f3a145c4ed47178e2e2c1434847f58fea1fe411649d793620f3452b47a58ed62932005c2db0f4a27ac64089dd13ae002a4f5c341001527760d98c6c8c0b296471e83571c7d0b6e16d8a4c8827181452c4283850613a420949db9d9e0dba4ebc2850259272e21183aa939327244e38232938b30440798c0e8b1b16242c6822c917322e4527405580aa00da4e1ca2308cd270610a8207118900de01b872c936f183c33749ad95be16ca4d3ca53048e269629a85b493472b842b0404b806a012c39649a1884a0ff24cfc7db134d26764ea861b0999266e11d89208363175c0d886f8918729343bb88c29243094c3a5432986522484529403b80761cb22f5c321045d1366524855309b117a62f585e914cd266620283f2906b109c41a42c7858e08ba4c2c6b10c2a0c5456b867693071ac41194929917624a44628193046525ee73287eb11da1dd67398e750a0e396c73047239cc239ba37bc47709310aee52687750e46039a136ca4d0dee2bcc37c40d784da035c15d49799b16367a367cc930d9e32524bbce6b139239b20d9cc93036632524bac4590ace12ac3e98549046509a652b8269156a0ec24b9ce4f1cc125c664986c71929258e65d8cc28b4703b4524419f9bee168c6fc4195833e06543a4471b8e36069c34840a38116028a4acc9590bad258641a8b0f106d25763a08ce6929f324c35f8c949293295c72e85070fca398c73988ec876f000411543b5876e0ed24a3c8c5032622ea4a1c723128525162818a488c4f293c3928626820f14b411641019822303c0808107045d06de0db860692871ca453349419bde3802399c0770e6524e67008e10926b35241238d4a925b108c1fd49298f9e231410a883a91f7128c11988f98f9e20ea0aac66f02aa19d247bce5311eb398c73948f384de08ba476c7ed0c9e13b43ce83c30a2e0f8a1dac3b514c923a6393823291cf330c66c48e586aa2962471c5030abd232629988a2918718542eb48b98e4e152c38d48b7949e188c392871c8b0b296420285848bab29242ef85490ba922d652987c1141e16d2459c54f0a4922c6523891f09ce22be52385350eee16c223cca1308f2294a456c5d7032a181a42ac85510a2299a2a3c547149d22ae3b585649153109c1fa48a7921e247428a48a5884e10b441847b980e201b4064467b8f7219ea450c40d00860a4244fc1e7153a07a244ec22d112a099a313c6270e39226e3b586470ec9226621383f4912f0d8c580875a912b194c328822c911f19541f9488d82ba08aa443c9e30d6e1aa20bdc831106a081c0bd487f8c9a192c116487d89be099a09fc13f0e8521ce1498ab1052d21ae01789d88ab3192c2ac450f949e189c28743398466128c3e8883a80ff294c03f833890cf252c4a6822c90cb294c29986f9033e1d22431c76b0b9e0f122a3c5470e4e218628d8afd0e35216e4a5885a90bf26b44d782328adb173c2b6407f80fe0a061408a4690bb0abc3ad485b8f6e19ea1aac3f315460fea1a9c35306a9216611b874a8a27144c52d485388ba20be0e7882d839a08aa415c03b103920a611d874a904f08e4115811f06b60734412c13d0e85208e1b38365045506ae0d581af045d207612184150521206601c81650e5920362c385249017245c1948a52900f245c4888915148e10340218292900b2944323876b0da51fce52886530b2a0d8a3f8c40314b20d2419740cb948e032c543872e8fdf) (ReplayFast.packedGroup 6 0xb763f182dc879f1f8c1e746fd8fc61bf21f2c7e307c92dc62018a58906b108c41a446f9cb6295c28f8e6308261fac72786591c961694739426388de098a5b7ca47007a032a30fca510ca2187a5b6ca5906ba0fda5b5ca5906922da620283f696cf291c48f84e70b61155e216855696cb15d43b6876492c733cc36086cd12c52a6e54d89d7045d0d5e1ab8a58905b119c232806110592c8e27d8b2296c712142448770944f289c5264b618c4a1aec35648579b56215c6d64b5f99e232e43214b0582aa2c1433a4b5d900214044184b5b94ae1d74590877096b324443fb85a091571b54528878314c62bc44554b5789f6215c4194b3f9cb60e5c72e42c79cd639b44df8b3e819b36ac6d680cd058d2d5652c892d1542158a56bc67715ae19d230ec61d14992d4e4888b4496a313ec35a86a8969f202c48888a0955b2ab45294b4d94ae272c211809307652d2e2998474969309ac2018b4781320e322e8c54f0ba12ab655684748fbf294c46587de9397272c52b4b45925e14f25a1c08b15051d9e3b3877f0da516fe6d585bf1b592d0630a87250d62191255ac32d156910ce52b8433096517ee2fa85fb0a751f8e68887791a1d04b63f1812d154e3222096c12d19412a9e6498c95154e320259fce6b157239b259ec88f14a12cee2018239052112ce52b8489096524b61ae892c80ab057c02a46df948e0c9c02180c0801b2aec006458b8dbe29322c3c5870b1608b2563c8bb163622f2555cdef1cc62a8e7008b2913a1298672d89971cb927d652989170e9123560698ac689e3235427849b78d62185c33a49358502115a3f0c04704cd1f7e3df87de8f57116411987d311891366524893b09b11ea63d587a919ca339c66e8cd11556333a1aacaf307410cbe054875882f729641aa832f07f6109c0bd4037806e08f4396822d008a26da2bfc40913e914e629c8a56846308c42bf43ed87da15fa1ebc3ed0fc10d1e1a383d686830d0465047e3825a328a2bfc57f0fc5147e2bf8e5487bf147c6fd8e0e87bb0f7449a83df1b2928de1ee8d9094470f746c7451f8a3e28da1f5ce1307d5060e2748182891f288c2478a4e8ef31de452640a38042028a064ca4701da2aec064486590ca29320e3c8690a5a071a518caa314b125264a48a5093df046c53047a194a21e243d04055814e01524cdca5913de27a451883fa869b0d344cd467b929619ea40cc8ab14a1203636e852d10191fbe3f78a588cc709e440c42cb94ae1224331400d801a0b2a568c36515a125ee42685e110ae25ea565c4df15952ae61ea8ab8827f0d8409f4a1d943a294a44bc89714a12ce636d860f0c96182a42dc87110b51fc63f88a5881030a04040463f85b618fa072ca490116039238bc717149d2cde07e8a64966b0d7c1b0822a96671e0c44a876496630da43a54b2f8c1e175a596ca5908aa2cae20183f2965338441f54417882e098a593ca4700720322592c4e709d20a42591c6b50d5510be1c3838d0c3a101c337435986b20d6c1154265922a10ba054c0a904ca291a58bc2310fc12c562d28a56962310344f9829296032c043658a5282d72454481412f825e05aa541ca4901ca2a0c29b4b098ffe20045844b0f810a08aa586cdfd161728dc706851e95f71dcc57d489f913e293a4c1c6b513052c2637186e104592c160e18232960337dc1908df881eb008400f8c11181e040407a8a470bce292257fc87b125e1bba57dc3a116121d6249ccdef12720faa55ec5070a76295a16bcdab05ae36b2169cdad05a636aa3d1cdab157a36b21f3c7a307cd2be652886470f061b4a57bc87b11f92bd652c840d15e915be3fe856e95eb19541fb48f9925e23e2579ca2f14a12b4e52489370ba117e648a890881e703cc2fc8a4688f311e452646d994ae0eec09d82688afb15f429586d915a5031e0638a4695db03441174aeb99b233ba521ca4717ca290a47bc64f0afe23da574ce730c9d2b8e4838aed11f926964d28a5295c315cc2628a648147110c0514adf875602fc1d846a78c4a27a43538b030d55138e2718a4e95bb21dc43c822c95a721e42a8852495a30b7c490c23704e22482567c03905210a7607780f1053a110a360ccf50d82333c66c4acd846e0a6a324c5010c92136c1334acb8c921352563c91511fd12fe25f8a50955f33945138ce685270a5455782929583100c2dc4599901624542cc8a5295770294053822a95730ef41e98a57045e26f453e4ab5864a2992559c80b120527462bf8e528e3f1dbc4e8871e861b2abc1864aad8a6208ca551c42d0fdd2a7652b842507612a6e1e589b114ad2a5e2ca8593045927064e084f2951f037c54780e0952b023c45d413f82c604fa542ca510b2a2a12090ca4d02422a4e3b585d6952324bc45d4a8d8ffe28ea543ca5306222a1c1854a85821a04245428a508ec3295c3b18afb0ec12a2e02780e29513106414a44b98eda14d42d8428189720a02534ca6914a12a163b5887f0eb116e613985b8950301341174a7d800608ca53dc2430b9929d63ec87808b4724bc2af45978b06165c2d18a7483cf293c0f58a8b03cd29e62c1891b11fd29de19388a094eb291c01f8327019129ce1938a5c94e3173c1fb45cb925e172a537c647097d298e5318a5094db191c33a4a6b8b1e292225eca4709ce12f2534c7830fe5168e2c1858f0b46291a531c7831009)) (q (ReplayFast.packedGroup 6 0x30be4978b5c8a47045c29148a3941e228a616ccb9147130ae08f8430985313f43524c278fa61efc3af4c258c5e1c5a5e8cdb717a1308e3b586d298430abc3694c1f93a21e6a60ecbef19dd306e5fd80d69723106414d41bf8ad200145c881be81ef304407b8c0e95330e3454c838696ef2ddc20945b588f211c42da4a7f81f229fa60cc47908e2065a5f7c6cd19a10e261c483428c6339ac736853b07aa0f4c3184b3799ca339c412c1f9166d055e0ab882492e333446778b5f12e22aba362c3d3071907f66728ce7155e07f40fc86c4958b398c4f587eb1c9e392c2d28bee8cd3147c73145b189d216c21c4c6d70cd10e0e1c48ac507051d766d58dad10ae1d7260bc7d7140125c64b8856882a7054c2d84ab9937e2ae252fcbd10f46297a60acd9f1351304e126822e981b341c1c84a9b9cd62a6c7364c0b8daa1db43ad49ab993a2f324d4cdb517a10efe4d589a914921e2428183bf031e0c4c42f42b185520ac42de4c09927a1682603cbeb1cd930162b48cc4973f25ac4b485b48daf15a432145178dae145a3cacb9f0f29300e3618b790f2930066c68d9e97ff37ac5fecdb517a2376a35fcc93192a06fc12586be97e327447528bf097ef393c6f58b0c97eb340c1a34bf38ad2331466c4bf19cc62fbe7398bed8c9e276a53fc0fb14c90a5e14c8a7f052d23d63f289d10cb323d432c4beb87a60f541174be99cd62724736466380a6029c3314825839a20922f6cb1d01cd129e2f684a697cf292c0744033807200ca5f0c76b14992f7e3158b38921311f44844a0d941a281c533480d845a1bf62a7880c8cfb1e2433e8b07074110ee37e86d10f290cf619e843a97bb1b0c3ca4195949a14cc0ca826c8a47044c22c85490a452f6e52385bd059a03542214a8f951e292231dca4d141e18ea5eccce50e56339a004c78b0011230e5268777118621941194bd79b5621546d646ed863208cc27b86ec977f0e341c48479177d1f463e8884d1065159e3e985668e731ce45334bd594a22c745bf4bd38d62185433b4bc1942a299a5ddca570c4a26fc25444e18d6a138433842fd85d60bf45544bb5937a1d7a56dcc8115b5054e0a98496976724542d84adb8c7a2b6a45ac53511692cde395822e95b715a4261493f927e00223efc13317751b1e3ef8aac8d7f1afc363823295ab3394677404995aa2f0424b4035806a0122153c6fd0f29038615380e08a9b26d44dd8a668a1f15342874943906e2b6c41d484b8f6e26923aec84d04651c9e434892f1209120652d84690902119a384c7270e4a250c42582328e0f1c24383875c8fc314043f0479d8f3a145a06ec291052a037459b4577922a21a42bb4baf94b611a42418464971f11a42368a6493f711e450783848aef15dc499890488df2ed42374413976a104a4f5cbb513d51f8e5d78b8f13f51e6e5da879a8cb32ed432c479597661e52141cbaf171e1f8c1414633971e2ebc31947c597661f12290cbb30a410dfe5c7837e8dfb2e3c5d786fc8cb72e3c5d7865a8a872e3c5d785428c7b2e3c31e4a39971e2ebc51c450d971e2ebc28643db971e0f6a06bcb8f01ad15a65d785688a7f2ebc5c7853e8f4f2ebc3d3400b975e002c65b8ccc89db2ed42764517976a145a5e8cbb31b952f3e5d78cb4979b2ebc6594bcb97663732275c08b03c9011e2758047053113ae48f84eb0b6122d648f88b4979307243b84601927613fe27f8830894f180425384ce809301243964aa994b6119c554845e978f28845634bc5836211d2194c2a701c5065e1058196808f0ca402349af94ae18944d784a89787162c38c48e98e4a23a25e0c32905211d0e08f8742977f18742eb43e582661d0a1e7cbaf17662e3c1e78795176e0f924edcbb50f3e276a4e4ca9b049627225decb1d1031001e0038a648cc319841a34135826a2eee08d8742977310541474bb78f46365a5dacbb514ae3adc5108eb8976b3adc2478eb89767370443d8dc28d83337c3604ad5892e2b5422b41b7839206da395c72b03fa293a0cbc5d7032e1be2412c11f10492ec65298869122a1d225d7cca90b1632aa5d6ca59081a2392514ca4f19a233745144b3d86ae2cf25c2ca5b170a11725d5ce61175337f45bb4ba793a2398a5d2c7ff100208b25d1c4e905212b3e1938ace972b0c9c5ca4ba1848609aa446c15f11192e7e3618b9d8cd20d0a560c22f007e2b025ccc24317312e6e48281470b612e66238838c808f011c2d84b9784860a625cac03f0535085e2c088010c91081e10382170ec12e4e67281f919cd2e460fe8cb919ce330c5754a43948e01f419380c68433082410c8760917f2e3c5248bfb138a0f6a45ec8bf163e22f23c0c22d15ba1e021e4cb8f0792290a5c7cbcd01522f3a109ccc519b22d7a102c20504261d822c5c58b14a12e36281893b10792e2e5118da28be7294c48f85350be52e26238835108722aa42334b8790f610e247bcb2911ed2e165628462963b1b6c36e822c8bcf294c2f98b1d0e990f261e480d70bce2fea463c553118d2e0e20683f489df13bc27944a98a222c4c2544b81948e03b45b74b7f94a21db438c4b7d9b5617846d64b7b868e33bc6814b799b5625ec6d64b779616393a5bac34b0591228e48a88a296e7047c1c2406f861201bc18848a38a6a228a1a7c141069d0d1e3f1834686871f8c1a143918fc60e423d6c7e30f59) (ReplayFast.packedGroup 6 0x2924108823f04722ac443480b30e5112c64348a2f149a1dac197894915de1d64157859309621c0c39481f901ce25b430780b2896329343708a4e88a708fc11c8ab10bce21a45178a4d0afe114c2c586d50db61b745b4861d0c3604642588a490cc6084455d80b304552da652685e710d215fc22986dd0db61b5411f82391562090c3b5824716d21b7436d8a2f1266163c5d280aa96d328c4524821100b221a45178a4d02b6058c6348abb03f202cc0468a0f15062a3c2f88443127a0a0409b806100e923065178a470b0624bc1324787949202946348a308e5331a451842bb93a6273415d44b1949a1b7436d89330b1e2e940554453847e08e45588a2f149a1dac197894915de1d641578a490b26198c38184530c3a186c30780b3190e08aa229ca490cc60abc11f823901ce07e46348827096102ce52480591686126c24e808d039e2a0c54780ef01e2110c60480b3026e114c03a44b18d0e19d20fcca49011a073c541844303f212c2381c6e1149915fe52686e1149d0f8e073867502aa0f8a05ac15b16d102ce52780b5016615fc2dc81f709611c065d28322857721a4526876b0daa0aec4a480e70f0e1c0c3948701075a122c4604c519266163c37748bd8ff62c722f3c42d15620fea229c1e30962112c04e809707150186126805d00c221a45268155117a116422981e30962295c2258485013a025c3d5838b0a66283c2f348bd82aa22f2391ca571cba141c39148bd949a1b5462880e70da6232c38087030f9e22f2406c58f10192cbe36d8b2e990f073408c480d8daa1e14431443f887e2032634c16518d1321620783f6916f37ac58b88b699071dac4a4420f9492292c532820f150531fe527821118ed31f64ee89aa953b39ec327413982722a7263dca0f134d31e62a788ba9707056c5c14c77949e122463ac14303c528ce5278489146531ce3b58b1d0eb131c6488856f12092bae5758bf498df18fc26189aa84ff1e1413f4c09922215bc6044b43949203ac5a149d993b20fea635c42d141231a42aa4c45988a39aa634c1630455319e1a883fa81cb292407580e495df1d6457786d298cb1db4631c5830eb13186677839098bf0a0c4d44afd927a2402288c76315fa1442551c3c9154521864308a4e89f31fdc52786d509f1109e2138a589637291c5f288be8be72c6c2f94c5d9b721f12596cb9d0d9a2932569c6af1b052a8e31f89aa928b0d442c2484986a22cb2397c2010e5d1c2642487088b7f2bc436940cd819a092c2df419f8226067a3cdce4b0f9237c458b879a87b32514569436f87b20dba3cdcaa30f35316e528876d0b06310261ecc3d14a131660e781cd1659315e2c5845c869f07341a74c5588f22aa235eca4f0f061b5435e48e39276238a5f7c7db12762802330c66117de0d1a2e8c7890ca222542c385d098a722341f944f9926e1e142a384a3067213e42524c359bfa0faa3b4c769092d30a63c48c288e4b28dc6d14075839e01d2131c20304c51af652786230e4a1af2464c8cf119123ee25188fb09f62582573c4a10459146e573851a8a6314c461a4c518daa23a40734c4d8fb624bc2508c4c989f073424a4c4d96ba08b2625c1cf092931262ca8593152e219c3db8a7497971b5447486fe87c7070422c43c387860f8a4bfca570c5e2f2a2b4c56912fd311e31287709883294436a8ad58f060f124bfc6430f2922de7008b2912fd06fe0df8ad48d7b146c57388b68d771aec35e8a66987b035c1e48bfb17ca1e863b687a0985b035c31c4c0b9b722dda5f6cde70f2d2f3e22c856090af26a45e888570d862abc5ce44d99492140c3c884d8937726ec130432985460ca25afc4a116bd2f364978b589797295c50f87db16b5013e027806296bf216c54b4aad9be238024b8c1cf0fd513ae39584eb149d06f60de821e8fd7293c1088452837f33445278971037e2d7a3d9c11702262ab23d6c51f1cc6141c73987eb17d9186630c8644802b13dc354400d8026005400643dd8f5a0f7216ec2dd07b913b616e87b287b313b41ec43c389da0f0a3e2cbcb0f892e265e58de096ef2f2c6ef434186822f3a096c12d179d0e46684839096c3327c5e648c38416230a217ca99085d290661e8a5a832b065452949ef98822942496cc0b14a119f633e8a50916b2e2452d48ab925a2962051c01f0145055e1ad81568067029c01947f9916a294a254c4a914ad1b864558a50830718740c1462d8ff229021b0c36113dd1566370894d0c5a156212bc7dd04ad04ae30e812a92ff27446fe8b768dc700f407681af009a018a1a1cc2d0685131e7358e6d12fe26fc26344e3949e1b8c2a8878309c52a2e52480ed1515247e3bf8b608a9b153473644dd948e247c25c84dd1639093e127874a8c07295c25487631442180a51cca390685011e0238a46980f301c7354c45936a39b2612ca4f143e1e0c61247658f061b543b24c4383c601a40f5400994320022620c7830daa0d8a023c0470529307667786608b4f39ac73689bb1cda14ec2fd89b50b4d084e60e8212984f379c6f547af88b2217c61382328c671ebc3ab43478c660d1a25cc4b9148d30fe2c88418987b11c42188aa89877217c3b14c39829208b239cc84509f620f22eccce519ce176439c41c383861dc232cc7e50cb130de52d8471155230ac1c24c35919e1d5a619c5690c8130c632186bf0ad1)))) (q (q (ReplayFast.packedGroup 6 0x1d9e3b38a508a4f217c11987d30ec10f8e29383e2832f054c0cb4aa194b2155455083fa996f100c0174cb5948e1dcc0a944858b16121422e455d98d21572639cc7314a132ce126856a8c2f185c1564cb18ee612fa657c25f02612dc64018b7111c930e65288a9f90fe31ca1d9c23711190ebe52b83b3153e0eba0d1c1a3187132b63ed88a480db01b403281e4964b090454c48f39bf22c0447943738ee62c9433741ef86ee048c1b98a8700de2912039c40d052501ae039806b03dd32ae22181f7149532a62c7893701550d8e1d08b0706c5284e3b986471425329e32389b6994b29640b1836b07e1328e52c840306a22392598cb310455328603c807490d727544354b9788062e5a10ac2530df5082610482151065327e1fd8c9d945e294264dcc271c0514b62968a4c993311e45544c9794a215d45bf4c919356130a32ac65514a1237e20d84211495235e46b88df14cd29d63bb8bd28f6b1ed453a4b8d93d22e32646c39d071930863658dd48123295c048822e979b295c4f48b5a979708bc11f84b6978f084c5fa426b847209aa09cca57045e170c09c4a95952a14da265c92f09952dbe6ff8b0a96d30a043d285d6969708445a14b4785020c22582c2431691011e2de804695df1414418430d80da0c3251cc07d018d27c63798b688e6710b413989f0810f021c39949db880a2dca4bfcb6f02f2018a2e6c06f0b9907ee05181f303f62992060c03d0181258e3bf878b0759230621289f08137026c52d472b95e62aa2309c72b01450c365298073061a184a424ccc31452337c4b147ad94ae27a44bf430b80ca01ac1854661948e14d448a84968c2701cc036830a8a7f1de42c5875884270f2416d8c891356331429f82131499112e327844a8adb191c4c245258dba1492083c613020d15362a18660890f334451c445f8a9a39aa229ca4917f6271431e444b8f3e276c3ce8a2f07850f8e2a285248127027404981e486671f6c5e342bb9092296214fc91b0b0621ec5a2420f8662241c0fcc7ff152d06d672e87ad14ad02ce2728a1a80c309cc030409b89121182030c06114b502462e18251076501860308a470b0624544608869066101860308351085a1fba030c0910b160d4446080b312b6100c2de82c3057a026c0da8a49149a1b5436d86dd149e084438080a9152e01845a18001089a112c1178c69026e1112030c1b51492024452686d5149e084436d876b00b2058c0b2809b0862256c05984030b7a0af416185cf02b6162c1a888c1085a02a454b8b43000208bc6348b49026e017430d87b703c62a3c228893d13b201820dac0911182163c52686db0dba114a04dc95b0166100c048858b06a2230404d8091118229342c786db0dba114a04dca4d0daa1b6c36e809b08da025464687008137293436a8a4f0dba1b6c201858b06a2118422f84870936323438040958daa293c24e848718ad02461a888c1012a0d444608a4d012202a413a8a30812302441a8842d0fdd0256523856d14610246216840306a2024404a844d07f502560fc83e31182292404a80b3080616f415e85cf149a1dac1a88b4908860a9415d4095812221d45e64091949a1dac1a888c1085a100c538832f12b602cc20185bd05860af4216835114e21004526876b07c607e4460809112b602cc20185bd057e0af4216835114e21004526876b07c6292402c81f907020abc04a82bf05860af4524835106660a7c3a58c6915de2d24234846d041e02343708a4e812b0be4077844316922e3c24e83fa81230ff424e86d3055e025415f8a4900b22e3c5828419013606d40488382960b2d0c3708a4e812b292402c842d012a08bc5a186e1149d2bbe5248443045e021c541409581360e1c04a8091812206a24dacb47070925f64da877a92b721a45e6409b8136024c0d4468f8c2a2f2a1f1c3511182163c526827514610aee524805918420be20fcc1f906a2173c51841f983f20d4451841f9992229344608c65148e1dac507861b0166056c1f081f912aa256c337886909d21a3c15d886917990aee148832707c615820fccc9107c2056c4608a4d0ed62bbc6328a4712920abc3ac832f0c3602cc64b85bd057a039c4be82bb149e07e46348001152e1a6459c497d90d2283c30d876b02aa19bc33a84e90d1e0a44193897d0f6e1efc54b8b39034a2d2c119497d941e25f4464856111962c1264bc869179932461a8842d08060fea631c77318c515b62c1856c991f02bc634472d814e1cb2646ca49149e08440548583152e291c00084010b7a2d0c63482bf0832023409b81e30906083a645c5210f8d321e43487148803100450cc2c10b7924fe50c893e98e3056c604c1ab03512da602a822a9183296c46083508a5b14b431d4ab18ed6186c33a496d90d224cc63848c184e628bc216840307f51e1e20783fa8e53023c63b456788b2159c11947038a6a18ea204c9f308120a622f3c7730bcd02ce0598a5a8bcf15ec3ac4449842211222dfcb0b17fe37f2059c273016515fe0d484b18c3a1ae456b41f183e227ca229c937174a02aa1c0c5bf10c502ce1a886470bce29343b58ab1047208fc46084530962162c36a86db0dba02cc52686dd0db628bc499858f174a02aa059ca490cc61e1c059861b149e29241088a4d0702283c08c822b157607e404685f115060a042218075026e11440f140b3949e) (q (ReplayFast.packedGroup 6 0x21f66ea879910f9297e1d6873508b105460a888308e2f1fdc47d46c38e2e293a2a3ca4f0daa1e142a343f58b9e0fd2018ca5f135100b6016803101c5105e58e83c0865b26a45e88bb70d85080e1968203082d2d963288b648867295c1298432918f287c4634be18c3a2f8433b4995931e265441d4339894612944f484fb067114f649b853c897b291c29784bc95f729442c18afa935b0d4c2c244b9948e160c25c45b7935a16da68bc58b0f42293268ac21506d1344e2168061194a10c45294c4f821a04244ea84df189d3446247836281e7304460780f501e62de225bc24308060d244da84b708322e52513c127144d2d5652c827316a924fe1ae824e8f1f27943c78a2d127d171e52784890b8d343e64084c319e534364248c0c9207291c2c18bb28dfb2bcc481446388c62b24230432b94b20cac56486fc89a3023c268436d905e0db220dc41b0842299256dcadb0c8532ce65985e287670c9c10a83b3114133fe26d8a1a95231f6c4f48b5c934733fc6fb43af8fb62a42128ca5704a20ee41d747bd927a268c57180c68f771eec3de8bb71b45342e49b87d7174a20c2684ca59085a334a31cc3c90c7127ee4fd8756927715dc52945dd8aa624ec2ee4d07848e1d5a682ca59081a312a4fdc24713f524b62c1892c9a07160c5bf4d0194b210341fb450f8b0624bc52a44f9949e143c27c41bf837e2fd22fcc8690bf1304e07a80f7182618da679cc89135533b667d8c0c8e9709dc3a54a6f94de2942649c279159d00760108023003a11c464941db868e362a0ecc1db03b206a266ec48f0912295c3d586b1088d1aa621384250c8e1aa25d9cbb3148d305652887890ac9215e49787d511751e4632e88568e4f245439347178f22154c38b4b4199ba33ca311c62316812d666cb86af1829215e676885691af08dc450432b94b210b4139832a88bb0d8c22e8a5310ea2d621ecc773149a2c7430d852b0bad0c5e52489330f122fbc1ec850310021ffc2a785d1095a08b2003cdf71bf20c5c00388d68e43246c5a2415182a220ea2a5c23311d2152c390471b949e1e142a9871a8c03253449787db18f2219c5d2860098f321e463c424f94b612241b14235846a093a592c22d0ade2c9258fcdf7062e37e247fc6a30d3612a233cc901163e23fa0d5c61b0cf101a60f181eb00d206aa67fc8d71bf1335652b8cd50c4a2f341c64cfd884e0fe25d1c811101e19ba5c3c91b12b62d145c38a529343100c4d04477864e010c40e43fd880610b41fe431d94a611dc18e830680932e8c02445b3852a13a42de85b299f3283c0cb434799720d1c2614b2f965e2932595cb2b14b10f9608e83e4936311c4164824313620e3a67bc42715410f1e3b5899c878329343b5852c836b379c3658deb1c0237f45948b0b07da06d214ec29d07820f1c5254cf594921e242c783d890a72e9449788308383123c4298a5a835b06b40e086fe97d7173c2aa46c588e22fac36284c9024608ba362c2410d8933be30d8c4e99db2edc4d44ceb971a2e72674cd9f109b26a44268dac8aaf09cc2ab4b8d97b22e32112c831044a20e2671caf314a2163c44b4ce1804228e266fc0a911f9336e3ff84ca8077057c13c803a970b123c5c24cd780b61cc2633ca590806319a273c4e713392e363668aaf149e000c5c9822e8c9b04242b7864c89ef13dc35a84468feb24ec3ed89471176128c2a787f5171933564df8c4699a729643798554999f295c50f87db0ee1320e36a8c8280cf019c03881e48a23144452b4ccd845a1f543c04ccb8b160db2314ca4f0c521e0c474851a9487291c0758a4292b315ac00185e292af255c4ac4b2595ba1ed22cdc59b164915062478540835f06bc02680ed007a01440314cc1925e20ea65fc22b06a61d0a65ec23b0b8932862068043019d09be120826f060d13d652d84710696026a26bca5709120d2c36c426789ae13d41334c9580ce227a426c9a910ae21346d54bed961621f65f68dfe8c9b193443e4c9386962c92058cbe501622f8a635c8fd15c6241c054880b14712c9611785c31649319622a8ca298c717ec22f4c4f90fe19ba504ca5904fa2822625ca59084a0d741fc4c4994b201820cbca53148e160c48a876d0a6a065c37844ad8a0627a42564c1f842201640d44bc7880a166a51cca47088628e41174ba389d2115a5c1c279105528860e681cf0de5123e2478a2114ad27d64fa8247052113f611684fd11392a961398ba286830d04649812d050a31b45528c9482d3173c0b4492394a6291c1938922866b291c0228334881309cc204454d8a9a2932286c86918910d1e10983468093012452342138a1a084a134ca57149e04ec0f3809d04d12d2e2868bc68bcf179c5284a3598d629622e8c5d1149102e605c8a469183230452c49e7969629223dac94b0f6902d605a8a58880309cc20048f398c6294213fc27f149121b66328a508f431e84528432b97062962131c32b04c51ece6258a5a8ed3313c52d45318a62294a004c9e700111cce09287b2886b109c21a451d86ce073451a436394b6147422e427186c6294210ac2e1194102961388214810f029404346fd8e66296228dca4f0a361c72197ca2f065d015613e80548d5721b437e45e391e637da1d5c14503321aaa05cc5e30ed102b605680b9075529ae7258c1e90bb0844535885c80ef291c0758077018d) (ReplayFast.packedGroup 6 0x1636348818b129625345288a9715e616343ac8a4d0ed5171e0e685c68b1b294458186910316252c4a68a51152e2bcc44b455d93162624524855d0a7a219a2aeca490aba252c4a6858c8c03296c51084f48b1b16345798cc714991576524869115ca261c4c58a59149218d45288a5b131a25341ab84ff0c0209cc2ae4601930e25344c58a4909fe296431a8a510d2226341ab8bcf0c01157600b801314b215745f58c28979f2964139823d14b2296c5f58c291a261ecc2a98a4e89ff04245d284fe8c03261c4c58a590c6a08f45288a5b131a26241ab822b04ee2fac614860118922b445294b5d93aa3132549ca5310d21efc5e74635884624dc5ae446788ce293423c861b152515ee2bd87730c691bae3758982835729443238271035631ca0f9c7e3145107a610681f3011607a226fc23d18e506ae4ea81aa84c3098446e88d9046506ae329876b0c9a137c34181aa998f2944329867c89cf1ddc273469194a2262434883af10f621a45298a4d184a13d2662c6390dad034e10b80d30e2902ae57980aa989b137c67747098e1223a2348ca5b13122634526894b129a261c1ab83af10f621a443c8add14a6313411e89210d21320e43c83ae98e324bc43c88fc8e2f24bc38b4c6f89f21912348c58b105e1a42629cc5314b11a465288a4f0f061a42104c6830411314e2068c52986f200c139892f02a12fe64f487db10792bae2128c70948b2e644da8a449277360c6058b771422367c2618b931b16301457542bb94b2296c1a8841508e2090c45a8b73186e0b840af82ba85bb320c640800b19f61b846378c830dc2293c3b58d39145e296c16e8a59190232446958d831a1e2a8c16d8bfb17f22f9451380550dba1b6c2b7894506a20574520893a98df306c6374c9199f631b437084c3050a33cc63c4c839a72296452d82dd145e09cc65140d781ae26ac5b08aa718592a8e6968d0e8be717cc52947f998da130c55147c1980a130a2f9c7c1141e17cc3fc47a78f4e343263cc6430fc631be3d48a291a650dfe696837e96ef36ec5bb4b899b762e223e2cdbb0f8928de6dc8b888f7728dc3dd4c65946e3692511ca230f7530f65118da4872333c41c84bf599e22fd21a0c341198d306e1a08cc880170d04005412d825a331a3f1c12d1991190e096800a8c831f8c320463f8fc6190a25bc7e319890f261e4863e85b70f2416d40d781ae18fa1c0c40f084e0fea145c273096d059e0b3838085130a241454b658db62d921b6c36d14b526b64d68a58982f044468543d982120f621fec27307f926861a489a084df09bc5294be1990629425decc6514b1065e0cb8a4c8c532e946664587977a29422a6c6db0c5113f62c384fc8427084c2a647038e062932513cd1914a1282e0918be0928b251452c485790ee215a496c92d14a1155e2ab8a588e3f282c38f464d821619322dbc5b7148d23962318a5a8a7b24cc63c44f9822a289a16ecd391a56360c57887f70a7a295c16e812d05b6035c5658c1717f50b7627c8cfb05ba32e4661453d94b634e452c835d15e213e467d8a2f1a56360c65c8cc305ba04b416d8d3d18350b766938cc905ba1b0460644f99a722bc46958d83187a34e452c8af1145e296c6958d8309f234e46958d8314b628bc5788d3f0dc214f45278a5902b6341452b8663042a238c4978c908a7b256c52944f998da31bc06b853d17f621ec27c8a5706ba109465283f1101a293c20187b311c930f6687864705b6035c29e8c3d1a822fea27cca5b145e2bc452c87f7126e34ec29e887b09f222d44ad8a5289f31dac27c4d418c5a1b6c56e4c17926e1dac68c8c17163934fe3fb8a4917f224dc06b8d3a99232fec06b82db14b20da46488c6f1a1e2b2c5358c6d17ca2eb448d84551a36092456e44f9926e1fdc52786d50f0a0f144f48c1709f2225269ec2db0a7a21ec3c488190dc2332c5274d3b85b629646378d0f0f122b2c636815b177a341460b8a568a7b035c1e48bfb17ca246c29e466f9042207c3374d399a722f94698876b0c8e12fa698ccfb07920b6c0968a6b192234c436a8a629a73160c6958d83125e295269bcadd18a11ed63fd88770f6934c66938d3099df1dac6774d359912130c4d54d0d8f523432698c2dd1a623032699cc0d05b9343668682dc9a6333245144d2b9a6204b41a0828505b6320463680d707922fec5f28d2b14a21dcc32387890aea0f141aa8a5b0a06085c52c815b1a0a295c4f48a4d0dba1b6c6858b1c9a63002c65c8cc70f5233ec2764d2f88aa2cea696c0d705b534ae0968341050a3204636832b14b534a611f85bc9a4f002c66487a894d729245fd89c506fd094652b834904a1150e5178a0914810a361468d82805b00b411744ad8ca21e2425644878a86121a49cce4b0f922c5c49c8a6a9a4b246c2c1867895872b0c5678352964727a45914d23899e299c4ef883a8517106414589b49513100c5a48a88888f286c0a684469a4309cc63483fc965b25ac5e8492982a224a254ac9e916a20c6411942f985f224f454a4487965a121a567c243159d347e23e848b0b4132fe4468141197d34764468cbe91cb115447247a194a222543d04d1b900624124c2c9330b4112d64c186470ed6261411984e5096a19c430e840f070934662c78c1497a30114021866e927f24fc52d4b27948e2aec221807d164d1b4e3698af10789))) (q (q (ReplayFast.packedGroup 6 0x1b45f28639180a1b04606800b0f520f7417187bb0a4200ac0128a531d4a397452b8a5b0caa379c4978a4714e61abc2388cfb18da0a1468787e3098632045f28639180a1b04606850706a2392c52881b5148e29cc3fb8a510e4a31946cb8d8d1342100c2d7828b0f12163c2818355049605ea0dacc0b1bde1f3458b87e5089639cc73189d1165238045238a7306a229446fb8df911b623844c184030b5e06d416442e3898633ec52686e119a2099666c855c836b187456b419582be31b414281651a1e1f8c2618c8100da2f9431c8c050d82002c3d48cfb181a0f747528a51004a00ac32a81951cf6256c7048a51145e291c6c18a731446374c29081b5135a29320dacdd317ca291c2618cfb18da29245fd89a1138a2d2c6c58c650cba2ddc0da419582be05940368025005606546368a570fe233ec1428d0f0fc6130c6408be50c7230143608c0d1b06365c5c5800b0f520f745118a4714e6374c29082650dc22932132ce091b2e1b2c6c186391d4a334466c8a4d1972157436b8d8b1b3e2ddc4268ddb1cf61e6a0cac95b14a101b65288265145e160c0af877314ae296c0b28c6d050a343c640802500561954497806d05fa37540ca8a571bce39ec52885830ee63a9414287e3098633ec2c58a270aca2fec3c18c2d149e33445148c79180a22d46068cd9053e38242ae8d8314ba1eec6c587f105c614846328d971bee24e46cf8b76832b24fc21c8a4f170e21ec3c18a5d078a2c24448406d84ca295c52d802b047a0e5452986cb1ba629441328a2d145628bc2c1815f0ee63a9452b8a5b18da0a140b28d0f0fc6130c67d8c810056162c513856517f61dfc3c18c2d19a228a463c8c05181a3364526855d0f7614846f3806d140e2f5c2018a571ba639ec4558d970e4a302c704893880db294c52d8a510b06057c2c585650f06293c526853509120abc3b98a271492245443483510caa1ccc0cb89a704161d24461826d1306258c46884e109f6278c20783ab032a01b43094395949a294c48a886914a228bc2c183510dc214d452784890882269c52a8a53122a082c3b982af0ea2100c64f8195072a2efa52ac5870ffe1c9a17eca510b060d444348a550b1615943c18a4f116a0bf414f8a5c94ab10e439082eb14b90e561ca8c4284cb195457d8a4f11e6162c528858314ae0094015892f14aa099452e8bb7156509961328a52976f21ec27a4a55925e2952352c4030d492d863ee84f2958b090c14d40b393aa26dc4c180b30465094652b842304a1192673d87f10c910a961528a8e954f1f5c0a84a9389ee159a4d6ca510b1e19f2224c449149d004e52c8013001e05744d6407180e2325253eca59085a2a824edcd8b187926865238a49138a2f945fd8cfb098631b45268343131b1b8466843fd86a20ff24c5caf311f91d4e3aa875311f906560ca8bbf036229f42e149898ed615b24bec00f105e04621c3c97d070d261e2618342929b363432e48eb84f205944d04897945e23f2448c80b12090fd652c8a7115920fd22b2c56514a11fce62e870d0f8906d601881b48f57130c36b476398162ddc386cbb71b3d1bde6e988911ba916c62018b970526202c2d8435384560d4c4ed46ed88061bb21e8c2bd1a5107de0fb83d10ded1bb615e86a5847e0a52348c7890c8e1bb2324ce5b0cb117261518c3e8b8f187430d847117410f261e489ab16c22a9c31c41ab93ae06aa0dacdd314a6376c6f887cd0369157665c8a4d16f62fd43668cd10dad08266fe820887671b5453143a7925e24a21bdc48f09121d8a1afc419007e21ca104cb0b031906ae58589591bf906464d589dd01ad063628f8ac483171b5c4ee863e83130d7c12989ca82ff2934006c6910b8e05fc0c4818b001a262c4c3894b14a206340c88a2d0fee29443b581ab025228ac2538cc0832306343fb86910b8e0624638418d8d22171c0c48a510c8e0dec0bf818b0ed6186c40c818d001a26244c381290bae172c0c88951125e2ac4104898286f7192452883570d4a0dec52d8a4f0d22171c0c6817f031609142ae8a5915421724629840d074e00441f9870d14a2296c1d98a53141e186c3b586f48e1b1c3421888588e1b33e452946a58d22171c0c48af314a2062c38c876a8c931a442a885c7801a262c4c38c2f10cd0dee52c837b14a6171c5278a5b0c922bcc49f81cd039e1152324c98b001a261c401894b129a294454b8c71185e219a2e3c00d0d22262c4c38551185e219a2c6ca4f105e31fa1bdc691001a261c4c58c2f10ce29440c583c082ab29642128ca4801b00345278a4d0dc100360068a590846296c1ab8155127e28841fd8a59080505561ab800d0b1a29642118989129a252c52988690b8e2fac4ec837b0b162934528861b141e2a5c558876b02aa1ac438c88ad0f5608cc4758a9286f70d5c0068a590846171c1fd8a5b091211941bd45c784e629622c6cb5514b515963b98564801b00342c68867047a296c348808f112e261c4a6898d0aba252c5288a970c921c3c15785c704562bcc568870114a5135628084d510222fe2324caf30fe6162c3868a5b14a2023c63f86530a021a92006ca5b112e1634433894b129a294454b8af30aba1a4404781cf001a294454b8ba50c910036523800d0e02294a572c56f1a4929a652c8060912f293c2c6886715e629a452886d5149918d66808ad11119) (ReplayFast.packedGroup 6 0x1b4a0cac6631a2905262c1869f0eda24bc0ca8a2f06aa1d6c0a486db15ba1cfa0cac195125e294c2c18a570d3e1db434d86890a021a4c4f484fb04e20f145168a2b0db61b7415d8add174a219c4d78905095228942d48733114d15ee1a8857a8e7f1b745d28752832b24bc5298a590b061a7c3b685c70e7e1a2428086930e6e19dc2c3840709d21ffc43b889114ba09cc52b89e90fb60d442388243032a3354494473f925e28bc1aa875b0292192c36e8add174a225a130c73f04c11cde3448a6c872330141c847338e6e1e32114c22917811c4e4d48b888d9f02a43ac465d9972212232ccd8b0b91019e5248a4f0116019c29b4599926a166206dca1101b519262fe84b719b10e466688cd908de0e42309c24308e201ba03cca53064e01e40bd43958e4a0e5218fcdf7063e37e22fec4c30ab910d6668843489bf362c26f45fb99a2293c6c18b8b12761d8c367855d1b1517266c18ce909861b5a2c8ca530486076c5cb8cb700de2bb2132cc0504c915ee0ab8a40829f295c4a38c3a829b053c0a644df98ca1d8a21accb911ce10d2249ccd119b20e44261846f99721b5a21ac55d0985104e651828702f50fae52c835d09250e1e52c835113310d6e2128b6c86a7010c2748902868f090c5c18352867b0d6c5b943118f0a310a0a6c14d08ad0c2622a8bac85fb22a456483f683b7294c1218471062105ee529824308e20c22082cbfb01ae32e46618cd9149a29241a38c1d01ee07f206acbfb1492360c605876301e6076a064ca49011603ac29b406d86b20e32016ca4f042231d2015c10b021a15ea007ca5b149a29440368655135a1b84527800f08060d440148027004a00ac11e80c908e229cc1498a5d160a2e640828a471016035424f858317aa00b43ff8afc8193057c0b28c6d050a343c3f1844b1902002c3d48cfb181a0f740078d83144619540368387036a362c63287f3149a26b4725823d14a6374c3b18e0902f6268432e80311bb637c43e68b171cf603220bdca510b062f544388714820b29cc52e88b510f6291c405871281bf2f745c98bd916f9036e5c6879480db057c0b28a4d0dc233445288cb918da0a1468787e30896320400587a919f630341ee800f1b06288c201806d14b60d4472584c3004a00ac11e8a2f15e2327c73d8ea5084e036c52e887314a6374c2908de70d961f1c1548d9701be2e2c5fd8c2d036a1b5c6c58ce90ec6376c6f78deb1c0237f41eb83eb13a2104c7278e091615037e528876b0f12289c28185870dba305a06dca510056296c0078af102be0594526806d0052009c012823d0caa036c528802b14b60d440078403193e109c5788a4d0ed601b4012823d0f12289c2c386dd0a061ffc49b8c1705520a4c529887113ed036e06d82af0b0e21dc40587ff125e241206dca5106a2100c64f842715e229343708cd1149e32e463682851a1e1f8c2258c8100161ea467d8c0d07ba360c5118e4b098608f45fd8c2d036a1b5c6c58c650fe6036c23c847114a6374c3b180df1ba6294c6c18d8b197229343708cd1098631b45fd8c2d0dae202c5288ea51cf628bc527876b19f61d446f388690d9637bc0cb88650f8e38041eb8e09165227442098e4f161637f46f58ddb19d2365c3248b43058d037e2c388710632202c5a887ff0fae0a6c06f893d0b41036e75283510806327c5178e091b06362c73d840306a2392c6f380db11560e5c6cb8b991b3e294c6e98b77109a1b2c6f7817a81b7379c6c18d8b1c96396c17e840306a20a4c5828b9901aa00b408280da85fb294c6e986cb0ec61f1c6f78b171c022ca44e8846f0cb22c2c7358e6d1bfa0f4c4de8deb171a376c5ce879085371164268417b8f92376c45b40db81fa00b42e480db066e0cf421a402d8b2200b2064ce091c96379c3658deb1c0237f45948b0b13a2393c75289ea801f057c32a80c900da296c1a88a510052009c012802b0022003c17e8471149a1b844c489ad149e292426f8583148e05ec19382fc82f7100c582824317320a6c06a8443164e038c0bd893d0fee1f6c27744df949a032432a84df10ee24bc37742fd85fa29421c3ca510c7230b45f28cb117f50bf64ad8a528193294457882fd14a22bc45178655070e057c0b28655001e004401280270052296c03680c90dc229321c3ca470ee60a7c45a8439149e162c56a42fd94a621a45a941938bf62af42fe845e819303244888a51145e2bc452785af116905ee238835108062c145c840c98192202c30940c99baa294463682851a1e1f8c6408cfb02f60abc3c4877f0f061d1c5fd8a4f19a228a463c8c2d181a06d43dd85210fee294451788b51bce37541a8847110f629244e28bfb1c12294473d8af1145a28ac5178e4b098633ec63686af0e4224bc4f48b450fb62f944d08739121a36346328c0b1bde1f3458b819301da032417c82ed142a142453384cf15ae273c30e838683273a946598e01165227442098e4f161637f45268cb91bd607f417e417b86a229445178af108e228b4515817b116a21ec0ca87a5168a172c1d7890d03262a5446c850915ae18745d0461394a22bc451785af116a293c3708a4c8b5f21ec5a2444b945221243708cba872b1b4460542fd98be376a0dac4c3180a0b8a0cacd110b162064526417b949e1b84526406d9c1239ec0ca8dd519f6057c636828502ca343c3f184c31902)) (q (ReplayFast.packedGroup 6 0x174c60a89e903320efc047858b03c6180c2478357027e1a045e6413f8f0e2ac2068c8031181030e2c78666801b24bc52d822515e600342c586db0dba1b545d28a4f0186294c19380d10286122409f8a53125e163c57b84f4827f29243318c7f042a079c047808b15221b5452786db0dba2e943b587db125e296c58e8add000219ec42b875318d208ac4c789950a3a20c404b86890bc2060c51e40d1925e2a4400686db0dba2e943ed892f10ce18a44f4883111fe2592061cba50a1a1c02006c22515e60ecc0688a530186003452d822515e62a1430d876b027e030c00682250c361dac57981870c9618ac305418783f21c6209fc5410642292409f887715ba21fc315860a827f293c10a866310ba050c19384250fb624bc09f864b0c1618844c88997074d04fe11680010cf616344178c690456023c0458a33027e215c04b898f132a20c42f08505147a06a432386b9030503461128af3150a216c068876b0a59034611680c3001a186c325862b0c15030e3d68a5b044a2bcc542818706422fec6968a490cc6099c52983271baa15044338e5b19f62b2473d861b0fb624bc6cb8ea51b0634ac7048a4f19a20854061826714a6296c527822515e62a140c38321149208543318e5b02220924386845518da0342061cadd045a1e0457188fd19be000433d8be518d208ac4178a6b0232379c2a287e31452303451185211972330c66c82091492198c4178be5125e22fc3478c6d1072103408d8181018508262fe85fb1b1637bc2e487cd12de0f946ed8b69193637ac2cb8b290bc608c410443218a82163c51d88771871099e1128187125e2d7c05541879cb6061c1128af30ffe1dac133852d10fd061e0c38a1f0ab22e942a88c82830f200c3ff81870cc6294c52d822515e61dac52780d118da1c3412481f90e310636190848c81a3294c52d8a4f19a20c9c6ea822519f62bcc73d892f1b2e3a946c18d2b1c120a142018243005e03445fd884501ae379c3f18a29181a288c2908cb9086a362c26f85c91bde376c3e68c9b1bd62ca4118818d161637f443e8df71bf22c042f188e116f2130c5c9856881a32bcc542858f04ea30e443c80d11165061e3b58a27149103461408a53064e2b24201817b08e22e5c12188d5005e116c2188307030e0f9406885ea84cf1dac5af8758838f2a142c781c71871089630d87db125e296c46b83eb0b9e12bc2c586db0dba1b545d28a4f127e1254529887510b614342d08b1d06461c9c4898267145a1e4441882251302263c4c888c5075a0f0422c44af94b6235c1f5876b0fb624bc0b388d90d3e27a441843c1895e0f0246cca5b06ba2dc213fca490b1e09fa46bc8d10fb624bc46b8a5b1006328a46bc9e9106114462c1850f12b61c84517851114a517de52b8057195903ce07983da8973291c48a84b88327318c2fb819291ab090c6494105886e041241bc833163220da366c3ff083e0fe2249cc610d9a124a468c0570f21002e00587a919720d021b5c36b12f922de3b58af31952200c3ff88010b1e2c743ac8a71080522a643f86d2912f1b5444b47ab8f562e7244bc78519c521965178c4a908b2c6c2c18b7e8a53211c42286e31391102e515852884c7102c131486394222ffa386c215064e115446b822a8bff2dec31e80f703fb10dc0fe411b84560da408d811883e307c420c443d946e1c345c44437982217fc6074367886e10f209ac36702690aee59b82ba8057291c29a891500562352426cd970e4a1e523ebc4e9052500c66c68d9f00610a9e56982a689f3339c27c8ce48047008c0108b7c822b044c08a875c8f370494093875c8037006400d8b7c8f2b302c56984de8f230dd452d471f84ee27622a2cc7d07910dd63b583750b16191c34f86d2861329643318369061114a648c871e8a4b151429485248f1b1b5c07a863c8ee72ca475288f48ec7045c089856a8e8f10cc417469b952e09c21e0c7350c890dd634d837510b60ff436e83c086eb296452b842506ba1b845278489059611941ba47338fb630da34dc73314b2294c52387db0e8e24fc2818a49032a3444351869b16b51d1e52786e08e7f18f4132473d80860c9c1218477156e2ee2399ca5914ae0fac0aa8a530e661b8452747338ed60594218835d19961a7c0b3468f8ed61a7c34986d28c4f292c17c455d90d226122a0c59318e1104e08a81270d1d0a1e6218c0882971a7c02b858302961b540a4414b949e160c02b869f02961a7c02b848914b20d742c1876d06c6162c34983c48297294c393814b0ffe2c740a441df8e7a18542f8414990c60faa02bc14912b6015a0e1cc330ab906961968dda832332240c841a3949e287c313406f834a070a036c427085a20ea02bc1490d3e1db42c18057145e34940a587fb163a1d6a02bc1491236160c02b88791689015e0a48a590b06294c52b869f0eda090c20187db0e4224bc5c3873314b621ec2c58a4f194611c4209854102ce0a1c13c806f00ae22e431386d30346077c55c885f00d91cce52c85830e42144643d88b484cb334413241b39a5a07cc1c881b318da12dc249446f904a17c21fec50115cd0aee2378b9c8293296c0a485830e4e052c3ff8b1d0d261a7c3b686d282931a4c0a441df86a20ff45b88cfd02a1068e52b8a1f0fb624bc1a883fd16e233f466785111252077c0d141498eda1a7c0a48a4f0daa) (ReplayFast.packedGroup 6 0xf66752879c85ab2d0c16a42fd884e0bf21e5c61314a5077e0ef8a4c87831dac209435b86b62962084c10916b90efe08584fe876f34c452843b38f122d921cac10f182d0dfe08783d884c7126c13143798da629420f4c1e9149d06260c48a5686eb27e452c43658622190218ec65511310c4e1ca884c86230f2425b42f9881e132216ac0e5019224f457742d197f631b406b8be516361922150ca4901da013417c42879972330c6688cd914ae141c72e8d831baa294c72584350bf6362c6f785c90f9a376c58b8c9b1bd61f9459489d11cc639cc327847306de145c30487231c9e2c2c43e8dfd1bf2236c470831b171a130c5bc856884ff0dfc4d54071855e0c42032c0710f72031c032889e835f14843e4410394ae0d9421940db882a2b12057c3cb138e275c06d4099894a1a8c41d405382b608440d7400d94b200340298099015e040c1958a5a84cf331c69b414b885a055c37980b4815f1ed42d187f70a820ff204cc00d00a6296c081815b145e052c2d1894480a7014c081832b14b5014e52b842502060034497895b0fee294c057858f01522bc42ca8a4914b60d7413f814309120b2c2598211042a2b7c3ee84f3108e14a437182670fee24bc52b835d084a12cc3ee84f30286122456f8a4904220b2c0ad840b0d421a7434589ed094e1864251824b15d608bc02980990a3a08ac0008b1d1009099e418850504cd09fe0578af1149e1b5453140af801a1fdc497827f0a8202bc52d828714ae0d7421284b304e21f7434f86a109810a1e006827f0fee150405789ef149d09fe52b810302b628bc6828a5a84fb1e243fb88ed125e293c35e86d50bba09ec50b83130bd212ea13dc6c311721a7438b426781922baa118c64d1871089649789068413163c0548b42837321fc3168c72832b2a1454f4187883227cc03e831c830b24442ae414b94b628bc0a5411b94b210b40ad8a7d07f2342413d818512f9040e006876b0c36040c08d864715ae1ae434381870ed6186c62784a10f6a2c740ca418794b6191c52c806114a606e40c389ad149106e63708a4e832b2a5c44d418794ae0d742198143085a08546348c1e825301640b2827d0e59046e0818a59001a1dac30d8c4f13aa24bc3fb854114b626742b686470e6e157c2728ad70976295c3458125084a0d7441884cb0fba08b4259854c820700343b5861b189e27545788a2f0c8e1cdc56b868b0d0e046c08187b50b0d040e52c806114a6296c52b8103149e1b540a4411b8fee132c2c3410394b6296452b835d127e28243a340ff89e212aa006c00d14b10276527814312e1003652d800d14ae02741ae81870cc610943708a4f0286122456f80ff04ee230207fca4f042212240a1815b084a1634417808b011a0a1c08d8a80815f225434986950995027e20383f6813b027452786e0813b003452b835d030e10940a1809d04e60184219864714a608546348c1f0d7206e4558409d801a061c07f892f001a295c1ae842509661f74244861b0ed6061c0b1809d0daa059c38787050e22089404f87dd042a2b1c529409f98d202bc04f8ac714a6099c193844f168e04a204ec5cf125e003452b842506ba12240a18adf09661f7416581870422186c3b5866304120654579849d09360f841f7819d013a162c5e1882f02ce0cbc54285930002027c343869f0d321a84064822d0b7a2ac459c883312a222b44bd409d925e1f74108848902860d743f581e7188631a404e8103000202bc04f822f017616f416a82d905a20c9c2798a6514a620040fa85ec832b173c52b835d084a12cc3b581950b1620bc0b3871f046103fe3708a5707d6126c24e8af301fe162c0e781cd08aa191c4028687156206e6203835a81ff295c212835d0912050c56f82cb0422079c621809d0206191c117804d007e01440d486b901fe06e45588a65080e0c94147837884cf118c23c8606844b1c443878a5706ba109425987dd158e0892118c687156108262e7820915e626b2104c16314ae0d7421284b3032a073c5de4195828612543f58c8e830f296c0c38a4f001a295c1ae8a49084a065452988b707d6066c52481870ed6163c0068a57182a33d42c58728815b295c244835d015a11544178444832b0034323876b1492295c0ca8a57084a0d7424481430ed629240b281630862082452b83ef015a0db2104c20907c2332c51342099492295c212835d0ed6327c25f419587d62bcc25f4187949224cc13f88970297052c1ba400d94b60034195800d030e08240ca86e1149d065652d806114a62b4410a8c690dc20652104c187001a29243238a5b04e608242b18af31359082652d806114a62b440b2816318d210c403c4187801a296c195800d030e08240ca86d50ed608c45798af8846300342ab41958c8e296c216806114a6293c0ca82730aaa2bcc1fb8407042a198c30d876b0cea128434386b904e2307c54b813d076d082610486e0844b198c5298431032a1c1464c86068413061c331800d00c2294c52d81630862173c193861b0ed609cc5278195042a31a411b885904120184529832714b6293c10a8c69046e00042e7876b15e60f845528a1b09421a1c34d420984e610b44ec8bd1054228f20c3ca490ed629bc0c3800d085a296c51783f106a1061e52485cf135a29243c787db101a293c2e7858f12661dac0068273085a28bc51588d10336))))) (q (q (q (ReplayFast.packedGroup 6 0x296c1a8876b149e1b544068785112e28c41f881491656109c52b88030fb6250c0a885470346012c2c488c6802f0014499858f002e28bc377887910ee06e200bc03714b200b400289330b1e296c1a8876b14a622d443d82e105be314408d8a35145628b42a18017100628841b585a1049e1874486864715ae142434386890d161a040c7847b1305012e43c8877115100de3708a4e805b1fdc002862d1266163c52d8a5906a2294c238802d006e21ec4c5804b0b162c7412787d51402295a025c0050ed6289a01bc72b064100b62c78a5b14a611c40168aff145628b42c7850304f900b65278a5b112e1e1436a835113861c6c13d400594b6003452c835114a611c4016842d017a2924016805914b2296c1a88a5308e21dac02682150422005c002808b04122a3c49e86ef10f621e443b8aa910fe08c434f8354800b01ac0068a530ed6296c52c8a49005a013410a8017085a014c1a8847100fa1b6c36e856f006e21ec16f86470296026435c8c1f026e04f411284310de62aec48689190252012c642892f008a08bc00484cd000a090428486e50dd212d42178a1511ba26ea01bc07d0dba1b6c2c5806b14a61dac52d8a59149200b40268215002e014c1a8847115520254472849b091e120c323803700022a5c118869f074100de1a8814b0c8e1b7436d8a4904220164216876b006e04f42bf836a806f2924379822b157632141fb823d006e0ffc56e87d90c4d02f61938b0504e6164417082df18d21fba03ec06b14a61dac52d8a59149200b40268215002e10b41a886470e322014343814b15ae18743078a9700020dac379807d0455026616f8215085a2b5c30e836b08621bcc03ecc8502520114338406b94b219543b5815b001a294c52d8a49009a0854634823b06a211c40b2816314820f841c2861d15ae00b4000801700d61b6c36e8a970d1208c2035c68702cd005e1088059085a0d442a1814b002e058c09e836b0352191c2584051888a1dd432783d908e60dba026c6e1149d00b65248a5914a6296c238892f00a20844026887b05be0c9c1218663086220bc09e802d00fa01ac0c68306805b2fec52c800d14a6296c238892f009a0c9c5248051042a0b7c081834718da035c6968cb9025a2124661835108062c1412182dd1b06379c0168e5b00a61f6c6cb89c51c1237547258a7b16fa200c3e180990a42178451e803f180e29142f183070f8e02f458b8be516361f941b284931716302c4a08b29174e39cc1fe813906de0f6473d864e827328bc73d84fe82070134497887b00a61f6c3fb85a110260262072c31105c5013652d8a53125e014c3ed800d14b20d44238804d064e100c1218b0503b60f2c2e68a45100600fc51e85e10131022619b80e480d32b741d3404d8fee01440068a5314b611c452c83511552292410a802d125e014c3ed876b064e171c201824317422c140ed8b990796291406c80ed009a01a40ad816307de31a4095851710b101a601f824308060d4404481570132211c40a881700d1022622a83f7172a211c036406980c606ec33640518dc2293a016c0531492296c0068a5906a2294c2388139042a08440a18489011221ec16f832718d200b4331882e805b0144634848902860844212892f0fb61dac3fb80990b42203c40886470dc2168c344802d03d6141433881d9003a01a2028c40304862c1403580511795022652d81391492294c10a8a59001a0d44212805308e22aa40448c6907de0f840814051807e014451e406b94a601f4035830683ab0f641b741398dc2293a044ca5b06a2294c2388403174201e45cc83f70732115404488e4820708ec646882880a7191c02940a787b20f0a029ca5714b6003452c8a5308e2153402981030dc20a2c524808b13ce029c2c64053801a295c52c842514b60d442a682cb077a0eec5298cfb149208542838e5d17f634b44e28e0908e237547258d97125e014c43d82df064e379c634813914b2296c5248a5300a621ec497800d0ed61fdc2a885a082730d1c16e840318da219465c80d7025a212460684af0a4239ec333858317ca2c6c1b285fd109a10cc58b87e508260dbc1ec864f1ce62e9c59489411bee2c044ac8623050d014e52d8a4914a6153410a8a57001a29641a8847109ea07342aa8a5b17f634b42a68a57197204b452489c514b2294c1a884f50b1611c4395886d17ca151432e8ced0ed62aa41978425096608446f389490fba38246ea87f71cf6014c35082d480a70edc257852117f629244e285451986162c0068a57084a296c1a882cb0776050c2448adf088633ec10885071cba392c09c84c300a601346368537108a07840ea81c319a23394426863f08662e7458b8d8d0fca2d642098ddb06de37ac1ec843511ed15561938403048611542e6455188e2171c5d08663185619ba2a6c6e1149d14b62198deb162e10d4296454581ae277413f44f18fca302c278452d8fca2ca45f845298f8e250458b87728a3f39cc27fc4ff0785145e65782568a1b2ba41ec44ff8c9e0f62278c41312820dbc47b83d889932ca46ed8bf71c9611143ba864f07b20f0c239c47309831fa425285071cb512ee586864f1c9e1dd225bce4f088912be6cb87c315a6288a1efcdfd07bd12ae28f87e6894b27443f3444593a2399221acdf11c0510ce6f787ca882b190c3d444139d4a1fb21fecea50f3d) (q (ReplayFast.packedGroup 6 0x104c01683c280971c2447c403790d20e9a002c413161a0012016c5070a1900866c18658801b294c1218327030d0016334851e8007296c00189330b1e0014434800d145e262c3ff8801163a071a006ca5906a22dc4002800300c22fbc52c840306a22dc40028003001a24cc4348a57084a050c47584b30fba28ec0618ca302aa01f40cd80ac801b21a40308a4f112e0d445b88a4f101a154c3c286d51266100c1f58a3b14ae28b401b88608007296c52c802102b601c45178a490cc601ac002807f0006200c3ff880111e22d3c58e8195048a209a001c00d14b201ac5248663000a256c0108157008601fc48b80811c12392c03082dd00e233ec0168bfb1a5a27144348a2f0e2a2f942a281f3181a12bc3868dd30a421b2c6f387c7162e334465c8cc319b2365c6c18b8b000624bc73d80ab19be16540298b1d000208ac04e80771cb6020c0898125119e2abc2468b7b0892362c42681371b3e2df44d4804a80a72924497800510d201c45178cdf001a2964035866312b600840ab804300fe245c04089131c12392c03082dd19f600b45fd8d2d138a1c545f2854503e63034257870d1ba614843658de70f8e2c5c6688cb9198633640ad8d971b062e2c00184030ed60d443ed8e7b00a61f6c247848d119a220c44081b104da175c494865713ca277c4a481cb1a3d014e02c891702ae0d443ed86cb10d2392c13b845500a6023403b8e5b0892227c09b8b7d181625045948051174e393c3f48b0d082637ac1b78ddb07b226a43278d9f1ce6362c163895d16f5016603280b505fa033c036815100b2176c117404b9bb614b40258e6a81072de416384f08103073c697882e80ff00b4524800510d200340388a2f0e2a2964030895b00d6198c010804302b6127424d800308061dac1a887db125e083c19885a10db6183c054880301a2039c05a82fd083e01fc524866302ae1c34021815b093a100c1088351039e20bc227845b104e1d2c2e28b3b15322d2405f825703020c9412d825d17b6020c19d8089010101fe03f8a59083e2924035821100061f6c497800510d2123c19984830542023c52585370a0a068441b81ed104a0b3c352407f80fe022c04684d1104e233c2de897b10661a3a03fca490422227c0f181ff03422f9a010c00d1c12392c00286cb14b2018416e807119f600b45fd8d2d149227144348a2f0e2a2f942a281f3181a12bc6cb895b1b062e2c0358cd105a2362c3f98c6d163632e42e4843d0f922c5c001866308061dac10883510fb624bc73d8de712822ca40288e4f161a37ac6ed8dd308e20c9c121821517320b242e38b050042374c2b8888911162cbc1074021891a134401086f71126175c2c588e503c604f4218402186a2083c2d08249100610c4095804d166204c4010839d04be095a028ce4b00a101c60358a591492198c6518277105e0d445b88403000a018400187db125e2ebc0388c6d02b6055c67e83f10d9a0c2455d809280e300347048e4b14b22924035802d1bce0014365806105ba27145fd892f10d20d445b885a1122a2f942a28b1b036612bc3318ca304ee20bc03f85210f8e2c5c4ad8d971cf632e40384093906210ac046850501d203bc0788a4b171e080a03fcdd30ae212341b1407199a20c4466c8d831c9633ec07285fb1b1625042e484c8805b00140168869145e1b54035892f00061f6c038820f143e1dac2ad83af1106220438586f880e3192c0388be0805b00140018a5908060d44016406b80d61dac52786d515f100b643487db125e156c030876b143e1b545b885a11226220c44083c1074e27944ef8cfd005a0eb2035ca59080600140018a4f10d224bc1a88a2f16e2168451780610ed6287c36a87db125e21a42ad88cd110622041e083a713be33f423f802d8efa059a001ca5b14ae0014524807f013a21a452c892f0692100c049806b084a12cc3ee8489028608443b5802d0b161b6c63b8a330a72083c26880031102220c46588cf03be08ca016c00510d229644978a570692256c2018a4900fe0274049806b084a12cc3ee8663005a02f452b8a49013a026452c8349084a12cc3ee82cb07760844201800514d2059c1f78c69033a1a7c3508239019220dc2f085bc817b0d6c401827700a6168204cc1551779024e2128a2f193e055422a407f80d629640028a5706921094497886914b612cc3ee807d0daa1dac57c407d8daa2bc4517814900e31c3c38888ba80d701ac3b58a4f0daa2be2016c92f14b2001443480a904ea00b2035ca4f14b61b5452b8af1145e1e0c0a440598422093409b83a70536123c0f181e5012620bc04b82390705014e04e882f0b1a08ac26881191102220c090404d88e229ea025c433162e37ac21a8b29174e1fa429684131cda0dbc4df83d912b212ea01bca2b145e33f4062401f803e3382016c0a90ccd005e00f802118d500163b58a53001a296c2388a5906a200142c78017064e100c58288d5005a00dc216827307ea164453d82e105be10c4690882f027a0d542288070806f00345298a59000a005c20188d5005a296c2e3876b006e28bc537403794b6294c1a88403173224cc2c788b50af629045b8887b15ee058c0e685a1145621941fc836314ae109c2fb848f091a1f6c1df8151074e086c4a3853d00de26fc4918b63124a249c0d3833f092201fc19a87930eaa19da016c9330b1e) (ReplayFast.packedGroup 6 0x2eec06d823283bf33440ef816084f7037c26142758696093a136c1b909be130c132425f929a06920c5c6cb03150976529847508b227ea0cfc19f022e0202018cd970061096e39d89b90c89067e6e98a53161a067c040cd97010108c64d986448437184456c831883570d2c220412d974e1fa4102836f07b208641128e6d12ee06ac4b94005949a291c0968005149229442ba8af3192e331c36e8a490aea0ecc101412d843629641188a4f000a292452b893f0b1604b212bc0230f3633aa10dca51148e29345298005149215dc40087ff163a04b20eac21904360752053c2190436029a0b0c71315a6059a09fc13f15a60582120cdd517f908fe3cc8baa847b260c30b8232833b067452341c39bce070a118c00509b2291a109c213090e36341414191954634b40c842259cea2a7210dce7307f908667398a9c8423363463242059cf6104a0ffce7b0c09078662e843283871f1421941b98a4210ca0dbcc5d0f8d06c63e287c683171f143e44187980a1b020b3c32d171105861968ddc827f26a46ee413d8876026204ec09d030d04b60f08a508243058452b40198daa059a00bc019002d001e18f8006823328740e1410d827a296a081c103158104262118120803f006400f40f383162b6a05ec10d021102760d887c0805b0f742574021981a1e9c25740118c8e24744878a670a1227345584005813a295c52d8a5906ba07fc5278205049e07340e78455040e1fc46f381ff149e296c04e8a5714b20d74102824f148e2944526876d0b161c0c6ea8cfb0022365c27381cd039e11540f08bfb19a232e45f187f91986336407984c30b06191c1e2813f190200846ed813718da18e46c182db025a06e408c8c0d07ba12bc2908e7b1cba38240168deb036e037c05e8004840f2964595800f148104fe2128687027d00460ff8a4f14b6027452b8a5906ba081412781cd039e11540f18011148108165268a51148e2bcc2c18b7f0dba1b6c10b820395ba07220ffc6e11499072e4468d00839324bc5d288fc836f130c36b80ae832b07a41da415b836e291a029ce5d1ca2398473a872300a505565298a47122a21a42c181530d8d04c65798148813b294404e8a53148e035c3ff8131149904165298a0f10e2212a06ac777122a072a04ec09d14a100866368cb919a22f8c31c8105004102765238a5301aa295c52d809d01a205545de40d5948e294c0ff8a4d0a6a1db45f1807f190201dc0058d970d96296c52b8a4f091233446e98e5d14b239ec068835d02b631b426186470c720e441ee84af0a42382406b895b0b06245433082170ffe360c65a8b1d171606540fe8d1701aa392c2838de70a510656529891510d214d43b684651831056e52b8a4703fe294c0688e7b149a2f8c03f8c8100ee002c6cb86cb1ba639740e4858b19da33ec65c83dd095e330c0f0852117f606541898e0910d2065c5078e4b0a0e056a0e4ca59081a295c52d835d148e294c0688a4d0a6a1db4527848906e2110406b895b0e2a160c48a84b906a62ec440188010ffe28ac5168c9f02a6269c332866b0cbe233458e842708b20a542c386ff0e6a072442a877b12c507fe0ff8a570fe107fe5298869148e294c579871483fb162c31d41eb8f6e2f520caccd119b2065452741e58be6294c29a876d1562286c20389cd09d2297c0e141e394b21034446837483c3291c2ba87890ac9077e261834283b3291c2c08b9a81e72f8c63683c905b607cc6068d831716302c07985fa81bf365c1a180df0131072e5298535062a138423a41c7948e1ddc30d85ab09ce32cc2b582c3136e2f4c20387d6838727d43a641b9949e2f8c16d81f3037203dc0d84195898606520ddccd1149e2cdc117878d173906e66688be305b6291c0f98b4103fa09fa0dbc4db115d06ce35986b70dd502be7358e6d12ee02ba0d8c54500fd06a659a8d00834f28bc28741a3836e1dc20d0cb9316f504e632a8c5a8263294462d857d112900b609b813116520fb472e81390cd200b2062cb9d1972031202bc057114904165fd8cd117c618e465c86d7149e291c0828212833b14d45d9419b9816137c011879b0d7e09920cacbe3148e17fc0e1418f961a308409c418d949e191c620415794a60eb40ab41878386130a0b3ca1f0c5e1e0c2a5416193d21f6c4d7862506ae34445e6415b9bce14a20abca0d0e91052e235848311c9052652887831259050e523852b09a504f6411824e82731e645f64137984e10d2098cde7086504a652489330ba9048621389ae800b2ca43e483ed0fca001208dc51914b101465798e4b1cf601447048ba881df03bc52c4119825a1052081c40304e608fc15e829880830b0c02040ef88462daa06dc219040a295c3e982071769031664080c48083010406d40e9873e0e8c1c540e5804630c206bc5830e4d03465178c86819f365c6068b8b0f2a302c5bd84f91421031663684c3198900c60188dda818733fc11640bf86f61182056cdf705ca02b205ec0f7086e32ca05ac16108ad02b62b58cb310d626da04ccd97054e0f3a049c4a50fd2169472e40898a0e2c52041cb0d137e0f544314081961a2dbc5808c030f2d01fe16d8d0e80fb010c5884077983628a2038c2c3172901b65c687aa80d737dc6fc831b11b6130c5c6838880cb2f743cc406183e634d202cc87b09e9014e30683fd014d00b672e87e914ae))) (q (q (ReplayFast.packedGroup 6 0x140c66383950b0d00d652c8a57007e001c0348c9d14a200d452489ad0c8d01a63d98068806b295c52d835d091200fc193800714a2085403480350b161b6c36e809b174a0c141808a7708aa0fa41f78141026a2b7c221807d064500d60038a5714b60854034835d09120c9c528803504ee09e422a83e907de20bc0a0813501362b7c22183050ed601f438c403594b6001c52b821500d212741ae848904c6010c1938a5114ee3284039823706020bdc181888d11ca1dac0e6882f0e322aec01a85830e62031c51c820101e20a7409d83b101fa106c655849880fb02a42c180c680d3296c1ae8aa90ed20c0422a8a76807f296401f8c9d116900fe0348d971b0633ec52880030dc2320463682851a1e01dc6068b8b05ba288c3238007135a29245fd89c5058625e452d803f14a2001c03486470942216c54b828318e500fe7258403116a0d4446a8b991c1201f472d8de70d96034413d8be5162e077c01f8a510006130c6c18c8119f632e406f403f92822ca401f407d94b60d4412184f5073a1d2c417406994b201a464e88b480d301a420188d514ae0d241218a510dc21dac3238327000e26b45248a5b09ea171c2448471173208542c581cd105e2c141bc80e708aa1bec05d82af073613aa03cc12b025e05a2034ca5900d2327445a406994ae32e472e8d971b0633ec52880030dc2320463682851a1e01dc6068b8b05ba288c668876b0c8e130c00389ad14922fec4e28c2d05861b5c4bc82570386022427a8e090b1607f4479888b17ca37e46f380df058d001e0038a58807f37ac64e82c70b4a0142003ca5114a60c9c01f827314b61dac03c8c9d093a126c5648a6f149208540038043081a29dc02a8073046e0b04417888d029601f4525820d040206f404583f705460382003cd8314a20b7467d800319021dac03c8c9d14de2fec3708d2d00c230345118a53064e00fc139806914b6292410a8e090012126c24e8cd10b8e191c2618dd518da0b0c61684df0486100c52e8cb702f60f2c1478aa507a20d645e88a9b07220aec4b489d3000e097c5b481af0b1613d46f382ca837b10342dc81f10379076e528825f05b2268203cca53116901a65298327007e296c52b835d0912108c1398a53048632dc1e58090807f296401f8c9d14a622d2026c04314ee08dc4468c530e5a0da201fca5914b6294402689e914a6090c201835108e200fc2c586db0dba13d44728ba5091e01a201fca53064e296c1e5807903b605ec026847106a2100c12183270fb624bc01f8a510942191c3b585c716d21d644b78593074500fe1ac8a45100600fc27943ad88aa0da43ef85e086c320bc1b043a38506219c314404d94b2296c52b8a53064e29441ae84f502f601e41e584030b16073422a847714ba01343d280450b8e2da44b484cc83ab29444d686510ca6163c3c481d485b3160c10b820283ab080c36e876b0eb504b636d86dd0405024e0968ba71cd6024c0ea428f8822286201fc03f05b20a3a0d1c62503450e7e3238789152504663a68b2d0231052e0a58a5a84ff09fc52c435f8486297451e880309dd0c5e524858f062d0aee4ff82ba8697295c244834b0db20d7c048439991a61d7a04cc4c318da320409f809909f21c5a1c8c9cd0d6e19ca025c04b11d10e263e789c085fb0bf440f84cc835306a452c437b96e611521adc429083a15cc1ad4321817a0c821b8c2331306111a1b5c41704590d662388a7b159e0d6200ac6b50029013e5c98b370886013a1b2c2470b690b0e6688c8118da0c2c61685fc81db03b4027423f815e08fa027c03f0586013a040c3d9043219a4586876301010356529886901a90d6e2628b9317b22ad4081433f94922fec4e2865a8677141441a42f98c8e15ac4ac84e50d6a282c33883bb05f104f6243813d17ba1e6c55740918db2024219bcb8118d503ae07680eb0b350cce03f8c810c7a0cca19acbfb15463204229833389862fca197c6ab12d90cb652c842319a50c8656e852516490c6e05e8b2484af1c4c12b816686232eac112430d97fa095c12f430b9546320463684c3185a2fca184c6cb15590c1e586806b17b901b67358e6d07a626f403642fd90422024483425384a627c2034c7db0506335403442e394b209cc523824b0a5e10642d842d786a211c421c827510f633541d342d39b2e17f44bc802282a3288c2618390816b24bc00287db148e054405a852b174909fe1a88b2a835309cc21181a884f7365c392827e82b7291c48a815a804700c45fe80230f3601b209fcd8304f5037e6688a4f130e037c09f42cf8eda2cca072ccb919a2239c6cb8a4f149a06fc4bc80e4834330340d040e597fa0b4c16b879b15c200c45fe80e51739067e6e980311bd6067a165ce5b058f37ac21a8b2907da2c3425582bd8cd20752053cdeb0fca30d405342a795560862150ca7f043d068642681a1019d0a6e0448e4a8323064460d40a7974e029a14cca110b7d09064a081370d96090207fc54901fd067e6e9819e801324c4004429794a620ac2188a5304860a5c1e5841883db0c2c18681ec83e70f7c25b415994a6232c319414d97c60b6c03f81f3181a31e451188b11b0502d60a6883302b202d2145c4ad087d0a1e5298a0f135e11d213ec27d148d0a0e4978a9082b716040ad427f9b2e06c40db8ad312f105866cb8c0102c109f62cc85b681b7) (ReplayFast.packedGroup 6 0x33443b5892f006a1f6c141800710d21b2c6408a5b06a2008c65c8341193a315457880911c96271420189e9003e374c6c18cfb1bce00545fd80691a5a2a8c64f806111ce00840d08c8b12820f5c7048b2900ea2c346f582d30c7a2f9429a89150e4e269c3ff85bd163a2d5c46140698c8e24bc3ed8c9d13d2200c13b827903820db44a38389074e2a543a881a2802b2944323892f10d227a43c4850300d200542918cdc80eb12dc260820507860f6410c82251cd62cfc4b9402394a2000c6408d8305ba007c6e980350122001c365886914b6026c5fd8aa300ea09dc13c89e90e66382438a8be508a624bc3ed882f1a5a365c67d86e100c206d40a88cd1181a25e442681af012a32e40114095955a2ca47258b171bce37ac0288b85092a251c72d853b058d01d66cb8d8319f629440018c81000e296c04d8bfb0dc234b40308c0d17160b7451188690126029455180350d96024472589e9003e374c6f38c8b012a00043ff84cb0a0a00ec03a849d093603447048be5162e114c0cd8941165201440728dea812b360c52882dd19f6000c640800714b6026c5fd86e11a5a01846068a230d96007c6e98de71916365c5c58cd110d2024c32380a5154624bc01a87db050602447258b1d18e62a5c479862b17be2f945918453098e06d40cd897912820f5c04a849d09363824594805101ca37aa04aca510ed6296c1a88cfb18aa2aa4550827f08d211b40ba8cb9165e0d1401188df1c120b2a03aca510ed61f6c4348a5b06a227a462a8c53012a070403a83a70502189430a8bc90be1029652880031902001c04d8bfb154634b404889c51b2e00d400f8dd305ba360c67d8c6d0dc2018461682c3181a05444bc8b8b109a062c04d8bfb19f61b841618c811a5a0184606884d125e1f6c14188690d96392c6c18a511bce25041eb80dd00021ffc07080d11c12268405240e1925e27a43ed883b0ed6191c004886914b60d4462a827f001e07041b68389074e251c54a89830c4a185418a81a3123e096c113874f121103765fd8cfb0dc20b0c6408d2d00c230344268de7128233445288647098631b47258d97163a31cc4798a9717ca26843158bdf00622c8c6f584c7186a1294102836f19720f6409e82190f2e07ca052cb29006237ac0284091806a001c046ca5110b61284141836a806b00d452c408794a2000c6408453149227145fd8cfb1972027201aca5714b60d7424480dd14ae296c244835d000e1b2c01a842304e61b4472e801f1ba6294416e8d830006320467d89c504a2029436c84030c8e141c3f887ef1bce110c64f89ad093a32e45fd8341154619746068a231916031c02a815d13e220bc55d808d010e23945418091020608340768325038a2e3a06eca4900d1031e5fd8aa31c1221a43658c8119f61b8405382c3058e02645fe40bb81a22942053ccfb0322112c6068a5109be06d431e871517c90266528894d0e2a268201aca5914ae00d45248a5b06ba12240344035806a10340218a5714b60d7400f800714a221a44978099193a1cac3b487b31996315422a81e3193e0dd400084270842120423682390df6237c2de8b4f01ba1f741c9876b02e205bc0ba820d043e2d5c6178bc5070607d40838606813721a4528858f135a331c5468651087d026600388690d9600d452b8a5b09120d746cb8e5d003e374c52882dd1b06000c6408cfb0dc201a46688bfb154606442258c0d14462e2c704871517ca114c19a819b035e141c65c82d31bce0b1a04aca5b06ba1ecc629409394a21dac323892f19be1b3c045c8010ffe2c7200dc94116522e9c04987e91bd608145fe836f003604541ec8be9043100d652b8a5b09122944001835d00d2292401a827704f20db464e8e091006001c6c182dd19f632046368285098633cc3708077181a288c6cb8b8b003e374c5fd82c3109a25e40c58e5d0d96035c28389a10062379c163406994a21dac32387890b1e30541aa8c56806b29443b58a5714b60d7400f800700d232745788ccb18aa30545fd8d8314a20b7467d8003190231b414284c319e61b8403b8c0d1446365c5c58dd319a232e447381a1058625e40c58c2d05a627143b58e5d0d962ab40458e4b0536100c4cd861b0e0622b45f280990f3230d41f687e5040a0f0c1ec8219006a19a2045c6cb1cba295c1eb85071bce029a034c0071b06294416e8cfb000632046368285098633cc3708077181a288c6cb8b8b003e374c3b58a6f17f60b0c4268979031633441858c2d138a397452b86cb10d2141c65c82d3155a382438a8b2917ca0fb409f87e50f322c3415e403587be379c3cb401f94b22944323876b006a007c64e88b4806b29243c4858f06aa22d200fca5b042a007c1398ac314a201a401a86dd0db61c04003403594a201a42c5814b14b6025400f821504e60c9c0458a51000e2d7c01a408b807e090c5cb88b504120afc24d820d081101a6528801f000e00d43b58a5b042a09cc4028719055e08245af803f864e100c1ac4035806a327445a4035800e21a4528876b006a295c52d801f007e162c27a403f94a2295c2118273064e20141578209069500d638c86db0dba072200fca59003e327445a401f94a200d44f4806914b600d401f800714a20854045840d064e2944054858316be007c1ac824306a211c41bd408b8ed61c6436d86dd0e0101a652487890b1e)) (q (ReplayFast.packedGroup 6 0x1dc60682dd1446296452985c70ed6191c04e8c9d000e022c3ed89e90b4a293c4978de71c120b7c6ea887b144e2fec1618c2d109a25e41368081193a293c0038a5305be0b8452c893f039a20bc22a803914e5020672d80811342284c20183510486033c46a88030161033e1218327159e0dcc41789551a22053a03dce4b068e2e84201835104862354636861d160a20bc11584c3050a021403d8cf31972306c03b88e70042033c0dc8b1701ce27a418b87db01c23274688827f10060b5a070ce4b1c120a142618cf3183601dc67d80211b06334447380cf03722c5c52c840306a22e640ea8bfb185a0b4c09b8deb165203844f48a5908060d445cc8a4f09120e5c1de824f03ce2db402887330ad618943588c6e81c3396c5d384c101c208147368015137e0f644ac831081cf29443b580030c8e320452b8e5d0a0e1f940708bfb0f12163c1aa824e81c30a142618cf311ce33ec61682d3026e2ca45d3821903fe0f6400a40dd94b224fc0f18279105d02c64178d1105ad02066c181a5026e37ac59483ed0fca08140408014813b001c529808b0fb629440018283062e1284527892f05be0c9c170887b14b202c4021840d111a02742c586dd163a07245d2867b0152160c2798a77147a324c52183ac813b294432380b11b2e360c67d8a510006320452981d517f62a8c03b8c0d17160b74511808b062e271414189e90b4a12846688a4f125e379c7048dd514b221b45f28453197202740cd826d15b625e418680e10b262a5c0fc80dd10ce2a9c72d89af0ad60b1a070ca510eb21daa06ec40d0086001c3ed8a5100060c5c250892f05be0c9c170887b01522a5c0fc8a430cf613cc53b8a3d192611541b085e08163360c52882dd19f6000c640800714a607545fd8aa300ee3034511887b125e022c250820f0fb6002414189e9149e379c70482df064e0b846ea8d9714b231b416186470ed6171c616884d12f209b4058858b0dba2c741d181c9174a19ec3d885830e9e2a9c2798a9513420c6410e8947034a15ac50a801b1cb629841ae893f0d5a14244e9840317a2324c148835f04560fbc1f240b194a21dac32387db050627a4250892f0e3220143b3859303f20e8c429886709e61a5c341821d156227344e9895f015708a44cf408b949e001c52982df05c2296452b835d0116327412781cd105e115401c8a728117001c497887b1b2e29440ea80b10156160c5bf808b15c502ae0038a5305c2296416f888d1b0633ec528800319022fec5518077181a2e2c16e8a231492271472e8a5719a2293c6f38e091baa2f942298cb9013a066c13680f312f20c3400d8df705ca02ac53b40b19b06294416e8cfb000632040038a5303aa2fec5518077181a288c72e892f1bce38241938dd510f6365c52c8c6d0586191c3b585c7185a21344bc826d01621b6c36e820f174a07242ce8a9713421f540d284f3003637dc6fc8b0105ca236c470898312f6100c15a40b19b06294416e8cfb000632040038a5303aa2fec5518077181a288c6ea8de718da30b41368d97058625e4426876b0c8e296452b835d1cba382455f82df064e0b8447987591342069400d8df71bf22c04201824311aa0b9c137822b0b2e08bc2e1811d071d02ae1a78454803f2c3400f401b955a2ca41f6801b05360b1a052cdeb1652014200fc4b7003d012e4f48a4f0c5e1e0c36a851b00960026516800881330fb4334801f8956007a04acb17165202463f28069974e007e102801e806b24bc43485a0800f001c52786e0800f001c52c4033801e00ca00fc21907b200561e18c9d06dd001e5288003000e00d400a827310d2100c00f8a4914b60d44528858f0f12191c3b58c1509ee09c41aa8485193e148c04a8566803f02640038869002a09cc01a8a510006191c3b58a5b06a2007c3c4858f126630541aa8068803f379c00a8a510006001c01a8e09003e374c6c182dd19f632045fd81911546112c6068a230d9621a44e28091193a029c0d780a51c962c5c4a08b2900a237ac3708cd10132100c13983d101a22f9422981b504be02ac72d8ba7098208141b783d9043232e403640ab938a29440018cfb01de32e40b78adb009e2e72052c007006a024464e80608123360c52882dd19f6000c6408bfb03222a8c2258c0d14460054003876b14b638241a886e119a2130c04c89c5080621a43658273003e374c62a8c6715521074214835b08d211b465c8a4b11ce2dec26f81af012218f45f285350b0624544d38047114202c419440998806001c434801504e600d452880030c8e1dac52d835101321e242c78933182a13dc4d68355090a327c291809512e9026600a8a510006001c01a8e091b060b7467d8c8118da0a142618cf31836112c6068a230dc2334443486cb0da2007c6e98bfb185a0b0c26f81af012232740118bfd155a2ca41f68099193a018204cc0511bce37aa04ac427024e1a42048ca5b06a2100c00386cb002a09cc00f8dd31b0633ec6338aa906b632e436b8b9d129a06945568b2907da02447258075161a379c6f5409186fa0ac2047c86904e629445af8331011e201c1548af4811f2944250886916be07241988271061e201c157808f05560a92034c6470f1213dc67b8485063225d2030ca510c8e24bc5af885b01562004639402397f6320467d82c30131005601a8a5100060c5c52880030dc2) (ReplayFast.packedGroup 6 0x14c2bb81051002017a029c03714ae294452c835d009a00e404d8c9d0d56014a02fcb1d0f41014e528858f125e010c003887b14b21dac51386db174a27dc0298ba50a061e2421386a919b6197c27e405395420fc405b8175111a017c66b4039809a00bc01c80371c12365c6c18cfb14a2000c6408bfb154601dc6068b8b05ba288c02686cb1cba00bc6e98cd117ca114c19a819b035e0204556805316520a6c1f687e5040a00541ec82190cd22c346f38dea810333446c18cb905a5014e0178dd31b06294416e8cfb000632045fd8aa300ee3034511804d0d96365c5c5803717ca114c0cd81af1c122c5c52489c519a22ab4594805319722b6a032cb0d013100de5288003006e27a4026828300ca140c1ca828a80cb2944001803705060134365892f012a28b45158af1193a296404083510806392c3b58d971b0633ec6408c6d050a130c6798077181a2e2c16e8a23005e374c527800710f62fec1618979109a062c7048b1700ca24543938d1b0ffe09fc6338587163a003c04e8e5b014a1f94102801507b208645d38b291bce2502032c04d1b06294416e8cfb000632046368285098633cc03b8c0d1446365c5c5802f1ba62fec161884d12f2062c0408e4b1c122c5c01b86cb134206945568064814b1dfc29a8e6b1cda31140c9845f137e258c12a8851109e09741bb85b2813b14d42448397177e02844d3882f035502560268d8314a20b7467d8003190231b414284c319e601dc6068a231b2e2e2c0178dd30c8e26b45fd82c3109a25e40c580811c9600dc3658283011626840d28aad07ae3824032cb2900ca360c7258507094a081400a83d9043212dc6f3819e80cb396c5d387e9040a00541ec8219044a39ac7368973137e0f545868a1100c9022e4978a510b062f543ff85f881030134046803794ae00dc2838e4b1cba360c52882dd19f6000c6408c6d050a130c6798077181a288c3b5802f1ba63344527804d0d9632e447381a1035e382458b87e5040a00541ec8219174e2ca455682d3185a18e45fd8be5144e1aac2bb86db174901a60d78941012901163f28c3500d100e630d8a0f14a21dac29a8105042e2c7437a40379b06294416e8cfb000632046368285098633cc03b8c0d14461dac323802f1ba63344026800710f624bc3658081193a2bc45158a2d1c1201145f280370c721e242818a270d5606d444386db109a2e940d785a1121617646f38038806f360c52882dd19f6000c6408c6d050a130c6798077181a288c6e98cd11b2e2fec1618979109a06bc4d081a5155a2ca41f68de7006d02060178dd31b06294416e8cfb000632046368285098633cc03b8c0d14460134365809b17f60b0c42681af1b2e25e4003887b0e2a26847048e5d1bce01ea01ccd831b2e25e472e8dd312822ca41f680391cba360c33480c5033d00e63f48205002a0f6410c8e6b053600e2029ce5d14ae365c6c18ba70fd2081400a83d9043208fc1124045941e2944323853501aa041410b8bb1139a258c2c3403794a2000c2618c6d190233ec5f289a1067e00da01cce5d14ae25045948ba70fd2081400a83d904320894736897712e60f3414c40379cba295c6e98d971b06067c33487e9040a014c00a83e707b21e5c0578218805f293c026800710f62964528800305d60bbc17082e905e20b7c6fb802f068e2e842018351192608ac4178249010a32e401c89e9062e1f6c4e28045193a344412783f319aa200c01b404594a2365c6c18cfb190231b414284c319e601dc6068b8b1836008452c83511c9624bc6f38e0919a21c5404d820f17ca26841688bfb004622140b0827b0b96037c4a08b17014a344201cc007009a0bbc52c802f08060b7c1708c931972293c41782f106a22c141c682eb068e0ba46fb8de710f629440018a571cba141c1dc81010072327412740399b2e360c67d8c8118da0a142618cf300ee30345c58c1b004238246688a510e2a026c5f289a105a22fec011816104f60202017c04d011a001c16f82e1009a0bbc5278a5914ae00bc4468a7708aa092428e8039193a037201cca5105e6026c524818101a61b7a017ca5914ae0d7400382df05c2293c0178c9d049e07344178455007229ca017cd971b0633ec5288003190231b414284c319e601dc6068b8b14b2171c3b58a4f14ae12241ae804d141e001c49782e91bee0b7c17982e105de0bac43d871501362f944d08a4917f6008c0b3802f14b2100a017cc93005e08ac41788030282043457b890703ce0fa42cb889315be11ba017cd8314a20b7467d8003190231b414284c319e601dc6068a231b2e2e2c6f381b1138a1dac3238e5d1c120a44017804514361ad45f48cb90103037c163407b834a006a026c6e1000e294c6f38e09157e0b7c19382e11baa29646c18a510006320467d8a4f19a201ec527800714a624bc16f82e110f62964528808b13d21f6c04e8c9d15e2020406e804d100609e4417836902423444494404d8086001c3ed8a5100060a0c18b89e9094224bc16f832705c221ec52c88a100e6314c026824716ae0d5c2828629135e1f4429282328103294404e8a2b193a001c529808b0fb6002414189e90942293c49782e110f6296432380810b161b7458e893f02422e9433d89290b4213cc50a8d11043a0da42848c93081e2ac2040cd971b0633ec5288003190231b414284c319e6)))) (q (q (ReplayFast.packedGroup 6 0x294c528800319022fec5518c9d10f6014c0da84530e2a2f92029c00714b2007c527800d1492008c24d849d1592116c01f8dd31bce014c52986cb1c9638246c18a5105ba33ec0018c8117f62a8c03b8c0d1446322c58b887b138a32740538941165201446f58037081a09cc1e8844d19a2097c068809317ca18f402e8a5900aa1034139857901de110c0b8817501d209ac166805b1a39017672d8ba70982081400a83d9043232e40364053800e296400f8a4f001a2924011849b093a2b2422d803f14a632740478089003e2964006840d04e60f440038a4f1492008c24d849d1592116c01f8dd314a6382464e8d8314a20b7467d800319022fec5518077181a288c4e28cd114ae397426b80ef1bce1b2c05d8c8b17ca18f419a81bf09be0b1c12f8be514a2000c6408cfb098605bc0768cb9037500fe02a840d008609cc170832705be29dc2188073111a0bb417282bf058207ec3ef85b88047001c00f8a59001a293c13989450046319a01cc4df00c9008e214841d06a2292402a840d008609cc15882a900460284439820d105e2ebc55a4023881a0ae415b82b1151e028402e888c801b29443b5800d00be2944001800d0f1200e47258de71b060b7467d8c8118da0a142618cf300ee3034511864719a2293c52c801f04e6001c3f8827f18ce295c72d842706b613dc10d856b0046374c6458a5310de374c2b58de719f6148c29d8cb911ce2dec26f894107ae1f94102801507b208645d38e091651008e1a8840311aa0182006c0391c96379c6c18a5105ba33ec0018c8118da0a142618cf300ee3034511801f0da229640038a4917f60b0c43d89db00ea3274226849b093a116c2288e09001a1b2c0348023036e374c3898bfd162e014a006c35104e6294c1708327160a00fc5cb81e9001901d6003801f149221ec528800319f62fec1618a59007200cc1a884031c96379c6c182dd190231b414284c319e601dc6068a230ed609cc36887f104fe319c52b8e5b001201845298dd30d96137c645894107ae38245948ba700ea130458682051bd600545fe825f07b2008c4d0821915e228ac48a821701ae24bc05287ff0b0d014e4a08deb00a60142030c2c9010a10c201cca510ed6293c01c805f00c229641a884030c3629443b58647003e09cc003832710f60b7c55f824311aa29cc552882f08622f44537893314360e444e98955193a28b435a86b30fe209fc1b1838114ae0214247838f01fe036a030ca53141e001c4378a5100061e2452c83510806186c3b58647003e09cc3f88c6714ae109c27b821b08b20464299839f06e21ebc24787bf058a15842de891701420df4501882c807329640448de71b06294416e8cfb000632046368285098633cc03b8c0d1446007c368800714922fec4e282c313b600e464e849b093a116c22880810d9606dc0348dd3018e018472e4081800e00e4704845108b6296424e849b089a32745288003190231b45fd8c2d19f60b0c00f8a4906a2100c0448de71b060b7414284c319e601dc6068a230ed6191c1398a531baa0c9c12188d5172e137c1368cb7154a10c415f8a1b04921ad402680ad058e396c21187ef010a0e3c0ca85c280d3100c527827305d60bbc17982e911aa2e5c2008431057e07ec081813303ee07c40f3403999f629440018c8118da0a142618cf300ee30346c18bfb0586276c003801f10f629642018089149e379c16e8a2304e61b443f8827f18ce396c21380690d9606dc01c8a0f14a2295c004800710f60d44201861b0ed6191c13982eb05de0bc416f88d5148229cc552882f010a2f445e98a1b072234441c789b112d6255435a86b301b62324130847c8073374c01c84df134225044a681a51bd6014c1f687e5040a00541ec82190cd23824586406994b2100c00f8a5304860ac2032c97912822ff45948deb00c9017e64e8a6e809b2944323825f03b6268408786dd0bcd00e630d8a510ed6191c5298a0f0a6a284c08c8459062a2f4c2d68b9e803f007c370403794ae39742838090805f294462d8646803f01345288003007227a400f8503095a0e54034401f809a1b2c02f8e4b000e007c7048d8314a20b7467d800319022fec5518077181a288c6cb8b8b005e374c01b887b193a1c545f284530336334452489c5066606fc4bc818b162e296424e849b01022ab402980511bce37aa040cd8319f6039200fca51000600e4026876b00120a0c365892f000e00dc02f8e0917f62a8c52c83511c9610340178dd3149e21ec6408cfb1bce007c5f28583122a1c543938d1b14561ffc55083f3163a161c0af80a5013a396c65c8020803f017c72580371c1200bc6e98d8314a20b7467d800319022fec5518077181a288c6458b170072365c5c58a49138a33442298333036a066c4bc89411652020c28380811c1237ac029801e8107396c5d384c1040a00541ec8219044a39ac736808312e501a6141843e80bf00e4026808c80a730d46f38dea8073295c72e802f1ba601345288003190233ec36580391c96141c02986ab1c12379c65c802100fe2f942bb88010ffe017a029cd8314a20b7467d800319022fec5518077181a288c52b80390a0e392c02686cb1cba00bc6e98cd1149e38246f38c8b162e1f941028cb9002a239c1ec81a1054d00861a08cd1149e360c03b88e7004206840344039805e013452880390d56) (q (ReplayFast.packedGroup 6 0xd202dc92f0ade1dac32380bd0c362b7411685a10faa2e8c279404587160d941c1400d801a294c528895b000d00c61eb8044801b379c528800712b6003200dc6d10e2500366ea801b001a00c402a8041880a11c41a8832704e6090c1648b9900820cf421881ee801b00c423883511c96006c10a800d19f62944001878319021e245fd8aa300ee30346968c7905861eec02e8c9d0e560b7c02d805280bb38247258a5100061e0c3c48bfb1a5a33ec5518c79190201dc60682c30f76001c58189890046268402780331cb5016e72d805d127d014e52880031902001c4c48e09009e14444d0403388460d44019840316ea2b4458787ee809f084400386af0fee27a449787db0f2a078439c8b170ad625045948ba70982081400a83d9043218c42018273048601c2018c031193a0034003801b042a013c02a83690085013e52884a10f6a2a5c5818989064227545588683009d004e0098a408087010c206832704e6314c1fd82a91599013e3fb892f09462fe2018ca51160600c4006403f884609cc31a403b92f209045fe8b291bd61294102801507b2086425b8307031d00c652884a1000e1ed454b87f7125e24042a084d51649006e52880070036256c529401b94a2001c006877f13d21f6c2d186970fee24bc27988411086006c018803f0f1214444ad8471042a0d44423850505060abc40985a110f62b7439582490cf202a416a803b080a08ec65e8a99150e26d406c8443045e00f44bf403b807608aa01fc7f7125e1f6c27988431082168c341828313d21dfc58189890ed62b5c3078add0b4224a448c82288063102c1148b5a8037013c5288003000e003400d877f0f1627a42d186970fee24bc3ed84f31082210c01f84051bce141c725835d09f620fc55788470a0a1abc6408783001633ec3c48bfb154601dc606802d1b2e33444e2801d178e110c65c88e716f638244ad85111baa2f944268adb03722e7458b8c01006209046f58b29094a081400a83d9043212dc58685e300860b240be8062809f2944003895b14a500fe0bf840b0a2a02aa00dc7f7125e1f6c27988431082168c341828313d21dfc58189890ed62b5c3078add125208a45158919041d00365288007001a256c529400d8036003452b835d042a11c401f8c9d0e5624fc16f805c807f0854006801b1bce135c7258a5714a2000c58180070046014c02a804f007e0b7c22d805a80bb0734417800f0659016e65f843080a7382467d8a510f0632043c48bfb154601dc6068d2d18f2262416189a112b203343dd8211036e2c5c01b8b291282302c4ad8dd4809f085402a8a5706ba122449f81cd144220bc2188253166208d40c48aa9169a0bfc17d844303a60bd403e80a30a7e0304117402394a2349443687fd1179006e528800714ae0034211835d09121e0c3c4892f0fee256c5298215003632740278055004621ec22d843119be09a40a089cb15be0acc5458c6a809f001c528800314ae003400d81a717ca32744ad8dd50f46382467d878319021e245fd8b0318da26241e382c31342130c4ea84e5156215ac35c8cb914a2000c3c1878917f634b467d8aa318f2320403b8c0d0f76379c64582111816397452b8cd1138a094428382c717fa013c109402394ae0d74011403f89ea18041a6882e8047248444681a88037256c52987f7125e102c211835d09121e2c3bf8b0308ba162c51088ab1542101c1e38ab10ed6186c34286830d6e144c43d85a1121a2044533883d140a1f3c45680b2801b379c528800700462944003895b14a2001c52b800d14a6085400d8c9d007e0b7c06e403f94a2006c5298a57193a0854003800d0fee24bc00f402392b6295c1ae8a5300460b7c01f8c9d04ea20bc0078c58807f29440018a53000e008c14f892f10f61fdc2d082151baa295c1ae8e5d15fe337c3a2803f1c12141c6408a510f06002c67d878917f62a8c03b8c0d005a365c4c482c313420be4189803119160b1a011ca5308e2375452b8e4b14a2000c6408783001633ec3c48bfb154601dc606802d1b2e0d742448cd116062714231872b1972162c43688e717ca114c56d8bf5062606e47048b17006e2ca409b894100d600c200fc93f039a0d740038043081a0c9c06e8455003d006e529821514a2001c52b800d0fee24bc00d887b15fe337c01f89068037379c0038a510a1e3824006840b0fee24bc3b580530c3629443b5804314a6085452b848901521d3c00d827704f21154446882f0a3a118c0c08366803729443a780a914a60c9c206804317ca000c3c18cd10f122fec4e28a5719722b6c6ea8c81001633ec5518077181a00b46cb8453066a06fc18981b904c608541ae8e5d0f161dfc003805b093a008c5ce8c010062006c58f831f13460964525872f14c9016e30d8a5119320fcc5b481750dbd014e377871915961b6c56e403f85be1fdc497835d102613cc3ea8a970492115421881cb067600ea00fc01f1599008e6728ce709f2129c3a084f311f61f7421388590395007e42c884716c1003620587f70f161dfc5818989017a27543b5861b15621a14341871719b6258458e84cf140a22b2003ca5b0dc2001c00f800d0e7a294c0118c9d0135008e00f800d14a2001c39e8a530d562964139800316aa319c52b84ad05522e944038034800f001c0118a59003e293c0068a4909361274564845b007e) (ReplayFast.packedGroup 6 0x103412e8170807f00dc01eca53141e291c2f9801f14b629443b68c9d16aa14d452c840d04e60014578891510d219845d88a2b145a055463d8153134a16a411088cd0c4a011c35d82c50c321cd40ab89e1050e254c3bd403b95e2291c3b68a5b193a29641398013031900de00f8a5b193a29643708a4f00170d44005401f97c60b6c63683c90fc6291c3bb8c9d14b62964139800514a233ec5788a2b145a007c5298dd30d9614d45b386e1122a21a40ce86611892360c6688a2918f232d427485a71902303426186391446099426f81af006e29642014037806e191c529886902b6291c48a85350eee186c0828a0f0b762c7437f820b0366079201bce4b18ce1bb420e8429006200dc2ef8034806f29641a88a5317c6291c5248bfb0686303c07a80f7182603e407d822f11962e3c6838b488063296c52c82731156396c6c18a530d96374c12f83090062379c6f54035948e1ddc529866110d2056c48a853514a2001451380b90bca2c740ab815913c21a42006c005148e00343b086b10fb2030a00fca5908061b845238a5904e6296c64e8a51149e004c2738a2d14562bc400f852f06a2296413983fb148e1ddc15485b0803f007c52d8a5904e61b84527801306a2296c52c85c7148e1ddc52886470b56001442f82731156139c1fd8035084e04242c584a9001a08cc2b289930cfe28543bf82ad0cee00444e684e90452122c14988d3058a1d7c12a89670b3e175a01aca5904e60fec68881090019007e52d8a5904e622ac3708a47149e004c2738a510c8e001425085c70eee0d5c4a58b2107f6109c01a858b0aca007c52c827314b600cc009401f899a27f4274886715ba0a4c29582c512ae0f8c528864715621adc3bf8a470eee16ac002801f047a2c4c1cc8228806b291c52c827314b61b845278013000a2c844a5835714a2191c25085c71a2200cc4fe801f10ce2b742924033800a291c4a8837f042e219a00fca470eee294432385ab000a2ac44fe823d0b0e1f4c33f8770802729641a8840304fe090c2388385010a081a006c5270009001e03b8c0d14b209cc5f18a4716ce05dc6c186ed09be304c39f40038006293c370400394b2004c0018a51000e1b6c0068a490b1e0cba001c35114a2004c36d858b00060034524858f000e294c6ea801f193a099a00fca510f1222d41b1893f001621ec2478a571cb6014a009c00d149229443c4858f1031002e2c2815f0025000e0038a51001a292400187f70309000e529800d149229440018503126e001c3fb858f0f120c5c52b848906ba002c2c58b0706c60d543a988770ba1002e0038a5100060034524831714ae294c3c4800b19ea153c49b87f70066327449f81cf003d00ce528858f198e187c101401d9a062942006c00d14a6001c4ad8a50802f33ec5ce898d15b500365288647001a00cc00b8c9d00aa08541b48042801b005c019805514a2001c00682710b26165400e803512b6010200ec033002e015452b821506d200fa00bc00714a21fdc49780370fb613cc00b8c9d15e222d440985ae802f29440018007006e1fdc49787db09e60a0c019800d0046150401a8351080a005c0198a51000e00dc14187f70a8200d4202847106a2003413880a9004624bc3ed84f3108e168c28288e3003a2f1c07580e30076162c02c84f518d60cdc3de803d00c60bb40bc8384807733ec52880031902001c01b88e317f606440118be508a62a8c3fb892f0fb613cc41f80330506150401a801d0d7e061c606840506a211c40758507178e392c6cb86af076e1f0c00682710152210c2d185050012256c6ea8e091bce0de43b387790ede268c5c083370196021c6458a39045e01644268b17051a03240ee8cb919a200ea00bc0170db62b74409820e802f294413880a90fee24bc3ed84f3108227a4141800906f21d9c3bc876f1a462e0450a801715ba18ac356877100de1b141258338802f27a400b89290d8a311a01bc007125e1fdc10a803314ae00dc64e801f803e0b7c06e4037801a29441388595006e21dc58e8804806f294400682710b2a001c3fb892f0b42204c27987d5163a2944611403589422c92019c00d0066294c52880070c8e1dac1bc86db0dba15bc48880348067003452886470ed60de436d803310f621dc02d88b4806729440038647001a1dac1bc858b0db61b7400583510ade00dc0198c9d127e344472d80531baa244401a4033800e00dc5288647001a1dac1bc86dd0db615bc0198dd5122200d2019c00714a2000c323800d0ed60de436e86db04e216545928e4b1902324467d86e118da0a142618cf300ee30340058023138a334425f82d10f7626844c48e09042a379c02780331cb5016e54b835480a7294400386470ed60de436d86dd0636392c4c48de70fea29440018cfb0dc232046368285098633cc03b8c0d19222fec16187bb00a500de5288647001a1dac1bc858b0db6295c49f8c9d14a2001c3b5892f041e171c17e400b800e2944323876b06f21b6c36e856f00ba24bc6f3800714a2191c3b583790db61b742b789890016002414189e90fb62b741d384f30b4228544208811101e2464285400b94a2001c00186470ed60de470486db0dba016c725895b1baa3204370800b19f631b414284c319e601dc606802d0a222f9431c81b5109a06e458b83511312295c17c8941165200da02eca531222))) (q (q (ReplayFast.packedGroup 6 0x320431c826d036a382416f82e110f6090c201835113d224bc3ed8d970942005449f84890b16073462c8d17105e159422a8029004e00941578c67052a29741d4889100ce2e944bd837f106e25a434182ac803704b400e401994b222d416f824308060d4400289e90fb6200c13c80b0802b396c00a8ca712aa26ba00ac75d0ad600e2005ca5906a224bc5b8800a801b001442f8a51094227a43ed8a59148e161c58e822d0d2e14ac5b1835108cd002e52c8ca304ee09e44178351000a1f6c5238a41127e015c652400794a2001c523800d0a5e092c52d8a5904e6294c467891510d212e45d885310b7613a423c824710360d445444007948e160c00680170eda001c52d8a5900162b2400e86db15ca006c00a8a470b06008a00aca470eda160c0068a5914b6002c5648007002e005400e86db15ca006c01986530405005652c8a5b001633ec5648a470b06003408b81130ad6049431b876d000e2f8c16d8c6d097a0f246c187e3082a13b400d8131003a112c08d84c30c8e293c668858b181a2fec1aa8a2307b606d44ed8019148e1db42c18a5b14b2191c1aa877f000e00742c580050012003400a8ac90a5e007c34388a71562125c4e985a8803332041a1894d003237540158e5b0912100c121847105c60eec09d838f012e28fa015c6d10e26070c6c18e091bce01ea00cca470b06005c00c88cf10d2056c01588a303ae2f5200dca5b14b2100c1218471136a0b8a00cc10b022230e2005c01b001a044c08b8005024a0064527800a8047233c48a88690972228c33c814703d5006e5f182db18da0f243f18415001a12f46c18a5b14b2291c2c18017022e044c2b581250c6e1db4003827319f613b4704801d0292130c3238a6f0896162c36d8a4f19a20e840098bfb181a24fc1ed8a231cb606d44ed801b0c8e291c3438cff0405006e6408343129a006c0e18de700f637544348714802f21e4292400d8046294c4348a470b06001c00e800d09ba1fec53c400d8046291c52980d117c6003452d832b00fe0b6c52380070046052467d8c79190201dc6068d8314461db4529853506a6296413980350dda0d447258cd1000a160c48a81530a761b2c6e9840d07e6223c020867d024e13e45248bfb1bce304c645833316f6137c0188cb9002d00d652380070046160c52984b9122a04145ea81470cf1008e523802301a2291c52d8a590046001c00e86dd0db62b940068ac9081a160c1398035148e008c003801d0dba1b6c00685830066194c10140358592048c08f829710162e9433c4033948e001c00e86dd0db62b940028583006a00cc4334035800e296c52c8a470b0619f4524876d06aa0abc098801d0dba1b6c572858b149e127424d803502ba057c218814b006e202c5d28678806f296c52c815d02be10c42388243081a09cc40e8b97154a0f2c0b68173058207c44f982a104f900d65238a5b14b204c45278007003a162c2c186db0dba1db41aa8ac904e61fbc0778427174a11c4121877f148e2b94002800914b210342c182730cf2202c453882b154a12a40a286970e86227421887d9017d00ce52c8273000a24bc5d287e10a022fe4162807280472964006840d148e160c3b6800714b609cc0028b550046002c0064023949e3094271862f143e1d9436a8783059e1c7459e831d0fb21c1a005ca5914b6002a006ca470b061db40038005001a008c5298535122a21a4330815b02d6054c498892b0c8e00745ea835502b21b240e8898304661ba450686e70c4a08c2011c00d148e034452d8a590b8e00347048cfb15922f8c16d8c6d07921f8c52385830eda001c1398dd50c8e1d9408d849f003a112c1aa802318f22fec2c586db181a360c511803317c631b41e482db14b629640068cfb000e191c523876d0b061d9463c87e3089630340118d831446007436e86db0b16046c5fd8a49149e00142e385ab0a760d546ea8e09159209cc0e3885f003e320416184df009a06bc6f382c71cb601640e440339c96100c1218471136a379c0198a5908060b24238824304e61a84343869f146219dc1d5818302ca2a9414a806103da0a22019cc81058618e426f804d04da04dc6f58b1716520144580895908321f5c53a401f800e191c523876d0eca293c52d8a5904e6001421686a10d0e1a645588cff013e31cc0b2819902c600043ec822b16c61122006ca47000e0034529815b0115003652d8a470b061db400386470eca293c5e1800514b2171c2d58273003a1b6c36e8013127e217c0068a5906a10036688800d10ce00cc4fe400794a2291c3b680070a5e092c52c801f081a296c1398af1006a233c48a886909720d4c01b8007000a2bc4523876d006a245443485250a5e233c01d84a111461edc116892f03b100de01e8bb10eae11e4123881b06a20a441448046806b007c52d80070226049400281170032293c64e8a5914a6002a00aca4714921e240944007948e00dc529853514a21db40038a4715e224540a94007800a14ec01b801f14b60cac67d8be300fe32045288a47193a2964139803f070e04e41a88cf70c8e392c3b68b551cb6294c29a86cb1ba62bc433080350082049c4a78e091bce001c3c485c10bdd001e5fd814d19162c5c3f28205002a0f6410c8ba7165225040034035806e007c52d832b14a228b45158af1149200d2020ca5310d2291c48a853514b2) (ReplayFast.packedGroup 4 0x374c72d8e090e42379c65c8020801b021403c400b94a200045298a4710d2283c0828007000a0a0c58e81968003291c000858314a100060008c9d000e00145238a510506006a000ca5b000e00144f48a4714a21db400e80070026001c0058015148e29443b6800513d2128405a828315ba296400887db0002091408785250dba217c00b835116c60d8c0e6845518a60b7c0064001800e294400284a1050608b40038001002229641a888b500320b8462940138032004a00eca4f09c631040a48651145602d45d2804a802f1a3434b8378802b291c528876d000e00144f484a1016a0a0c56e8009002224bc3ed8a590b4620c441b8cdb10a6200c5ea8b1d0a56149451588ef0286125c274822300e61f4411986a70d7628140d6400b948e29443b68007000a27a43ed801514a2002a00aca4f09c63104328869310a500460088a470b062942008c007000a291c52882830022327400d40118dc2293c523800514b6001c49780111baa2454434808d1a36004a008c6e1149e00145288009148e296c3bb8007125e1f6c52c8403048622d443d80190026128400a852f002e251c0248ba5142a17d40088904802b0014523877714b2296c2e38a510c8e16ac29d86e119f62f8c63683c9149e22d46f382db0fc6112c6068415000e00b42888d830016)) (q (ReplayFast.packedGroup 2 0x14d43b68153194609fc6338317001e00bc0048397008a003452c83510806291c0008a530a6a21a448a8005072e01141d283a9149e093404b847503ce31542c5809c801b00340b840098016291c00280090002294c48a86f1000e0a0c434892f1a361bf4651808b1456064c0178cfb17c601fc6408e4b0d96) (ReplayFast.packedGroup 1 0x296c5268003148e00042c18a508003296c5288a590016100c1a88007000a24bc0008a5310d2291c48a86fd1a36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40400088080000000a0000000000000000020044020000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40400088080000000a0000000000000000020044020000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40400088080000000a0000000000000000020044020000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 77, 86, 90, 101, 173, 175, 207, 215, 219, 234, 242] 0x40400088080000000a0000000000000000020044020000410000000000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)

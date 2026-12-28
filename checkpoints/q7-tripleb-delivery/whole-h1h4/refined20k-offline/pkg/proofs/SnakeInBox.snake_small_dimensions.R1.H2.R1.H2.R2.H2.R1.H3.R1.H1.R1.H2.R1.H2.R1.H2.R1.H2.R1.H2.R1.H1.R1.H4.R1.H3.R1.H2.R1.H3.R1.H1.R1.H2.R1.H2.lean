import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de39c53867)) (.fork (leaf 0x1422744d895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc157b2f4)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x4f01e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xf75e725a)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdd5b3364)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a899) (leaf 0x1578fe))) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x134838)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x122894)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x150870))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x103e00260)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762b45588b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xe7dc838e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x11a62d26e)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc8589310)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xfedf625e)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2bc53827) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe35bf24e)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x11462126a)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x124898)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x20230440841)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x109e0c416)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1de2bc558a7) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12b826)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb8569236)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x12263d272)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2744d81d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc4d82302)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x79072)) (.fork (leaf 0x1822c4578a9) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc548a7) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe05b9370)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f22e45a899) (leaf 0x2bb))) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x11161b434)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f899) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x123896)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x106e06262)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x12a824)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0xb4561234)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x11e635270)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1be2844f81f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121812)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762d459833) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x19224444809) (leaf 0x1308b0)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3945a875)) (.fork (leaf 0x1722c454889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xe5dc4250)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1a233c668cb)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x116e2626c)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c62ac51883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdb5af24a)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1558fa))) (.fork (.fork (leaf 0x16224447889) (leaf 0x10ce12266)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1de2fc5788f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x12c8a8)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1b627c4d893) (leaf 0x125e44274)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744d895) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc357f23c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x6a054)) (.fork (leaf 0x1822c4578ad) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xf95eb25a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2b452825) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xdf5b736c)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45a899) (leaf 0x2b3))) (.fork (.fork (leaf 0x13625c49883) (leaf 0x110619430)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4e891) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd1d9c336)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1422741081d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x105603262)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2c45682d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xe9dcc252)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xb255d2b8)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x11c63126e)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 7 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d239c64869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xca58d240)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459833) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xffdf825e)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22a453889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe45c124e)) (leaf 0x1de37c678cb))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da394668c5)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x11562326a)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14e29451883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd95ab248)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1548f8))) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x10ae0e41a)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf15db256)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0xba56d236)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1b62744d88b) (leaf 0x13a8c4)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc6d8623e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c457831) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfcdf225c)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12789e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de39c578a7)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1358ba)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844e899) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd5da4246)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1528f4))) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x108e0a264)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2c45788f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xeddd4254)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xde17c27847) (leaf 0xb6565234)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x139842)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xce595242)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc59893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x102dfe260)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc638a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x11862926c)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdc5b1360)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1a224446889) (leaf 0x10de14266)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xf55e3258)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbf57723a)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x17627c4d81b) (leaf 0x13b8c6)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422744d81d) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x11e88c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xf85e925a)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144681286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xdedb624c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc5a839) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x13625449883) (leaf 0x10fe18268)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd159b244)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722d459895) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x19626c45883) (leaf 0x131832)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1298a2)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xb155b2b4)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x11b62f26e)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x120890)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x18622c41803) (leaf 0xff5f725e)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622a453889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe3dc024e)) (leaf 0x1de33c658c7))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x114e2226a)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1822844e821) (leaf 0x13e675282))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd85a9248)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x10a60d418)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2fc578ab) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf05d9256)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xc214426811) (leaf 0xb956b236)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x12363f272)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744a81d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11f88e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc54831) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0xfbdf03de)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe0dba372)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a839) (leaf 0x2bf))) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x111e1c436)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1822844f891) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd4da2246)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x132834)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xecdd2254)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb5563234)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x11f637270)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcd593242)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xba1540e815)) (.fork (leaf 0x1e62d459893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x19226444809) (leaf 0x1025fd260)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22e454889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xe65c5388)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1ba36c6a8d3)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x11762744c)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb035e)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x14224446889) (leaf 0x10d613266)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c460881)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xf45e1258)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x11d80a)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1b627c4d88b) (leaf 0x126e46274)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17a2744d88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc3d802fe)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x73066)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xfadee25c)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xdfdb836e)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x110e1a432)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f89d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd2d9e33a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xda19416825)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x105e04406)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622bc5588f) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xeadce252)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xb355f2bc)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x1388c0)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcb58f240)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x19222424809)) (.fork (leaf 0x1762d459893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x13224444809) (leaf 0x1005f93f0)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x1458da))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x128820)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c678c7)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x13683c)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c629c51883) (leaf 0x142854))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12581a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023c440871)) (.fork (leaf 0x16e29c4b837) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1338b6)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc78881)) (.fork (leaf 0x15e29c4782f) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xf25dd256)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0xbc5712e0)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x125643274)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2544681d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc758730c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc48831) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x2022043f879) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148689288))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe2dbe24e)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x17e2ec578ab)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x113e2026a)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422744c821) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x10960b414)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1de2c45788f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xee5d53a8)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x11b806)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272)) (leaf 0x1da394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcf597242)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x15623445883) (leaf 0x1035ff260)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e2b45588b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xe75c738c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1d239c728e3)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x13783e)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdcdb2362)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a228448889) (leaf 0x10e615266)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12d82a)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc05792f0)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1b62ec4d893) (leaf 0x128e4a276)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11e80c)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x5a034)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xf7de825a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x143856))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12681c)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x12e25449883) (leaf 0x1348b8)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd0d9a244)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x15626c45883) (leaf 0x103e003fe)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x129822)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xb0d5a2b2)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x11ae2e26e)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x120810)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xfedf63ea)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15229c52889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe35bf37c)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x114621440)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14227448821) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd7da8248)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xea1942a845)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x10a60d264)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x149862))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12b8a6)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb8d6a236)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x122e3e272)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11f80e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfbdf025c)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe0dba24c)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722d44c839) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x111e1c268)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd45a1246)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722d452895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x107607262)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5388f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x108a0f) (leaf 0x12a8a4)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb4d62234)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x11ee36270)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23a472869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x121892)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x15226444809) (leaf 0x101dfc260)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d22c454889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe65c5250)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1b235c6a8d3)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x11762726c)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1c62cc51883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdbdb024a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a224447889) (leaf 0x10ce12422)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023e460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xf3de0258)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0xbdd742e6)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x126645274)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 15 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xc357f2fc)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x72064)) (.fork (leaf 0x1622bc56891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x12e8ac)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xdfdb824c)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45a839) (leaf 0x2b5))) (.fork (.fork (leaf 0x16625c49883) (leaf 0x110e1a268)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd259d338)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2cc52895) (leaf 0x151872))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x105e04262)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xea5cd252)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0xb2d5e2ba)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x138840)) (leaf 0x1da394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c54869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcad8e240)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x15222414809)) (.fork (leaf 0x1762d4598a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x18628c41803) (leaf 0xffdf83ee)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622a452889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xe45c1380)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1be35c678c7)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x115623444)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c629451883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd9dac248)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20238440861)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x133836)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023fc7e881)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xf1ddc256)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbbd702de)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x124e42274)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2844e81d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc758723e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c457891) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe25bd24e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1622bc568ab)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x11361f26a)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844e899) (leaf 0x141852))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xd5da4346)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x10960b264)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1de2fc588af) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xee5d5254)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb6d66234)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x1398c2)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 6 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xced96242)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x13623445883) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xe75c7250)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc6d8d3)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x118e2a26c)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdcdb224a)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x16228448889) (leaf 0x10de14426)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xf5de4258)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0xbfd782ee)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1b627c4d81b) (leaf 0x128649276)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba15422815) (leaf 0xc2d7e23c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x5d03a)) (.fork (leaf 0x1622bc568a9) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xf8dea25a)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xdf5b724c)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45a8a9) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1a625449883) (leaf 0x110619268)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4e899) (leaf 0x140850))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd1d9c244)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1318b2)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xe95cb252)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x11be3026e)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 5 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc9d8c240)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x14624c41803) (leaf 0xff5f73ec)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1722a453889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe3dc037e)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba354668c5)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x114e22442)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e821) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd8daa248)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc53837) (leaf 0x154878))) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x10ae0e264)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf0dda256)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe214426811) (leaf 0xb9d6c236)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x13a844)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2844e88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc658523e)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c457891) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1021f43683d) (leaf 0xfc5f13e0)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x144858))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12781e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x63e))) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x13583a)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xd55a3246)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2d452895) (leaf 0x152874))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x1328b4)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622bc5382f) (leaf 0x148860))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0xed5d3254)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb5d64234)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe38270)) (leaf 0x1ea3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(finish h)⟩⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d239454869)) (.fork (leaf 0x1be27c4b81f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcdd94242)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1025fd3f8)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe6dc6250)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c6b8d3)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x117e2826c)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b124a)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15687c))) (.fork (.fork (leaf 0x16224446889) (leaf 0x10d613424)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x20238460881)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xf4de2258)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x11d88a)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a26c4681d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc4581300)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x7506a)) (.fork (leaf 0x1622bc56831) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0xfb5ef25c)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe05b924c)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722d454839) (leaf 0x2b9))) (.fork (.fork (leaf 0x16626c49883) (leaf 0x11161b268)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4e821) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x123816)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2d459895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x106605262)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1de2c4578ab) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xeb5cf252)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x11a804)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x11de34270)) (leaf 0x1ea394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcbd9031e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x15224444809) (leaf 0x130830)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1288a0)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x1368bc)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1662ac51883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12589a)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15587a))) (.fork (.fork (leaf 0x14224447889) (leaf 0x10c611266)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc70881)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x12c828)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbcd722e2)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x125643484)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744681d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xc7d8830e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c457831) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x20220438861) (leaf 0xfe5f525e)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x148689510))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe2dbe37a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x113e2043e)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x124818)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x153876))) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x109e0c264)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeedd63aa)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb7d68236)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x121e3c272)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x122814)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x1035ff3fc)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728e3)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x1378be)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdd5b324a)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15787e))) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x10e615428)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x87)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x12d8aa)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x1b62ec4d88b) (leaf 0x12964b276)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x72414944718d861b1448e446f8846262c210446d916e22f448e446b8c821aca234c78b0f2224240f5822688cf090c14944659702058c5c144578d6a26c435944378c5e226c3f1443382f2241a1e3c3c7121105d60ba890687830804141431385660c4a02fc05f07822412218c29307a218ec35d4419920a23142b74413893213e2208c6450e75103e3a189af0e81102e2c383d0880b1adc4d686ba87ab244444689bb11110f4e3e087c305050f4636386c105250f3e46089108417082c14187ba879b0c2416f430b8616234448243c58e920f121e5c77d0eee24721e4c1f503ee09ea1e3c2190e2e0f163a682928787140c4cc84fc875702c4059829087271b9c37582828433242438982190e2d0bde17b855a872307b40f4827a871f07cc0f8827a871b361c6cb432186422f921c5c32117c50e261908be0870f0c845ef438586422f72168c2d115f50e0e1688af886ff0b4457b437d85a22bd21bdc2d115e50b5616a8aec86f30b54575437785aa2ba21bac2d515cd0dce16a8ae485df0bbc567437185de2b321b7c2ef15950db61778ac8868b0bbc563434380162afa1a0c31f14d10cfe18f8a66867b0c7c532433b863e298a19cc2f5148d0c461888a36866f0c4451a4315862a28a2191c315144d0bae50c832305d6282a19ac323140d0cce48688c10c8e2012198c8c111090cbe11c8226865b0fdc47185cc8657115422b891c865318ac40b865e864f0a5c1d086f307290c865ec800117b50c5e2be857f0b02160c14986e10dc6247217eca3f14820bee1d5890285df2b0c14f8ac485ab2b8457180d5893e128448280d512190b4e568894f15a50b4657782ab15e101fe1f6807f120d02665578aad12922a0a049ca9701262a62005c00b15522a5c54c82bb00160c7418f8aa9013229645348a7b00160c7c17a8aa901322aac5478a91150629dc533832714ad0aee536894714dd026654c8a97149e24ec528400b8652026418f8a6b063a297418b8a4d062228f416982d105aa0bbc17d82bb001636546c989cc8017002c4ed42bb857627a217dc2fb13e50bbe1778a0085ab0b5450842d185a22882169c2fd145d026618f831d05ea0c4418a8a7f150229b45378a6914b2296c5278a51149228dc514809905d60b4c5048a0b140a27e405a89f6813328645098a1501320c82194c31f063a0bd45498a9515060c9453d8a6914b60c9e5238a3f126e2902192ca8314da25045374323864627d414a89f686470b4c4fc43218866240218fca5f054e298218ec2f5062e292a17ac31d063e0bd417582d31436287450a8a09141628144fc80ab13ed0c7e18a8a2a863b0c4451c4317862e0c5417e8a2c862f0c4451d43159446000c512431194620a5c51942fd85a20bd450f42d185aa0b4450742d585de0b544ff42ef85f60bbc4f842fb85f60bf46c98d9113950bf600589d885f70aec4f342f585a20bac50642d185aa0b444fe42d585de0b544f742ef85de0bd46c88d8f13910bd600589d685df0aec4f242eb85a20b4c4fd42d185aa0b444f642d585aa0bac6c78d8d138d0bae00589d485ab0aec4f142d385a227ac16982d51b1636244e142d580162742169c2bb13bd0b4616882d31b1a362c4e242d38016274a168c9e1057723f44ee400b91f2273a004c00912e6002a15cc00912e2002a159c00912de002a158c00912da002a156c00912d6002a003c00912c2002a002c005125a001a155c0051256001a153c0051252001a001c005124e001a000c001124a000a14fc0011246000a14bc0011242000a14ac001123e000a149c8ff11f62462148c8fd11f2245a141c8fb11fe245213dc8f911fa244a138c00b11e20022134c00b11de0022133c00b11da0022132c00b11d60022131c8e70015098642f800a84bf216c005425b8f66002a12cc7af0015090e32e8006847f196c00342378cb2001a11ac657000d086632a8006842f194c00342158ca2001a109c64f000d083e32680068417186400142078c2e000a100c6150005079e308800283cb183400141d98c16000a0ebc6050015074e301800a83a312d400341cf8966001a0e6c4b1000d072e2578006839312b400341bf8956001a0dec4a9000d06ee25380068373129400341b58946001a0d8c46d000506ae234800283530f5400341a787a6001a0d2c3d1000d057e1e7800682a70f3400341518796001a0a7c3c9000d05361e3800682930f1400341478786001a098c391000504b61c6800282530e2c0014117870e000a08ac3850005044e1c1800282230dfc003410b86fa001a07fc37b000d03f61bc800681f70ddc00340db86ea001a06cc373000d035e1b88006819b0dbc00340c586da001a061c345000502de19e8002816b0cec00140ab8672000a04bc007066e0012043c007066a001203bc00706660012031c00706620012030c007065e001202cc007065a0012029c00306560002028c00306520002026c003064e0002025c003064a0002024c00306460002022c00306420002021c009063e002a020c009063a002a01dc317001100ce18a8008805f0734002402d83520002012c1a50011008e06c800480430314000401f80c2001200ec04d0001006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x24120aec15d12092116151890e90870ae4472483b91122442415c88d1221002600488e89053221448845c98b92241a413c55b1205200644589108b97221c48840a7814e2402052c0a512011716170891082f705ec483417d82fa241a0bcc179120d10fe21f890088870a5c1ca44418886240221cc439120110f6220890086df172c483433d887a240218dc5c5120d0c562e089068577002418d406d86de01b455b8099155a2abc55c844f12022a6454e8a87062a29b403f8a6e80db200419e8a99152e0aec19e8a97100201b418a8a8914e20cec3ac82fd066e0c8c3c98335140624c450242bb95062a1c15d831480db29b40368a6e904b06540bf4823992e18e464c4821920e170c4ce85c680f301ec03c827a903f17541d48426848b09143bd82288a1f2cbc2878b30903b002418d4347852a19941b3834690170a8448747938f26285a19ec33d15411d8e3b18d5c90071d8c6ad4801867a2a8a17ec2fd14851d663ac8a528e272424317878d0e251fee48183a70fe7240c2c0855e8e372424122862f0e35078e62381e318911fbe5c0858517051fb648782af05920a823a7cc970e9e32623efc51d02660a4c3e4c00505211f165df819917791ece5c78b9117022e0c5ba895f16d91ec662386c9189115be2b789048f5f089449f822e8f5b17cc2e047ab87ee1702164c851059224323cfc0d304f90a6616382988e130f4438482928de701f40bf45fd8e961d1c48e45f78dd21bb4217c3cd12211066119824d045d100648283bd0831067e16780e1054906662fb89070332067c48285fd12010d0e48381850c0105de483818502ee0cfe0a1814104f50ce61de8438864b127427c431f81ce180218ec0db02161a5217ac21d0e9e2422177c295068d0b564818563132a157a169c903113a0b4623f855a8127241424a857f0ae5024637986ef0505002e169879f05a20b541888adf05de0cfc19c800b05ea0c7418f8abf155a2b045368325012229bc5578401148102465238a5b012629bc5368aaf155a293c5288091085e2402049ca6914ae299c53e8a8f01262a9219cc33914ee0d0c04c8a8a867f0d0c04c833f151e2a9c0058ac08f3f03ac58442d396362c643cf82d316151e7e1888adb06f20e0c1b8c0eb160d0c461b8879f067a2a9c188833f15211e7e55e833d15422a5c54c8abb155e252c556433d86222a345458325062b0bac539431185d60ce453c42eb867a1e7c3d58311062a1e4c17547ab85fa29123cfc75914a91e4e509836b14291e265e5800717991e166028005180d1df63be89011996095c666477d99961eb466647779a5e210469647639ab21a846ab47619aee0ae46bc43419afe00246c0433f867229f41a08759063a296219cc33f0ec20bf419c47618eb2295a075cafd15fe03ac487475f97ee19245fc415582aa24123aec903113a121c2ad475b920a12742f685768eb3293c02f8a508eab2ab4557846308ba0a4a3a1cc4118a631546238c491876259461947318cd21e0c1a686968e5706dc13547118f060d5433386968e1f18b438d47098c521a7a383c5810afe0f422b2c3a30ac915862b089028da31b44149434b87b60d2c1a3456d81aa017c2b681548dc7240434883d987b20f6c14142899a220a2468941119206044414981bf039a1572370c4fd0372044414945898b22162423846bb8e2224222acc559120504d609a891a837313e40dc84fc8b2316342c883d08d6317ec24b84f88d532e045c1859512050b8e17189108d4b17cc21c46a3836a06fc27d46a19162240a348c901087a19d4346c44905251a0e03e82288d03243c15b80e3053519fe03589008cfb0aa415a891a8cf31eb44804677921218bc3bd86f1113619c233ac901087a052421c46718e26242232ec2f305d111863a284670e75117e22f84611239116640c88151026205c149845908b6247232dcd111036344a32cc5171239195e14d890e8cab241c0cd80dd02f1194e3c9879f123919465c081691705193e1cf84228c9b199c141461f920e176c30f464b893a243231cc7590eaa0a4a30fc90709760f742f984a48c3b2cd45a54619876615d230bc6450c2b1d144c3873e815b02b44804613920e12ec2e54611921e0b142ee460f8e362422306c647109e115a305c90f0c130b1c2ee41e583ca080434b46058e8a26243a14603834a054c210460182ee241a2fcc809135a20322f8c4bf08fa11d22eec299121d051e0a38151087d17666a082b11a8517464ad817688cf053c23340af9202068405745b3852618a438d40a9920224e405445ad9112269444743bf8452259c112405f80be0efc48045a798d231fa2d1ccd7055a33622c3cd630b0d166e4b482e48af315e448244b1896235b22c3c4b11ad515ae40a88131239155645d88b51239153617982e68a7f202c486450d887e25e42204145920a0514481857f0af1142648688071382202a282c3d9072913d62958474894f232c25342879a220a1c68944d390ae0a6225ac6bd12fa1aea259c69713621a52258cd67056635a221dc43b120112be162890c895b24041b484a2895719dc34286b68953150c2a08282894f12742b744778e0611da252c5c5134a172a21dc439131610ea251c9010be60f7421c44a18a7e14f4141449f87ca108a244c131050511ee483813902e911a63c1846888ef1c041414473834a) (ReplayFast.packedGroup 6 0x1b522cac58b0b2616542c786d112391b5636a8292925f12542bb460981c21822496c2c9058a1aca495c4c701ce0c52494c3b3088e1112493c84f064924961a682ee9247131426182829243131c42b46e181c609ea31ac6210c6a20322fcc5f91219130635986b7041e1b8225fc4c1097e0a0a1a7c34f05dd247e48483a1115e239e484862f11cd246614983d10c7a1af248bc7eb0fd218ac2428292846b1fa411a87e2922b1c1c1e88913890a1572485c7b90f760a0a47fc62510190eb640b88190525095e1d6825688bf189422f48fd90ae255442248fb836606b247cc02b00e6037c013454d8a9a244247bc13f027a09ea47ac1b70359048e0918125052123ce17982e891e3064c0c280dd02fd23be1f784428497092c3c6890891db1ef43df828291d71ef4474c6411019081e0f382070f69239e484877b0ce123966788d02870f3394661838691ab3274657437586ea3232469cc73191922266398c8690ff31346304875866e30da439cc23186d1e266118c3c8f0b1e243c2486d970e2e72435cb87174521a63b08b7090cb2d6c5b8486396b62dda1bdc37b169503ae0758b268fbf2c3c59347c581d62c823d5cb0f16411e4e3af887f19611d7e1c28875193d0e161ba887319110dd61ba886d18e90dd61ba886b18c50dd61ba8869189d0dd619b87c518710cde3af833706ea0e145f7475f8ebe309219bc777066e21945da47778eca218c5cf47658ec61eac5c447638ec21e4c5b947618ec21ddc5ae476186f61d945a6437b86e60dec59b437381d60dcc59140eb868a03ac58847598a2a04ac3ef45c1920e13142f983f30b8113d626187bb053e126423f84f48a0b1c0c1ce82970a6a0ee428245f1853e1efc2a085f085d70bac444432385d62a74191876115690d1617583450eb22a7a2ecc5d90ec522162ec88848efb1df444248cf9a1e347a464cd0d1a3d22fe6878d1c917b343468e48bb99d633f245bcceb19f522d665d838a9167324c65548b1992a32a2456cc93195122a66348c809147310c62b48a1988a315a44ccc4518b1225e1bf8c2e86432ea4190489597560c82449cb7f1725223e5be8b92911b2dfc5ca400b80162d0a445c00b1681222654e834485d722241758a74911329c454443419ae20d021c1cd6f06810de66b88d7486e335bc6ba406d80da2caa19ac06d1651002e036800b16590c4619a8b1280db22241b8838306f201b41888adc91130cd458b4887866a2c521a0cd73068112c66b284b08ec735543b148859aa61d8a401cd51100522066a788028bb334ac2ec477d9a52176238dcd250e3519e66918678871733241c54389998e0e222d1ccc50b461df466845a38b46337243fcc9b10eb3214439cc7110db317c435cc4b10d330d43e2c75f18410dfe5fa837e86fb2fcc1be437797e20dda3c2cbed06e91d7e1c287c50f0a2fac3af8bfa8f0b1e1460447c598263052190cbbb06410db65dc836c86772edc19d478997660cda1c2c865070a1e245d887c517811e263c48bce90cb2e6c431cb850f572dbc3c9cb590eef2d243b2cb3306f72c7c1b9c0eb16190d16559832281d71d84075837b06e62b54558834481d703ac580476195361d665388a8485fb281417e438d94060bf21a0c38d06821d846be4341868236121c6c38d0eb21d846bd47598682360a2ecc5d91a7e1ddc69a45d98bb2352238dc71b1a7a1ddc699471b8bb2351a33cc6791a761ddc69846798bb235121c5c38b0efa33521c5c5a319c10e261c4877d19a50e262d18cde870f0e1c3be8cce870f168c66d437f86fe0e1c3af8c02870f1e14608437f982630721bec37d06fe1d7c600437f8f0a303a1becc1318350dde1bb837d0ebe2ffa1bec78518190dde6098c1886eb0dd41bb875f17f90dde3c28c0a86eb304c60b432186420dd43e28bc886eb1e245eb436d87160db43e28bc686db1e245ea433b87120cec3e28bc486771e245e94337870e0cdc3e28bc2866f1e245e84335866a0dfc0368ad906ed0cd60758b0486470c8c1be837506da2b5a191c0eb16050bf619d875905fa0cdc19183350f25122e24589028cb334dc1648d388c371efc23f853308e9033e3a587470cb20f12063c29f01da033c063445f800219ac321861a8737241c0738342872b08f4484889b0e35095e14b839b0729019648385f30f55017602e82570cf101763b2822a809f0a5c032805d009d0b9e48882f305cd04de03e8137032a03cc0bf434b852a0d2a22cc813102a117c22c464f87c6193a430c2970a09051609c81448653001419443cd879a244242fcaaf089e2ab2193c3fd0a5a0c9a172c2e5122102b61738910815302a40564147828e2402252c4a5120d2176172891090b70b7c488480f85ce244213cc279121915de2bb89048ae715cc482455f8abe240a2aec55d1205158e2b189028aeb15d448245718ae22412303c0070c0d2036000861a85630ac44304807900e2432404c80f12192016404890c85670acc46a465f800a197a3dac80512190c66406890c85730ae418c45c78b8e241a2e1c5c3120d0f5e15383d68e331c6448447158e2a24220d6c00103591c5e38b89088703000c1c042ad855a1ed242cc29f018d12de15584b6804f0a54013427d84fa2432023c003008d0a86150890e90af0a6c487429d853a243a23ac29f08e905660ac890482b7056c482415782ae))) (q (ReplayFast.packedGroup 6 0x9ae297875c8197032c142826a8187030c10084889523230423b8890951f1ec46284529847a07bc11342378d3e25ac11b829287e30fc44a7413b8a5204ec4824a8d920e01d4508412b965e2cc4095813305211a36223868c930b240419e898508792a2e1b4833c85c3244417982e095130e444e74a87833217b40ae4a8580fa01fc1b743ed82e60fb41b74a8191da23fa4e2c7870f1e24724c0c8490d8a27ca38ac90913021c52467c90707d6238c410438d871a342c4678a5b138929fe1ee836e94970e344e248b5949622d21c3cce314960e1a33cc38d0cf1168e52585a2910f1964443478585021e1219bc65905020bf419b8c3c86ef0a041bb47658cb20bf43b28ba286fb0a041be48978502225a19ac65906690c4632c831081d70bf432c80ea80db1964036487585fa1964140887490d3196417e88688ec7196417e8762870b0bf4140865907091f1617e86590f891dde32c82fd0eed29f617e86590eca2e721bdc65905fa0dea1b9c65905fa0dca1a2c65905fa0d1204cc65905fa02623b0c65905fa1d845bb43758cb20a0417e83748efb0e343be45d9871a1762442c38d11091c6e1c6871a9177338c45d48b799c622da1c4ca4b07110e2e5258cbd071529ee6718ce694f3338c674430d87c60f9c14142bb8f1e210a0d1c30d058609540d182ba94ef034442c47ad8f5a241a53ac0d302b929ce073890e94cf24241418a670c4619c2538c0f301ea09ea535c7b316aa2d7a348c90100c60d74348458f8b26163c1494a69920614844fbc58105a9214642885dc934f190c4fb47178e2a269c38b4a678dea1bdc1414a0991362822532c90f059e03c42ee4a298efe28a2531c369109e1aca530caaf089e2ab252fca6d07c229ba52ec90701de064c0be4a5b9a32346c32d8d011a09296668888371a25295e15b80e710ad29563cc877494a7078c61d8c1f184d15c62b8899f0add212e48685f90c8e15ac42587b494a3198433282828a5314a44814a4f90360a3c4864a4d8ba6240a445c7a90f320efa005c6591116002c0938b1c80170cd4005465995a2122c569438d8cb2243a17ec2fd06ae0e32525ccc10f2232fa4f7c90700d2066c4f74a4981ce0fd616282a4869f0fd41b1834e948f143c5854a45858a09e2521c075139d29060728a32906f20dc41a829285df0fd41b182ee842b085418c4a3f8c561a7c11f87e0947b08f411841158c4a1f8a05ac115016a0a0a51dc3f107ea0a0a4bbc977120928e601f8a32946f2314468880e946b08dc1078744946700ac0134a31816a02ac21c4a2f887e033421c496988920d444b48a2d92fe1092515c44b089a2472318c9090c6228a61d48670930326043074a27943a25fc4894a2592020a4c1af86909447240422383b3087d2886481806100ee121448b81d10ac1287e16382a49227240c2bf8912943b240c2bf84850ac1286e32388109433177c2f18470942f1a6410b8696942b0d5c072802681bb241c2f280dd0865072641381c90abd284e0e281ac89f724041de843a88a706ec27d4215842a1ed2228c45308a22472508c907030a039c2194a0f921e039c506c2af10ad27361e889cd0525282e1e882930c561a7a504c7b71075275e1de857a8c330c241744323920e064c4eb43138a0e0a4a17cc8c5077a1cea13fc27f05f20c4a175c90507a21c1c30c409985d602641914a07984e30ea502cd11106e344a093cb2f024e2cc20e7c4930632073c28047418e9a0ed43a04a0399e63412500c3710705035e192849d01ad27fe597851d166127f65ab8b5e93f724142488501039a15e24fcc905092215dc0e6850082bf183c0af867093ef188c40649f5831e10ca3e9c7d3104d27ce35b89ab0d7127c61af86b693df241c0c280dd086527b66378c7693d72cbc28a8b3085032f9c3198be884ff0a0413f49e98e8a053c39d49e79702163c5c140d781ae14024f2c5750b0715f42c149e386d224024f0c48510321f82497c9050afe24ba4efc4750505072e0e585608b07160c48e49dd991e32924edc25312012766483819b13af03bc0ba49d5858a21120e3c1c7035911ee0ca847a93a70f4414989d18c761af24e7c23d044d2736315869a9397342468c49c984a61eba4e3c2f5052127163be871b096222041b88587070509fe13f891a828b04e4482896f131205124e1c581052527062c083d69377065448049b5897212f414149ad96be2dd247ec8fd121d268e34c89a70d35266e1d084429327243c1638946931f0da4306497b85da203a4bcc3a70e3925de2c083b70ae925ce48087a712020ef41b4843892e30d4434c86d7021625fc2144951873a110a0bdc90702ea25440bd434986920bba4b7c905092215fc2bb496d8882261c19e496b8d2e03f434f45b392120f1c1e283a70b6525a61a884490851259e48780e712c7243c157865692c3240422383b5087d051609c81451209256e484862f115e19c249fc93f121d253e1dc8442929b0afc15249498f160d544a4494b889211ca4a4c3a90bc2108a4a3c90f01de17724a0c35d09fa03fc19e493f81de0b3c2ee41458922051249dc905093a0ef4465856e926f24241d388e68daf042c07e842482a7209c0a985608da71b5c369891c926b111c1d1842692670eb448b4931921222bc38946d58ba6184a039c06f00e609ea368c2c9053916562ca858f0b26) (q (ReplayFast.packedGroup 6 0x19cc21143198a7e26bc18c40f181da03c41e44b9b81d2038c1e4493b920a17ec49d4b9586ce0fa44924b93920e17544104b91920e14bc4104b8986762e2c5d04b7f958633ca57ec77f15f92bd63f98af495fb0ea438e437f92120ea45bf433b94f20cea1b6ca7906fd0c8653c888d16f60c845c78897174a228c1b685a714f622b461f88b518a622f46338afd14951e1653c8784970f29e41b6489594f222525c2ca79064121d653c887496ff242444f867096fb0f7c3c1877496ef1dcc042822696e701f41f0870c96e31e8426042b985e20ae25b7c4970c352a9637d8aa496cf244444f86e910752d761ee85d50b9927f65c787b30fde27f2549c4330ba22a4a527c28d149e0a425adc36316412d661858309100d163e2c78902969b124c28885009697243c15b80e710ad2cf638589bd167927ee48289fb131227e2560c9050bda2b0414184970af12d264f3890296870da42f981b88db3311c36c8c4896832e345aa88649543243c15b892092e7293c550470d92e617ec480470b8e1a1c2c3f04b3f8cda0d9c3594b3d8e1a1c2c3f14b37921a1ed44de8806966b005400883c8966717ec24e857a965b226c54849d5921e27544a98610878f0f1c4844aa1851a2a823a2c3c50e8a0edc2074b2b94e6195a594c3b90871206e2f2819902f90f1e40d83c695e724243a48af2948b291448644b98092013425c847d092e2c7a29ac5330a6a0a0a4ddc9bb02f52c9e4888705105129e65d785e5175901b653c806d12b22c92036c06d167925665978b3112b22c72591c903113a209a590c3e712492c7e47689de9637240c297889f0752122c2ea8826963307ac4e74b178fc226f43f14a7394e624844834aff8bda17ec57f890691a323442ee4b1580ea0efa298c9070bda131c18a41c3838606b216fc5210a5e14c44828911061207ac16f4b138c92071435943498cd20d22588c0e9144d2c3e3f289a90fd12c36298890296130fbc1f98282960f0e7c2214b058e7626cc39e4b038f521e641174b018f521e9c1128aff80fa240257ecc7b1a32323c6848ca515ba24f257dcb0b0fbe2ce459d8127163a1eaa57cc90700ea06142e8c9070ba210ca57bc253077d11ee23d890695eb0724149495f86d2257a208c70108212bce31687148e8b0f14149863f0e892b9e11c822e92bf17ec192494392021e9c27d4893920e18044a1817c8567229c159488d912622345c08b8316f22db44af8b6a95ab22743f146f18ef61bc43ba4ad1920622740a94151884a05442114915915e240a45dc901152e297c04c48b7922a240a1c5c38b11750dde1c588b686770cec1bb4335866a2cf253cc06d167d22ee53c88ba8f2729e467c45a38b46327465a437f870e0a0417e86590f250df61be828106fe30c255dc37d185929ee1be8c2a8b47168c53d438999720e22540c08115a92346164890e87c301fc1f08900861f2344187890487f701fc1fd89008bcb179448143f980fe0fe44804a7f80c22b4252bc04d157529060288a80839f073c48641458276051251cc78b15cd12f648385f314fd0d3e25e834e8d2301843484a2780ce28e24d3c661134d282652b890e91df282448848eb944e240a06ec5d501b903962ea89070bca039421946098c12243a36ac6d5120d1e7e38088ea88bf14b41d088ee87e31ee422f42a385920a8a06fc90d06121e7a01ec03d01bd0d2e1b1834a85171bf41f842899a22344c144828a8e2f1c5c484407180e229021d7c52507320ebc2214af18d42219c17147df910e1f7a577c1990bde05e22efc56b08b2177c2134aed833206542b8c57112092bae3d487a70f32240403e822a8077243c42b85dd00760af448d4ae9830219f2573c3a915c52b961a8869c95c718bc457871c95c3244437488c114112b7e46083d495bb32dc1c44adb86d213e256cc4970a4611d256bc49708e92b56041827a95a71ba44884ad1875a12143f2447588fe11d2430c39f10c1140e07f80cd0a052b3e0cc817a959b04e430c499f9206267c4134acb84a608c245ac8b5116d037e03380df14652b2632d890c958f0dcc1bd861d024e2c72110c2210e9e2422562cca1158729ec65985a2905f20bc68943138a160c4a560c5390a6e0a0a110cc970442326205dcaaf155a02ec530890094b7296c38d4965988e259462448d591aa0e1a326c6690c992afe3d086b786d21ada4e8c79913a1265e48087a1087126364838315131a17222bac575132e15ca55ec5250776254255ac3e5073a149455a4abb8726266a4cfc99f0ab12ae64828b6b0fde28a65ba8b8a8ca3346438d44659452242213ec65108ca246a017c279005e09f2253c4a712092ade37c86fd05052ad637e83bb0885284e0f881b314251ece5c887b316d62dd2559c90d0f6e0eb418c450d8a1a24020eac1b303a90a2e145891a869712f41a54ab19702163c5c1448987a61222555cca51a3232dc6848389127b29e467b48438bae20f4421481b874a0a4a146c28d10362432053c3ff07fa0a0a052c0a5127a029a554c5d3104d2a9e24587e0954b231444849998bde15ba402c90d101226644024aa38baa0ea42114aa1906e000c1484a9f8c8a203254ec89d112124e63cc860c82b324140ae893902b12a6e33388fe952b213c1994115850623b408a4a93833215da135c26b12052a463db848991822242142c7b71521) (ReplayFast.packedGroup 6 0x19e4258880306f2161c1a040c195da05ea05fcaad017e0302631ca930bca157a630c7ef16d931765418b0b12022a5c530807e9893243440b863d1011306e5b68b8b1682306c55849e796da2c2c5c58b4113ce1d5403f486d8f0a21b40b2cb8117062ac40b381650f91311e3c98d088db306040bf44758a4611d21b6ca831616317430e800506d91b3e6238c490db21b3a60dc9ff0c39303e60d8422951f2a3c6074343920e01d41a14c5f9876314245dc8bb068a289c5414ba5974a2e1a527cd11149e344a2e3c5210baa171a59ccb39169d31765418b0b0c3a01fc4f5875498b71d645984c5198a2303a62cc32b0759315e3d5861c88a71e2c2294c4f892a2064242857f096d2aae45e8c8f1555313630e8b6095b717cc56d4c4b8c3a2192500ca010cf231164018586979f2f3c43f4c43985230ea61ec865179930e66458c3798a2303c63b4b6991362da2555caab14952e865d0833a8183030448d47778eee1e1261ac8bd127a272e4e58a4a88a70f442294c3186a21a624d5c3c513a60a4c1e889ab0c52197a41bc62f1136057a2c8cd11106e344a23ac49b08e9102e01e83c886b31644205434986b20d2222fc3b908bd1eb62f987ad13420c6a617c0d7075930b6439887e8c47188c54f45258a46149414147178e9a1c5a052c0a512011b4e36986bc87570eac0544c2b922207ac5d94585970216145c1402582ea009430040098bea002210ac2150625185631f861493b3241c03e89d8984b241c5d48b92984714e45834c21917224725a9c6a116a511ee03e847a83fb07f41068c0a95fb0f344864243915e18b41218afc983b0fac1ef847b1201304658e8c109837036c2134c198a4e240a60bc3a905a322bc1684c15867e216a583c3bb160d30463e28c10980f0f741f58c0691d3189c4744abd87522af2609c78b0c5e1a5a121c2430fd519662ec88030cb12cb63748b2c98231874523807e97d325841494bcb80c201dc2fc4b698c5e19c25a9caf3078d145628a851d05252d1648085f31449261e0d6807888831a34348835d130e11022fcc90d075a20242fc863d092a0a4a4d1cb8117151c2606680ff09f9114e4d183510e1107360e6845294cf1e2c533498586ca261201bcb45120d00a60148036968b06040c6817c96032854211487590ea21fa563c3e9069a108a53cc799160127d61b289249103071c13d44658c4e1192367c6cf05251d7e06b82928ddb241c0c089f48d9b16042bf85830d9a0a4a32cc4b10b0e28021c3c8810b0d0db65a28bca80ff2d1403f8ac685fb1bb403f8b4506d90a06376807f168a29e41c3828105fa19643af8cae86431bb45f48320871b2fa41c64a4b97d2292a43fc6ed10fd0cde5a2807f14f20cda3b2c07f168a1d92454c6ed1151169e37685a681d701fc075487580fe2d1443a486980fe2d14434476380fe2d143b143858dda2d1403f8a7907091f1603f87c48eef01fc5a2877694fb01fc5a28a7c86f701fc5a2837a86e701fc1b9409980fe026230ecb450c391d865a2807f0ec1002e5a2800b16a62da21bac6ed168a01fc53c837489632fa4258458797d2161a607c6ed18c92d465a28b50969f2d145a74c0d8dda319a1a3c34d068d2af63c5895a8d571e9c1b286b28d4f0c3455e460586c21a9c35583c50c0916263238808881716242058470806f00dc0134c0b9222203c4ae85c4981323345824c079202094c112421984322d1a602c227128a08ba601c25300fa0892600c90d0926206418c4bff827604e4410415782c6055a4e1c57f13852ff6064885897f70f8403e85c6944b24041ee87a712c2289241bca4f054e20da5fccba90da92fde003891a97eb11fc56a4bf386d219d42604bf190ca21ae435833a97df24043d08a8a8047008c1484bed8cea2dc25f5c62f173d25964b28c3297d32fa44868d5f119a35825f4cd5f061e3582376cc5b17d2316c3768c5c97d324240f78c5c8f672dec3d94be792061b0436383d117cb0e8c5f1cb4717bd2f8649185f30b992f7e213897508552f761fc83dd13b60efa0e5c1d1039516162c2816712092f6e2a9881f0846036c2394b47904e11cc2af4b45968a04ec5a34bd9921e0adc47e4a6b920a2db45bc8a6a97af244417981eb0b890b8648881eb05c11b7e62386df189126de3d489b6973b1e2c5ce4b7f9a0a32845bf421589a2136c10a4bd5927a34225e9c66b0cda0a0a1e5c3cb0c1d2f4640b87ea8dc303a43704bcf90e62f364368784841f083c11f8804979701fc09580bb158d2f265c0816517052f1e0b38b5517062d7c5144bc5920e065403e817a97870654073818500d205fa109c213048620125e0c90d0c7e20141218614977f094c4dbc06b045108b6129806b04591cf639f89b70e792ef6420829c97770a0c55b880c94df07e41124a6d8f061e441174a5f80fe240454b8a6106e50d161a2807f94da29bc52f807f12012c365b08b75168104ee09d8b0d120d2ed61b487a70d7d2eae5d58bb4977329ec61f46bb92121e2c35d4bb7921208bc3c686bb87521aea5dac087121a018c40283ac97670bcc170895d101d2ec611e806b04552ebe2fa884d00112eb65cc85b7172d2eae31f890c975314ac2968282868b0d1404c8a6115312e8e1a686690f061a725cfc9090ef6183a1a7c669069d2e761a6869c935f0adc14e45998bca1664449453f8cde)))) (q (q (ReplayFast.packedGroup 6 0x18bc48782c9058a1d1206bc905121a14842f685cd0f460eac06b418b83160ae23a2c6630ef61e643a287a3920a12442bf8cb082ef240c060890f059205dc48380e706862a340cc88af0c5e0b2416287a282ef2434496890701ce0d0c5468199115e18bc3d18905121a127431781770fe21c62496cc671201203632b896310820adc4f0823682ef241c073890d144e01a40bb81f1038e232c59b47f1920e06140738905121a12740348893142204ec0cc88cb094e1c9c59b47a38cc61dec3cc81450e8b188c398c74d12f1188e1e889d30bc70d844f945df89ea0a0a2ccc92313bd15e64c485788a47190456040c18ef6243c16480c107d6240c4578abd147232bc55183510a461dec1f58aa306a217541d482df0e922f8a291c90d147231fc12183271215119e4858a9b05050fee03c8aca875f210434f43a590820adc3984259874a1d3438e42578f72188a121c90d078a1c9c394874483532e1c4548c80829f169c5a88c808183243c33180c1058a240c55e81eb075228e448380e70ef618bc1648a0910ae283c420873112d6053c48183a907be30744808905101a0fea0a7c14f120628e44838c690a4624120a7c9010f420da44968903115e1c341e28641120a2f1c09c8535085d030648689031472243c33189070ef618bc0a7890d12060ea451c88af121e198c483877b0c5e31a403e8905093a06a448689031472198c3bd862f07d20f944858903075222bc48380e71696215c507884114ae1a5c4b582430fd6119c06041a9920e039c5a58857141e210439889e1046e069c0d483af084e242c65e85e50b321fac3f888fe829f24041ef83a9115e039c5a58857141e2104398869f13c208dc12c81a7029e24d428685e30f46177c3f087eb0a92095c48547f18fe22a4a291c903075222bc40683c5156a0a0c2918912901b240c457874d0f32190435e83d1116e12142cc899e87f70ea4457877b0c5e0fa41f2828308fe148c168855d081a1c1c34e40c1920e0fec60e83e5081a24144858cbd15ea12743f5880d02761fc40604cbd8506242c23f87e28c4f191c3cc84f50c4d32ee4318a00864b248c19282828e8b124c59b4737827a0f32313cb3f05050c961b385ed0649173648689050b9a232c24e8737166d029e1ff83fd014e242c3138a9e81af243446585ed093a1d1459b80d70c8a248a2c4c5d50be612f40dc83631751079e2ea852f172212f4438892303ce20221c1c90d118216221b8c371070532e6486849d1305233e483852f0baa233a65bc9070a4217b41b74cb58c7e2cda4d1c39f0ce110fe480879d087d0de61bc89a299671c241494cb18af226244b74347981a0c341a382828a272ae45d045118a22144c48e4caf8f160d345514cab84e6216a60bc9030a56175460b4ca981322a6464fc5d50979327604c87aa993730fc63ecc5316a131ee641888898b707ac622c239180919e61e4842e8bb333d46828d1b0e3617641b88679070528ee51d870c98370eb450d440b80d6102c113494392020da42fd894291cb240c5aa87ef187919e662286791a2a345c1438ced11c92c7e4918b1e9683307c3c44983921a232c3238b36825f2cbc0978b308f131e243d88c50868334541a047198ef62e7c4c1871886f32db44828c1b06f22d02611c05f095930361f18c2297b7316c5974b7f96fe34525d3c2ff015925ce68889731a2514565978515166127d624284b6912b19941ed89f48973014c29e84b886fb22541be4b85970a0df244bc895112d12c65c2889686e312c41b848a9981a22a25c3cc0d18f92d466068c7a866b0cd45a8406d80da2d425a7cba7170d2cee59d8b4e8aa315445ed4c6d871e2442603c3f9180d2bb657689068b8f171c4834b6996d22422583c6eb160d1eb63d68906906f20dc48448e98dce23a260ec3fb18392f761f58bdc978704e45e14bb3976624425cac66917292d6e2628b5a94ff0adc420862f0965295e03b8a7e9483011452b404b8096290223ac7bb08e92af655e89088b3304ec2cc4319863224323c2cc6d0f09325611e8930992724043d38369176a2d0c33a83d0969b07ac5d845398ef629521d5c9050a720eec2f684a683b7179c5a641c19202094c0358911027e04f44ae83c904f6203c12281ad0d4216cc0ed81c105560eaa646c35d067932260f5823d044d31963c58aa3069a2ea24ccc905077a2662247c90d1032123c18c42d185a2240a53eca7d0f0909061208bbe918f2e5c5d045cd920a232c2f68c6482bb17b429085cc803f055400f815c8013231c0044c87971621aa500ca0116192aae6418c8a8c5b0f141d6862d052528be6418aaa8883240403184408ecb07ac197433b8eca0cea379c139032a1bca1c7c2f3071e302a511c3ad101110fe48083bd121a232c511843f145e0eb418c8809092a18fc3464c8587ca0fa4141486187722182640c8ad191e22d46528add19fe2434676865b1869272e45e89ca98ff300463ac3c5147131ce30e886298e31e6459f4c6d96aa29f2573c1eb15cd31ae1b184f898d331a448346598e3619e432c4c6982722f12316c63f0c5a197a633c90511960ef42fd8c65893a15c257dcafb169d2f1e48184850fc207442ae4aed87ba1eb2500cc611715200e5618d1919e61c6c68285d91a2a12c4500458787a22afa1bcc61d000a2f1c09540bd955e02f455643418bb2) (q (ReplayFast.packedGroup 6 0x1ec460f85e319da18bc09986e9068d04ce6a6874f13661b944a18b73195a240c5aa87ef115e0ea435d8b63111e23ac5bc84b119062e3c4518ba514f630fc62988a9115a22d42fc87ab16762d7c55c8ba1184e30ec6288b87191e329456e893d071a33cc5618ca1191631e443f88730a6e18745978b3113fe04cc2c888bf149634646848d011196127463185810e0e18b22fcc099068a2a645418a8d01462ec22f1ca0f120d17365af8ab88b130d1c37489108a3724444828c19121a2b821e3c589078d11062208292881b0e44622439f878a146c2fe4347809e18bc488889b120a2314487878b073e244444d88c50b9a30343df87bd12460d1a1cfcc191076178c53f8351069a23b4583839f081a1c743a48af48bc7243c48380e710ad173629d883a8b1318a438a4551861a2e4a29bcb6b11ca241227ec9e3132d0dfe3c5837e891f241c2ea83eb196d11be6548906875f31dc49e8c8b1a1232844014365827614bc42d43278b9a240a0ebc3d10d7103ee350889f1815022648285ed0a421e8a027c90f0112013c0eb80fa84af09641d641d7858e243416782c91206075c486898904ae240403588fd1632210415784fd075d0c7e48688cb179617e41e889f3018a1a7212bc90d0c8e1e9c22f845706be0d9448589a70506123c1e2840f076a0f4431640fb921e022416382c919722412053c28308fe1582044c04f121e029c04480fb064e07ac486878b0592240c0eb8537121a075c4818a390e920ea445781eb0f16095c3d48253063e240c09d8139120e17cc1ee85d50d222f8a18fc5510f6e31fc4b4835107c22f7423789070bca0c7a2a8ca390e9218bc457878b0e6224345d981fd044e0f844b48c7f05261ee44f088410cae2cac0738589120d095e486878b077e08bc1f081fd12d2095a29bc90118d230145ee8aa303fa0d4412b4327957a240a12bc7b718fd075e4818a390e9218bc457878b0e6216cc4808c69182e0c9c2968a5104ae075a193c9030baa305c1d488af0f160724413855f064e15441f18a5083af0c3463240fb8112243c053804f05920b142f181eb122a1e2c317890314720ea43a48537147207ac48a87a706d2115c3248727035a03ec317878b04b204ec09e813f0272218413d890701d2075a07dc619041a301411384a30876241c0cc80e7150205f407d88568a6f24046348c05182e0b7c2ea81fd104e157c2a883e30a6e0c322f1cabd120514de528879e81f7042453b40bf817e2aba044c04f01f6243404485370bc61d341da87a7081d178e4808253169a13f44814537921a16cc480806b163214da044c90f009e029c07d80888b671e9c4c74537920613f645781c08983191c3d38a62815321ac630833a811313040f081df0f5e2e6c4b1885701122104164890d1312240c323862f115e13d422f89e114a20f445da4089920201ac5df80890151130648684c1047a07ac6028b03131e2402260cabd12050ebe31788af09ea27841e883270c5a29441b0845f074218344808713136d0c9e1e889f306c218b207dc0fb0e9a28e448140fb921e0b1402780a713120b241d7823d03d62c646028b0300de0fe448085f306d2115c21c86410772090c07d8327053e2942255c3690ce9090e2f984c312462c2459441d78be61e9c1b481d70982115c330863b10ae248c53f8b43048613f20ebc62f0be61e9c1b4845f098212ac3308a5110ae248c23f82af03ae13e2260c7a706d20c9c22f83f18e8a115a1d7cabd120503ee3d787a90be60da422b86490c7619040d6892300e609ec5a184fd044e03a4149878d10ae03ec53f43278be61e9c1b484c085df175416a426186ce2c8212dc6e110ad090e07d829283af06c43f141c1874e1c5a0afc15f046e183a053c90f0382013c481890f05920b1416180a6838324141648cb8814f28e41d48abd115e1e2c482862f04b21d240e085d50a42303457a88b7014e178a0e0c749128622bc48380e700fa1bb40f5878b180a215c106823314fe19f41a882ff05260ba409d88ea82ef018422040a7920a17b43308a51124614dc24b84f913f61812027c90f009e240c45782c7121a198c3bd862f0e62038442b80a710820abc4f083d081af32841c440c19072204c3f540a781c2215c5ec83ae809f243c16480c101ae05dc4818989064e240c0bb890f0182035c4c482c9009e08f40f58a27120217cc1fb890d09ea22bc3bd862f0e621e7422f864d04ae1dd4491828311c6238446d834905de0d8c4ef8c2b075a28c40dc833d0786090c316829304b6075c1308ae30d161a3c5e88a3f123a1fdc2a982b2809f243c48181770182035c3bd895b05f624344c484f5123e193445789370c5e1c641648257014e248c1418295069216cc1d68c0109261edc40680e31736277c48081c110b6013c4408b58864f24341f888af0ef618bc313879907420c9c306871d06c2090a54dc9010be61e845f64a2780d62b2a4efc5f318d5262648380e715f12036457877b0c5e20344c4847f0c99262632b896310822cf24bccabb187d25ae6518388925b191c649432196722d7c19047f1827e013a35cc3610d7105de48782c50182035c0bb82c90f32198c317877b120622bc39886230fe20b7c2e647f1957a240a3a2c641124517361d485d5039105de48380e715f1035e48782c9120605dc06b8905120605dc29085ed115e) (ReplayFast.packedGroup 6 0x67e20384090d39064e50f890308ea287c073819f07f204e44788c1d07ba2404112824f04aa0f9c1f1890b032605fc0c08187120616fc160891b06021b4438a890905da0b8c27a84768da32af417682e311822a4a23ac1f903d62af2233c903074629a218fcab708cd067e1f183e7120a232c2da85ab07f2287c481892f12ee16ec48584750506067c15b88410c4a19841e8869a833f067c07386d11696198431284690c160c7a526cbfd04f5287e48887b70b6a16fc4888903113a16b24f8c6c713e126e60f58b3c92af2b0c63d8ca28eff0d9c30640f181e2182a36ec1eb144d086648483eb0efe17541d48219103d104e1b4884f08251a7e3d086dc8d371a6c34f48cd81c2287a187c30f119a2432492c665124921fe48083df0f3a1432426c7a903be115a415c5e50baa18020f3c3dd03cd0cd619a8b2f00da0c44585895716610f2e1e58908815302a448143c792121e2c1e3433b86f60cea3b0c2530f52191c22b437b86f61d822f1c77b0bc5075e03081d681db03b44874243848624022a8c551120d200e33182248cff1e6433f426b949a09aa321c7b90c851cde3dc8a9e8a731b9429c45c38b86241a130c4c504c11bd664f89068493200c487418b8492062a2e5c737122107060e0890886ff0dfc4844009909a00222cdc9110b36216a2d6c911105626e42e545758aea241218ac315120d07ce2d6891080ab07cc02a4579920a15e42bb46eb90fe2422365c6f50d95117e375845e80bb1e4402e49c7938e325a38bc71715f50bde5d4839d05ed006e00d8017025512365ca8283091a186a38cc7191211263e1d682930c7e20121cbc397131d0866607821897db243c2ee895310892fae3db889d12650e261c48ca119461d3c637888897b30c24386890490ef240c5d48b3d104d0c2e09d830b10ee216a155c2ab1045166653885dc88f3123423c85988a97241c29785508a93152c2a48bde97971b1c1c0467f8f521e9c33f822a938f326411089c6887b24043468293076a10f2352c90106c60fcc3524bb5812a023a4d0c903113a23aa3f9c7f3120525d62048698838725a414941af835e070a34dc9750d351fce1d187f2862b0c6c4d083149763243c3708b4c973b1754212842706a20e8c1d6422d847a08b25c5c52f16f7227441d4ad1920614bc48184870ba62b423f8c1ad04f5015602a87f084d70bec1354b4d9082215a59ec6a1113a302a594c90707ba2e4a593cb390a1e2bea539c0e7098e241a3abca7310ad161e33185868ea71d4c3ab891c96230c2c462885a953f189454f4b078f0625a257ac74f18dd2b96486884f166d11ae3cc846a95ab328c5614a938a5e2a72546c48715a929f644e8a7c950314bc14188ed08fe166253ec6fb15210196483892300c91ed62f385f50bf90f2e2fe83ca8de30b2416284990f691b7633186f08db7238c60543178dba1b6c18b4a778bca06142114a7596be29ac5bd89fc94cb24344278cb894c70ea43bf842694970f841124a018f1629fa3b0c345110e2c9459c8b610ec228044814a3f86aa20fc26541a999da06a2513c23d144d110e29684429463131c2ee42598f160962514c90f058e202a160c90f01c20b044f1c2a90539277e52888e8936f182448649b38d8e2b92054c763015126be5b68a7c8c9f1e2c3274997921e0b1c1504537983e14da4c7c3b10885190e32188fe92ab191c604493783d62c9a48fc8c3076615ea47ec903113a1572477c7a904a6258213cc0d50c9209e236ec5830dba0c5a210c78b06aa108229cc6630a7123963268b7c916f1e44602481d8a422414183836484a30944183881c815f017c05748a580ce009a44ac5a71159048e070812302412206588827a80e701cc113487f8dca22943a58bea90e70c0c0aa4615878a1854149433d867a19d440648698f160d5425947318dca1cc2430c52f1659214e29085ef06dd20be690871a902b20bc688481387721cea406c813102a3162401c0e1135d1fde4578cbc8f8f08440ff85c48f83034c0aa478d920a0c2453a474596be1c9e5148ba08e2f1f7c2878b3881db0b3c53285dd01da09ea38ac90309c6305c1c946cd96aa2d7c65d89028d971f044d345c38baa0fac2e145f997162d3a2b2cd1314b21f1c2c08564826704cc48741ab83561f8a29dca7b1935138e1f38cae826714ec02782c909c604cc42082b70c5e305c2fc8392826704cc4aa88568b131e2c2c446b986a2109229dc90f12221ba416484e3120a244429d8133058e243446188ee85930b2448744e38266138c163890e8a37241c0c2834300ea04ec54944e38266146c4828903121a138c483890f009e11d41d48bd90c5e1bac1c98a51112a2e74480870700fa066c4ec80dd02760b52347c9b30d75189e62988a88c1f2f343f789028c0b240c43487ef1799138e09984e3121e0b1c4c189048bc717940c283a9158d04ce099890d10a6241424e89828b132b1c048453798661ec461643478d961b32099c34702661bac29b8c1714a114de37386eb1246098460b828282670d1c0998537120a16242f1890e8bf31e2c1a684b28bc7241c44181f902760af416180e710b60bfc4a18b7311261bb40c3891b049e29ba2c4c6e5068d14de1a386e912210e360cc8aff02f504ce2c48907068e07e45cc8b0b06222c745928b6b120a01b4005890f1a420b140738c331696))) (q (q (ReplayFast.packedGroup 6 0x34448085f302ee1c5c31585b7121e05cc48686570c7e06a4481828b09ea0e9418f41a9941e24341fc817101a2084c48085f302ee1c5c40b85b30dbe243c0b981b10cae18ac58e833500162a5c04c8887164a2c9c5b2888d16e629ac5b68a61150630445868b4f06fa208c6a689111a42241465682511906177415f890316aa21945a582b5183e29ec45087150b3607ac4dc830108321f8413e891b090e21ac0978b0b184e1ddc3a1878903511c5648189090e2a2af238bc9010d1a0a4c35589028427034410980d102e601f438b421380fa24042f9890d0f6e2304512820f921a18fc109820f06511c5e4878901095a2d143d383690c76134c22b46ab8baa1c5a11fc23f0d35167e64b8c9904362fdc3a9457b921a0b2416788070c7e248c3af40d981b21af2284c90d0f6e3122256c90f058a17721f8c5d508cd06e614989c3076e15ea068c0d116e624120b5c7bb0a110346068816b02e601f448789010f4e0da42f984ad0772264c2ee84d303720b141f8416b8d4205aa284c7990c8e204c4858bd30d5505ae48686471032124c42789fd0a12167a068c16b01a2283c0b9807d12021e9c25683b90be60da44878993169a134c5a186a3098a130c08a416b921a285450f87bb0f721f4a068c911061205c40b5808300fa19e45b9890101a21e9c6118154943f3004427890c942b01f448087a7077212b24fec90d09262b924f6c74f13d9204e37e881293af17bc4eb49fb92220c242cd49f9920614bc2b046798cf224424f2c6a115e50cc6141864d0661265664b821b193113de27b84ed06311fae39988048fcf1fac4ca87e69317121c265497596aa02a24b6c8411265253e4b68900926f0ee44a8414f98a6053a47fc753193123ce5e487c9156122961b48a9a8e2f0e8c5ef45e98e06253a145c39d05150cee03f8b5510ca0d1438b86cd120621ac19d858515620014095432d8bd20cb2441c2c917d91fb65a18cb2837724042f983f709f906d60da81ba8fa70a0c52882608eb32cc45978b81170616142c987588f9f240412987051496300c43d88831726240a397c9a90d3106ee0dd85608b772f342c285ba8e5b1ea43d0822a8aef15dc0a6856e8de7213c57e465f921e039c3f645cd83d623ca210c9490bc20ea44c584208b771fbc558890500062f241484251832e0b2c12845b58dd214a448445ab827604e449d459f92220c3c465885d02722412291c139094f240c5aa85cc89130a0c3208bba88c304ec297842e87ff208c00189c6854b06642f6843283cb210416482a080770f9c01d4137826e2a2201dc03b0b6a16fc1f18903032727e4488403b83ca24340c983f901ce0f741f589010de6068c0f58181159a0bb411382330075064e1f18905032616d42dd83dd07d62f744808c5b054a2b5c48142a5920a16d42cf85ab061a2944320862511fe240c233808907a21a6c25a8839107a1e943cb872f0e5a27920d8c8410cad064e0c981e5121a0a941f383e307d607ac1ff890301120f744808c5b07f211a45ee888b01ce134c4828a83068a2c744438b25164e0cd45b28b6b16f227f4005888d0b6a167c2d585bb11da119c5078b4d07a2188c6768a51182e125c637857909f20dac1b081b1138628543158694833f25d44d487cb033e209a1ffc139085e23b2152c1e5121a0a945e18139061224042cd83f307de23b2152c3f907fe079448689d501ce134c15243ff92020fdc58c432f8f9e1f4a152c905032616d41fc85ab0b76039c4fd8b1911160ff41ff866311da188c15283b7005622941b5890308ae160429142a593f6241431183b7054a0cfc48180010b022b02152c9fb0c4601642cd830f0cbe240a0f2c3f903ca0a944888b19054a24440f281930b6a16ac2dd83f707fa0ffc4808bc3120a129c1db890b065d0cc655b8736865f232c24e884f185e286a152c2a503ca0fe41f58b18854b16d42df87b7143e16b20f2c0e70b7e0fe42da83eb07ba24041978a8d03262c7419a800b15060d144438b25164e2d94446884f07c60efc3b0836b06c207942dd83eb032616ac1f385bf0b6a0f8c1fc83dd12022a34485888b109e0efc3b08361118224dc1988477120613d20f2c91103d6240c5aa8a7503ca0abc17382730549079667684f517da2d341868a51195604e432183f9122211a438a8c6f03ca28540d843319182191c427848910521a84566890513f612742308a1a865f316c197891103de1edc1984a8d97ba191c42783e307ce16d42cf83f90b7e242c44580091206300427a8a510d7a188c48183a3151929a64828b6b0fde2fc24e5c39318e918d631584b2836324141f58bdd186632b41ee890107c60f9c2cf89111a9a316c60f890316aa119c3d8889701122d7c52c82931146208c55c85a7169e29ec61f8c5316a222c445a81b11216340469089cb127a2b746528c83191d06c648881eb07c60f9c2da859f0b762b5c528830d0362000431a8a68951b240c16a8359115620f415d49f991da22742d6465f93f225dc4e946358d421fcc4818a1d07a20a4c4ba863b0c5620e441e84b50f4a1e5c38f85830cbe1f542b041b195ae18d418641ab836206aa4bac9030d3618943158283052611fc1a88975133d28a64208a2894d3244419f85c4943f22744814997907e2a320c9c193121a039c30548f193521a72368c2af132d11d612782330455) (ReplayFast.packedGroup 6 0x52c0b38b5f1742236c4708b75121e0bac0708663150611144278005000600e409280b300622ac405280470c7a0cfa002c84f0e5e2e044828b8302ce240c5e48291076600141b0859513e50cfe3d486d2823700fc532411996aa29d2083c27b1532026457d8053163a105401f8a64811b24344658cb50371022e13d8a9901322bec0298b0b01162c743d5861d06da27ac4ff806b12062c64083408b84f62a6404c8afb007e003c253890f17da038408d885707ea2a0c035803d08162c64234833f0792023404589090002046453f8a6509160d3420f841d10ee24121fac27b1532026457d8b0b00a600fc03f8aaf155a02ec05e8463120629941d9c90511e61cba13dc03f121a04ec13d803f121a04ec09f893a84f709ec09e893a84f700fc13d813b12762432145c84f12bd09ee13d803f121a1274585813b0272240c48386f50baa131c262890f0516240c09d81390dea241c57d83450caa2a0a145c0530516240c09d81390dea241c1a28a830ac60eca145c80d0766258c2228b4d163a119c3d5861d0a2a1d14485839d05aa15a431f8b3684f700fc486813b120a04e409f813d1206241c23789050272241c481813d027e00fc486813b0dea131c48785b30bba195c16582bf059e0ad458e83f5082a22ec145827a87eb241409e813f07ea241409c890715061c541a281eb08322bec435446f80a62bec1a2846f1506243c32ac3b30ac7220414583f48767191c3d383b2888b243c16785dc851700041458922882b240c5858afb0f561cbc3ac861c87eb094c3d781f511010ece1b4884f08ad0bae585807f13ce02f43e4403f807e2fb208ec3450f5500fe01f82eb1532026457d8053023a2c2c58e87ab06da129c263861d13fe240c2ea816f0eb21cbc247813b0bda0fb44f58b19020d0bae01f813b121e039c4a987570dea240a01fc03f12050a9e1de809f8f4e111201fc9d5007e027c4828139120e175404c8a9907ba204c585831102760a9c3d0866313e2243c2ee86b7058e1b0458e8ab117fe2c9439788e111b62ce41ac851507460b52153c03f068a2a0c035809f120a04e44838099153204ec4878b19121211a442b8a7f069a1bd42618393157902860508a32835f1b04558409f807e0d1454180991532204c585831100d606bc2f285d50caa2bbc58e8b250f4e027a0d7c03f01322a642fd803f068a2a0c04c8a9910262c2c188860b163a2c943d3809f07ba0da41de8445082a06bc31d861108ad06be224813b0d1a270c3518562813f129c59c806b120e06140bc809f0146050457c813b0c2206bc4018a33079106be4f583690d6e1acc1e8870705d60ecc22383a30e4a0f5a01fcb0b15f6014c25388c7163a1eac30e89030eb21cbc01f8a9906da06bc2ea89ff13d60a9c5a683f50cc61e0c23387e0854f019c58c8106835f2bec19f80531616231c58e87ab0c3a240c01f8a9906da003c4ff89eb121e01ac1e48b4d10ae0adc2348107139e06bc331812b054e1f821fac90f056e215a083c909115e18bc1e286ba807f2bec0298b0b118e2c743d5861d102600fc57d84a700a62c2c4638b1d0f56187448187590e5e204c30887a106d20fdc2f689eb1252161a01fc90f12061d6439784a7007e07d46028791020e0fe403585d506d21e9c49a861112c21452083c1f5044a094c358403f92061d643978b2f001e129c19f80790d620fd401f8107004d258631d84568d6317b41b487a708ae18ec32085150d622c2449446b189861ac2463c90f058e2fb2007c00f002a0cfa435c27d0e5d171e1f585c6905b0fac5c9481385921772406c4e9099e2c745988c568fc30f446188a0a8eef07ac2a647458c56205c3f3472f920a2db409c8b55172e1d121bcc37917411b364d986c706a21cba291c4591739129e4838b990a462e8219fc33f118e23dc2534541964a2ce223ccba5169e148c5cb405392062d543668ba114d204e45cb404980920134029854108f11d7e1648bec829b05340d2850c8ea706340cb891a8c27241c2f9861288f711ec48346378c6e18845dd47438bf60ef42b8471796f22e3a2a4c68d0a911bfe416883112391b7e50283fe8cdb304461e416d920e24340b685f716e62412318cc330f62317a2fbc911027227ea19cc9010bf60ce20b6c907121e17dc48680f302da18c22fbc911121a241c2ee8909010a01f45b98bd9120a1e2c09c85f710ba1a8428f89028c63020c5b986791209147e4848631009d14665978b310a32147c48e466b808a240c2ea8ba9073a1214413414f983e29ec0a7442d875210b2177c9030a5e0bba27ec3ad10210926124890e89831a34355414f99da30cc3d88c3f1146053a124c2cf04910cf619e8900865b24041d6880d19190c7e2e7832c8427176c4818ba9090e0e7441341a997d6111c35540d180fa03444c9890d01a224fc2d9890082e724043ce85f3098213f41b4866d0cd60ee412184130505034603e8075121e283c0b9890102e203445b9890504260fe42f981770dbe24340d88657063e1bfc0d4431f863e05c40688b73120a084c1fc89010be605dc36f81a90f3a198c5be46ff920217cc0bb879d0dfe1bf437c89610b8a240c14986a10c560e9465e46df922227ec184890910ba17dc3c58b52863f0fe448085f302ee084c4888b73120a03440b88717063e27ec184890910ba17dc4f2431f87f2)) (q (ReplayFast.packedGroup 6 0xcbe504890681b724243d4880f1606292c3d786a112061e44551881f0752175419380db065e0f145db47ed8f320f5a2c5c7b7122232ac0fb81f504b50f5e3fe87f90e7609d43db89110ffa1fe40fc83d711f62c1448443d78f6e24440fc8273121e0b1c3dd87b907ae0a5c12d43d792160a541eb811b0b16241a12dc25b121d1fae48285ed0add155602f83b90776240448281950272055212dc2b704b5048e163812284e32dd42fc426993be0a0a133ca671211099646f826904ce09941388555007d185e48083f70c2d026604c8b391676256464e47df8b2a2c9459d8125161632723e7c9090d1f18bc457868f1579166635886bb111a29ac2cc457b858a15ea075c59501d51f2662a8b508f5731545c3476b98aa22a23b1cc53170d003e55d800e8eaf2aec620474394f6003a39aca7b18811c965c68b4e8da72e345d04335866a2d8a35ec33516c9002e19a800a80db01b45b146bb80da2d92358c06d001501fe03f88628d5f01fc43246a980fe2d821a2c3450fbd1a8e1a28886813302643ef469f90820b24422413780d204da240c077090118de31b828286f70dec4ba416782ce243a052c52b0149046e08d89108427011410942198432240a244cbd3091119ae5fc890681530dec05442ad8f0e0ab224cc7c309310fbe1f7890e82970f7c0a542918522243a1d9c139076519a6028866a8b8f171c48346679156210a2dac6fb0b69195654a890c83af01640eb4319876e0c6208fc2c9023d01263df80488ca701ec014464b85922132321c6610c850986332826085570184155461d8cea1fb230bc8a51201183e25d83131315170633386f90e6d132e3318a5489030c4c24084ca831f06140c74599974a2e122cac099110d02c64828b6b0fde1c5a02bc0b100ae023a1dec3bd11962cca2c7c2c9058e13e22c5c3251209104e26185f3082516163c5834d14ed14c632485308a971d8c2a5445b8dd2226c3178258855b1b0c22d82ac82cf0adc0b3404b87c60f9c323858508ee0a0c528804a8b0b240c27a449989322a522b4c4c712c5158e24c85f0837b06f4199454b8c1e26ba298c6330fe1147605d80bd0f921d5228ac3d111e21f82192c84f064913a63708a4c895f11c432986bc8917241c49186f481df03bc07b828a88df1b9c30b440b87ee238c34f44018b9226441b743ef855e038440543d7982a24421e0c11707810f4e44e87b717d60a4c4d48a5686ff24041b185f3129d08063dc88e90402269a064c903115e03242458015002618bc5d88b1681b30364359433d8cc6188a18cc3a70b021d341eb42f98e86241216dcb2f1662006c28e859084f30e4c12c4207898e202a0f3c9030aba209c2eb8358838b166448740a589862d72026c40b014a0134052840b0e06243c16e82db05b21ebc4e487a912020ee40e283ef120e04e42d58905120624342fd8a3705f215c41628278838b102c05282dd139224041dc870302760714052840b05ba272448087af0f520ee452189070be61abc21c41c59212266c481404d838a0b74026805103ce0f644ed8a4a83cf1c0c09d8c03180a241c3c881e70226240c2a585d510e221e443388270abe109c607847313aa083a0f3c13b12a2240a0e2c9010a0a240a052c90f08160b7416d813b014a04e40a18c03120a24042fd893b0802243406a8611148a071453841d9920a17ec24b8400814b241c205813b014a21ec3e782010be6248c4c640a5920e0b746038319120204ec4ea890d07a602944388b931205029618c890113aa24345f682c9120e17cc20582dd027612bc482813d0766240c3ab89231726079c42082af0002076410388d911be0dfc26f833d00621ea453680a4839f24040e7894105250f4e1e988790b810c664ea8bed121a102c16e89c908de21e4481890711be2364602879105920c6416e840b04a6089403d846f10e212bc482890d11ee000424c866505050c6618c8522895f241c09d85ed095e0dbc2ea8902895f2fb4491875f058a192c103446f82762e4c481440b82761dc43b784af121e1dbc3b587710276240c23780e70ed61dbc48184ad121a230c09d840b153912be48281391726240a237c9070a6212b448688c3007d119e480879d067111163c589b2885323045c5441f907e273220ac89d0b8910161e88405109e0d8448c440b921e1edc2578bec8183226c06043f5945a10a21d9c13b0dea240a1b6c7350fd50cfe18788c10b350bae129807d03d608c2155c0970b1d0a4615f89e284f7242413d804e813f0da404f427b8c6619c20f0c7b7136d06a63348b5a829717ec0a5418f81ce17420b3c6e10539052e1b487a11251049658e850f0a81047e1b581e108ad046e47b842e820f063c36c40b3857a0b0c48d40a592d206a2045cc1110c901ce15589c680a7191c4278b3e808f23fc64b403f8f6e2a4a018c23d00e5003e44c88a112ca30fa002ca8b1201000e481890f0006001454b809915f6240425385f3001e00144a1400f8e5e16141d983dd02ed000e0028a9701322bec585890100a63174001801b0c3a1eac58e894301c2003c09d89050e5e04e45c08b8316922ac437a84450b2613a4273858717da0b1c08f88f9121a0f2431e884d0f5d001609d803f121a09ec54c809915f6014c253808b020e0fac08d890516da1cbc09c81a117022e0c5e486a912062d545cb8b930b16) (ReplayFast.packedGroup 6 0x1d145128c5b06b6177c486890909ee13cc37c8745144a1d542748c3309362434025873f1212177c37c8ced03d61ec4487865b190633fc605890900762e5c070812707ba2a642ca8b5500da0bc435883f918b6307c69081eb195a31bc2ee8a4b180a0b0458c82cd049e080c541827d192e03ac190449b89e624343a28a2503d617544dc864318090d6e48288cb12ee0a4c1a8835b09361ab435c449b921a2414465897707a21f8434d87eb0f1e1894141849b0af215f442546b98f3e2942321c791047a1ae432144f7921a206427b4809920a232c49746f9921e038415788568c871d145f183a31265130604384c08b07160c2bc45df921a0d9c37c86428adf14bc48840c996da15ba063c0c9018d0d9e1b385de8fff03443b247fd82a625b23fcc52f11c629f2131c26318411fde60b832713951fd66888d13102a20cc4e247f187461aac0d282d4881b07ac206475198de31f2206c2f31599005600a840c855b1d4415647ed98a21eaa3f5c7870d861a623efc39d14a11f261f588e30ded1f0631787f68f770f140d889e08f2b2db45ba87950e490fee11c83fa8ae725e42b947a5992e087c64c4797984e1e5a2b7cc4d0add1e7e24d89828e9b24344f48a22819b03343a647978eae079a216c78b085908de0d382368f2b2d5462542998532243a3bccab707811dd6506890e818b0334062842c86af121c51f414f9a9a24145358bb3174a053a013c357004d1ae606686b88e9b031421543d380c201dc04b83d28e7f35340254715817a0592172c66105c91c2e15b823903a91bde37d83c08cf317cc0024671920a06843e04161963a07e43e281608c3b07e4139458b8dd22242139cb1d152e2a0c53087c504e505060a08906825b04b4679457398fa294c3e4456f96ea05522afc30505fe246a288c649096913fe48780e312c513e60588b5714e913a648782cf17d910b62ea842c896f0bcc60543f187e2240a211c7b90fc9105615780e910ad0f5e483852f0de90f063c184ca873f198417243478d5e312c05d8bda868b1a8420a432f8abe209c4a58bde85cb18943cf42d792020da430e800484f71e2c5b4427392022a5c42f816084bb34444198d12848b189c0df876a840b0f742f9892a80df01bc544412582ae049458541f9963a1f7a0f3cc7d0f9206fe4b28c3a8323242437b89a282eb06642f9817482c3313452386a882b7130c5b74157868a2ce459d8959023905565aa890317121b4c3f78b6d1895050e1878309101105060258b9082632f340958c4a825b2b0c1ff8ca08253240454b8a610f89045e0938b3882131e543bc877481df0e741f1842281cb248c24740db8e9614441cf403381c2177200ec7b71222007401980db022604b407281eb1212245447340e58ffa1edc488801d01b627545f6827304ee15544838113025200cc3fc87f5101e1a841d8879901ca23845d740e58f32240c3318623096a12140f340db8066243c3fe87f512162fb41628c70806700cc48582950f6e2444077890506120394483801d00be1ffc3fa87b913aa2fb4304827704ea0d9c49184f915b606644808155027604f447b83c9035a3014407820501b61dfa019c01d02120074096811302521edc48880ef120a0c240728907121e017c01987b712220074096811303d6242448a862f0f1619c2019cc05101e1e4401989030d422fb413b827b04660bb405985d501860b52084c3b9120103de40789030d42121c55440ef803a03bc07289070f761ee40228609064903be1dd890a81cb243c07282c517d903963db890f003a039448283bb12160a5448889930fea0d9c08480f701de03cc493890107922bfc3b0822482131edc48885dd04ee09cc42b80e5120a264c00e810902820f241dd8a790efe242a084c7b7122200743dd87b910b60f241dd8b7310b20c94084860081cb243c3db8911003a26f418485f70272242442d82e5122a07e40fa81f7038a29c413b8b4d10ae155412e890b052a19e442c8aa70c66013a05bc6bb14d5016e0c8816100b6056a05ac907098a1eb200ec01d17d9024e1a389c2803b1edc4888093195609cc2cd890903f20074317885d0d42243c16282c704ee1ff43ff87f90f761fd44de81f703ea1cec39f87970f4a1d343a5878b0ce202d43db82730b3621743508911195624240fc862f0ce20e8448140b5921629441b381d713e626ac05a87cb107a144425b8359120502d61b38295096602dc27f81bf09d21c2a049c01d121e0b1413a82730ffa1ffc3fc813b0126241c3f587bb016a1e640298ab70e7502d63db8911121e16cc4808903027a04fc05a87a9128a047c3bf873b160a242c0fc8117026224244078c05139e1e4410281ad0fe2175421183570dc2009a05ac90302761edc48887bb0f7202d416b87af180a089438a8205130d02d640781f903d607d41e489090e2a01e45d88295048a18bc259890b12b602d452040c3920a06440ab40938276243c162827504e61edc48887fd0ffe1fe43fa81430272050448189050ade15cc04981990bf61604480833d0f6e24443dd8b7301861edc48887a914f2222c3418a6f079224244988295065d030e08f84050efe1cec58280c3078207e4484880f180a290c3c882050fe20394580433d8f320cf2197c3a11215007619787ed0f6e24441eb858b0f4e240462d813b04e6036c00e81f504b5))))) (q (q (q (ReplayFast.packedGroup 6 0xd4453f8856878f0f141e348a999e61df444786d106e2296c1c348a5817a152a3a6c7b70e9921a6317883f10d1145e4a18904813f0f742f9809e868f2a0c1a38c4a8703145c1c0409f876a111c04f434793d61abc1a380870ea922866258a470d5d2266562879e90072b143cf8c4719da22043d5479f99e61df4447812d0f3d1e4e08384750f1f19f405982a08857039c4018857049e19f2039c0bd08c601ca143cadd07162b14623878f11920a1c3688ced06e204b43c9410b821610aa096cd190cb604b210dcc971932086c10f80b289ef30cc27b489197e62402447c7771192196c680488d8eaa1aba443c44717bd2216127868291030a1c564487586c2222c306486b99061cfc64587450fb1049635181248f1f2b741c5878f188e1b4468c879306e1162e3db858a90cb24444628b6690c71af453541218f4e04822c5c89f0a4e230c2c5485f870e0dc2404c8b1158a22d467988c91a0a346c40445d991921762425c2c90bb90d065ea8d190e3622c456288b519e61e3c682834080ff01fc5c4432b86560a4a421c59100e62dfa40fc55f12f5174e2e9881e843b30cc100821c8ae73404464890d0b46183c676884306e10876680890d190615cc4ee8add071631dc645884a8127024c4e840df97aa196c10e4023921a034c18480df005e008a42cc7b10ec521363d886269097168c5628ced188e0a1c10e4843850e1942406c889051d168e6418d0119161d1456e8bd5119204b4404428f9a0224344b58bd51192183c1b884810e36346468d8d111a262814682828f19e60ffc2d1421d917a2032096cd01121a346468d8d111a262814682828f025904c66378909158a2b5464b8c990442222410e81310a6d20f639f888906ee25ac3ea48338d9212d2413c1270a8120263078808903f12041b84815824e03aa3bcc3eb0ef1204e29d842d915a277445a842c901b183c68c880990120dc22f4c5e905051eae46487aa8f3f1b443cf46518ca21202404c71b09011ff661987b111451fae18886bb128629aa3ecc8b515ba1f5645e8bd50f571b4468c879f86e21e4e38d83868b4732842d1478f8f2622fa3bec7931a151dde49e88be8e8b3244653473f991e22ca358c6b1111d002e005888e8e3b1ac444646f980162232368cd4b0ef91ae66a58884870f352c1c3460f9a9a1df22e9cd4d110912066a68386833f28743f9819e84ff1ff44814041808209fa06dc5d30c1d01be3a380da8027004c0374097812e1202354c0e10da119fe3bb8910882b105448743578bc20d5a33cc679120109ee13d8908814b17cc052421380a2084a318c1e911f5100620089068c3b1874480427384e6240202dc05b120901fe2f7807e8933126448645738ae6139a2f7c1570d5114a60c28136879317bc1ee82a6806700cc48740eb81d62ce2100cc1f0c6104864f889d2818f23b45fa403389d200cc06385b31201031e304890c807b1e9c22b40338242038401989110a5e2b8448682c70bb900ce0198529040200f4070812100d6191c063885107921d843d788030f3213a435945298c122432090c06b1212182448680ab0242244421487f90a51048611e81eb144e19fc306409b8136048227dcb0b01322a64078c505091503b63318c048067241407689010bde1e9c07882c7006503c605584fa81db241437c86b90a421c7457080f1139207dc0fa80ec81e3241453286b90df21c74482852115c20804323873f0f5203c43d7473f8ebe115a38ec6b9121201ac37c871d122210a438289ce8e3b1ae4484806b16311be6304890c8d731ae437c82cf01c2177237cc20112711ae648682c717d9160e48285210b050d6e45888b51a020d6a356c7830fc1031e09e80c68d1f12643e942a786be11241534271920a2dac3f78270896f24440f584b68247210415040398072048a31ec63d0d820ca219ac00b111a2d5419a46679386247a24dc81504ba0cac24d453b983e30cc3d8853a8c63309c31843b191b60ec20c5c2b50315059605e846302c916262c48a3889830f7403b84c0837f1d8c0df87aa88c72abc2318aac8c87205412e891c8b7716ec29b44e7986625e4273462d8bf22ee22efcc2918762a3a27bc7b110e90c7e297831e85572e0c1558b8089e7016403086ce885324443db842889cf1ec463e43ef921e0b1c1f743b18f02199a1ccc3b10732110a08cc6bb023211e224dcd111a26205452c883308a110b656e8d4d1869048616380e102410d9e18082e886b7353451742c1982e0c3214cc6e518e90806055890f01c2182a062c0e1053102ae16080ab07c624341008366815f24444608b66815702ac482852105821e2c062890d09e620244658977015d02e644f86e90e3902be48683d10c5902ae05589110a5e0b044868ae081570da4160890d06d62404347820103d60d6c6328ba900d608f4055867f085a0d9405c80af12a90d6e2ea82c1121a1a3c32384f3109e0d6a190c9110f6e11dc214415598e60552160c90d05820c84160890d0756242416083e309e614b448686470baa213c1adc90d09da139c59b836f02720cfa08bcb25022d0c86488889d11821c0c3db81f285830b04488890d0f6e230444e81f30e020d9a166c7d50fb21a6a160c90d121207ac16086470616213c2768b368583243416087b906cd0b06160890f01c22d32160c4f71212177c37c890d09e6) (q (ReplayFast.packedGroup 6 0x189c211897d06c2274c19e8a5910461ea4656842d04560c2c29d442387a227cc42a82c9130234843e785d503ca202c3f084530d5a0aec154878718de32b423a859f123614ec003864306b50c2e1068c6e850b039c142427989c622bc3178c1704f10b4667684248417169c13888128087010c5078906812317944848abd0752178c37780910a4a0b42021c081041624240218c6913f624042d9890c80872414532820b121207ac6378081008632ac5f6430198f625aa17cca8316be24cc4ec8124808730cc3d88b99183e240c48287ef15061a8c5b586b10962228c2d3890716aa01b40588ba50a761284487859b060a07ac2e282ed05e2320c0738d2119da010c483890f0b360c140f589051622171417682f101ce240c3d3825700fa1bb4215878f06d20be423a849107be052c58384308087240454c89d900fa1bb4092878f16be010c4ca8513017e2774100808b06ee31dc5e68c8b0a6e203212bc9431209082e0408903041631a448087cf13f616cc486420b92061f3c0f588690b8a08440998bec8103240c040820b061621844ea890c8417095c180808112060c2c271820b0f16243c15782e112c621145cd80fb180e147c3738c2484af02043178903115e0c0418584e30baa082c3c583a913aa24343e781eb17ba303c12b890301020c2c3e78bdd09c61b9c612425795c6095c1e28485084621da180c081120622bc18580d109c61754105878b07521f3c0f589d5121a243c073825117ba0b8c1488c0f06021b942e08ae317521d245f143498f8e013a185c907041602043c58903075231a4480830b0dca0f7c583890f12ce2754073890d115e18bc3dd8ae28617240c10589070f9e243c07382eb806e2512142ca731319082e48289030416020414240b98c5202e2142c58b13aa2432118ca83024a05846268aaf155a02ec22e8bda84170204105862f120622bc4828ab50f9e243c1d482e1046207ac1f583df120e2404175820d0b8908c64ea85c7121a039c2e088b718ce240444982310b0a32f2118c0e70361082e48187cf13aa243463388b712022454483420598ce24020a8c49d0bf6199a05acb7506f1020e45a8c7701be15dc56e4081918e02044808bc5121e24245ee89030baa02044808253118e07ac041852f172224ec12880d101ce23e408389410ff22432041c0811202231c487890903d60b8c05a825101a20bac07388f90476020a05ac909121e231c0408901120607ac12983cd121a13d432d8bdd0baa29b46378c1f15062e5c5c9852d016a19342e0833112460d345908349158e0c6c0a884eb075a151427884d913ea0a4c42d863f16b102d62908b6d1a420b8467681eb079a33fc3518cad083213a46028b1d024a08ec5aa88630b322d7c2e28ba516ea2fb440e82030e86320c15f8c970b4e09f43be408385221b62040c8c7121e240c48480810106275448680a50a0a29f429988e4814b241c07380371289020e2f980a50a5e08145ae8611098a243444e82848103243c46380b5120e24240f5890305c20b8c12880e7006e0a4415c8233049a08c40408083178a251433181b1079a24344418b3d17da216c60e8b070f0617043ce8b7d04160d341b18a17087a124c40c864716b1082e37e833f03d62adc1058cbd053e14c437842b9923619f415c40b59212243c0f588c705c6240c1e6890d17ba029405a825101ce0344148830103521d4a05ac903121e24245ee82e1118e07ac1e68aed165202d4539852d17521894486890b17da2cf40d8830b0e6a2eac2a487e28ea7170455b8331175224da180c419044e08ec36c42e385da0c0417146d98ea61b6448d494583d610644a2494b8a6a0b4c1ec494581ce09440f583670cfa253448d82b98476061c15c494194920d9c33e48f192d22fa21b3c2ed06cd1b5e1a889710dae23c249ec90d17d62acc1648bbc9277300c5258b928b8f241c2f685c6918f24144ea8a64916f319c48089050baa2f7429084f5075605745c984c50662245224fc39d093d1d161f089688b6f2a0c0928b5f16ea2e246138c3b18a231dc562857b00e6231a2d0c88119d915ee46989568aef2aac3a244a199061cfa241c8b70fc110964ee80d7094109ee48486e904f50e962838483097628fa150c90d0b820eac4918905093a232c07383eb0f0616842db8577084a0eb4149857b0c56083c15083a5121510961a8850308491df63be842c926724045308a9715062d7c40a861c9263198c5a686ac8e6b0b2460044a186ee037a0f3c4a108ee0e5a01cc73503cd005e00b8038925f303c1e2492b87be1bda494c44906bf0d7c5e549278cc60892104c1eb0412301247cc24f11f1247e54c86ae91cb1e7437d88e4911b0524207409981322d7c5418b7517121b4c155888c923b118c045491980da1c7248ac07d11ff094c1df48f9846608c2286c3b50a1918560df838480f3094c03c83be870b1cfc3ec886b13da27720e2c1f703ea071205ec0bd070914f61c9861483b314f40ec48f3950623ca404cb1d15062c2c08e834682532a0c094477d97121e5a328ccf30efa223c404860f1a020dc432d865081bf243467f80de868f312c523834691e7240454b8a61011523a65f68c050412013a473c2e50fa5231e0458bce8cdb19b429b48bf8bbe31da45dc221149d22ce4808293087a0ed41f08acf087522c607388ab8f16) (ReplayFast.packedGroup 6 0x1f3c48140a596161e12048c0251206024405380a510ce21f443c81cb120e0174206890d109e06f41c141cb890a2c3c0e881cb12fe1572052c90f047e240c048805d014e0094483890f01ce00dc43c8867178a07ac4808505014a16cc486830905d209ec18582f114a22d345f6847f17ea02cc11a86730cde08cc3468b7707e908fe48380e712c502960538025178a2404481809100ba243c438887913aa083c052868d0f061e743b98b0710fe23c421a88b2833f084402740a7804a0244438887d1206029c482838d12dd06064d089048287127c32640a7814e067c48740a7847e243c0488903014e017448380e71126060433181eb00fa0a9c13d822504aa10aa053c9030122017411f890f120a009443e8867120e039c44985e5030e06043f98251004a0244433823f121e241443e890701ce224c2f287f31206017443c89150f062ad446b88dd02860d4436b83e90362029a0a1c1b10285094653281230d5a07ac03e827b02f611d40ce878e8247048c0f282c3057a0cf40f5807d04f611d448d40a78d321a5c18b8625014d08fe4a1890481730ea41e280b8846f0e8c4434143922e0a4c315823e8123050c634890514ca241c48780e70286224c0c3818112060bac48280910b360c1417f878f00fa07ac47c416b920622bc482878312060ea44a48a630c5e1f1c4cf8133090a11fc09182370b11050e483890f01ce1dd44818025121e0bac48087cf04ae27ec0a18d21150604943518b990672166460f86bb04e61ecc5d2874316da2c74094890d0b66241c07380371906298454b876d03d609445aa82e30522022c03f82b9184e26543ab8245115a2fb41a48c6f0f2e0b446458c770f122f345c08b830556164c4984143921e240c3e7825713f6243448082eb07be2c1c3c1890701ce29742f28935075a050c49f8906828707ac4fd890d0c8e216c428833f02d6050a1edc90d0cb633fc60f8c270eae09143cb842d04da208a19cc90d12021e741ef8ab507b60ce41b1890a87b72434480879d07be1e0c2fd8339119610fc10784dd189e23c2041c4a101050bae48782eb120e039c481847b00fa05ec0ce8905112606040c387cf03d611d4532827b0f1d0bae4808907121e039c48187cf05d627ec28b42eb921a319c17585b2868b2f343ac8784868311645ef431386260d5a03fc1550a1e1d64585807e82fb13cc41140438a6e1d543c2403f897e24941414025804a09840218903007e010c481802502f900fe4868499118211dc01f417d8f9209842ea890f00ba0b940f5827b02b6241430c82f102fa24040d1834103d6241430c82f1061209ec44e852f0baa0f841f1803b061a11d44918a8108fe172406a89f902c62a1a1a0cb9101a2039c3c9416382c602cc5f6417d8a5e17541ee850517c1056e172826102b611dc35387d28103034408384750cf90096040817d121a009463485b31201086e5ef83db129505f60128309120e2e6402180810f6230cc4818c1f15061a8c6348901152e29841a282ab13d603ac35d871d0962228c4a185b312562db405b8d01195a2e945dc8627121e3484073803700ba07ac32e827b05d233b45aa82f1140a24cc5ba8b89184e08040df835f094215dc45a8add117a2f5468c86591a2a34146798c8319160d043a78995043604c43c7880b06e6065c585810d02f90d7e5418c7718f231bc29b8869179a2c2c357434581020094634890106d2241c02189030a0a24ac3d3830b0cca294448780e717da283c5a6803709a60af4161803d00ba23b431d81eb04f60ae45fa88b3046619bc3a28226861724041b487a705760b94090843100c60d44224835f099e136c26a861b0dc50aee02c80871165009601282a7921a213c482849d13050a1648283b70b0215d20cfc90701ce0abc42b40258086240c48285271342243c481804300ba07ac13d890701ce22744828527004a240c0218905071a02040ec4025920201f4449817b105600940c3819d0fe60f44215878f08ea227429386f7154a2ad41f4819e84f70bb417f82e883b30da44828527118a14143d382e512ee076452883d9054e10c20b0c3511251017648483a904f5010e02182e112061f3a021c90f1206010c04087cf03d6098402e85b309ea24041058a65120a0b8c0b0866101da2ea4119855101a2039c083892704aa19f442b416192061f3c02e820b04da2a0c3518b55123201b4040805d109e191c0eb8903008616cc1058a6516da33fc13084f50ef232b454c8d210cb633b43d88c33183e208c641822b010e09e43aa8ab118de1c5c44b88a30b4e10b40b0853a84db191c249833f15c905862fc8b7516be20540b0422b909e191c0eb84f504c21014149822b0c7a1ee448587230e3e2ea418689508457213c32381d7080a0eb414988050e4218f2105c7cf03d632ac5f6405d92061f3c0f58ced121e010c2ea80810f6230cc60f8a830d46243468089fb05be0d142e2859b190624143f98b55060a250c2f6806d123202c444b88a31a420a1402e86630c1603b42ee8cad024a0834101826d16be31bc64b8d11041501763e7890d05be24142f682851a4230cc3d88c1f15061a8c48c806d0162225c45185d512862fec17882ed011234040f5822b0f9e0b7c2ea8905128617b45fd808903d6038451487e105761e1c02e862310aa21242778582845704945af82711772))) (q (ReplayFast.packedGroup 6 0x2f345aa88a0829f24041c681770245050e6768c790aee322c56e879f158a2bd42bd4123921a230c24e893d0123021c0484121802e2414488852710ca31bc5cc8c1f16d62a0c35187ef0d6212c43d88c331146169c44e88c510761c143e78d21121e32b467689070242241400b8911071a0762090c90113b211d40928a65050a1aec073817b020e02c43008b55033a2e940c382f9051214ec289820118ee21ac6808875109e127460d40a7844a0efc3828abc8123149c0a840258746111c4e04017814e005c4818091004a02240908867134a21e40918309064e17344844123921a124c32a41219206029c5eb87ce81cb14842bf849513ad029e48187cf002e024401281eb01122cf405382df13f621e40e540a784da243202ec5c10f0617541d18ac717522adc1cb833080b71e0c1a881430dad008e1a68698802f005c48180910baa0094011887900ba07ac179805b0c3224341cf868f04c2213c1c1839d0fb621da040c90d09fe094c03c8a6d036e071c090405b9206024400b802302b62412017c9670ad232da011c2e10f9d005e48789030122175401280a70102237c43c887111b20b94091802312060094048890f0102269443c80e5014e237c43d887111b2048c0a7826102b61f3c0f5836705ca1754184861903460bc400b864709ea213c141839d08862f7c177805f08b2204406a856d0aaa030c0cc836f14e6137c3c7860d04662c0a00bc90301221754012808110ce269448780a701ca048c3e781eb003e2a0c3518b551232238c43c861905e2053c0d1830902b62db41b387b1186632b46908ced183e340400b8b1d024a218c5af889716ea228c6028bed0466080c10682bd0166325c637827d00b6169c2fc89730a76128445a88bd1906277456e8bd51a32196468a8d0519e62b146458c7704022e245cb80d101ce041a011c90d0d1e191c1ce83411009007e02c808717c9005e18481a101a60b1c00f878d005e005c011414f85ca24045a2850506d21e9c315863b0fa6122c22b8bf501ce0792091c2e511c6219c3e781eb0baa0f841ee85b900960c34480890d0c3611fc23a83090c3209ec06a89f905e2159c0b1815881cb0244012808111b221c443c88df12061f3c0f58c0713aa243410780e504a629b429188830705039648084c10be61102040c9030f9e07ac053890f0122307c54186a3079a0b8c48680e50246070c27a8a65167a302c2cd833f19060c1c5aa806d1232082c33180ed14a2348465681fd0406084c6378c971616055c05b8897029e2e5c073808110ad082e54186a316aa24640368c83004a0f345328b6d0de60244486864712061f3c2ea8c1f0456075c04383a30d5606940d3814904f2208c5588be30ab21cf46378717175a121c65688971616055c690814e838724342d989008247029c48187cf03d60f3448680e501220f841f184f510ea2944411822b010e2ac404889030f9e07ac1e68a6516da24341f183e7121613d41348c6f0cb633b43d88c33004a02442df8b97183e2a0c35186b10962228c2d383eb195a07ac1e68cff1a422d540368717174a14ec641842c81cb029c487802512061f3c0f583cd121a02442ea8c1f15061a8c60380e504a629b42748b1d024a1aec38e8c0b067e320c5aa8b5f14ea225c0e1876f0ed21db42e086d702460a4c315820f146a1a6c5d187cb05ee242a0e1c9030f9e166c1838c0b05e20f344868883067e33fc6768091183e32b420c8c05180607f41018b9718de325c5d287430b4e070c031863f166e34845f6849d07b60afc5b6827d0e4d070e5aa865b19da307c541875502d62a643e2807f0f2e3484216416b8982070a091c6ab034e2232090c5231009039604889030f9e07ac4878c07014e0f344868ced183e2a0c3518901152e130464184f50be605dc14983ad0c7e02ec58e81250c3a04a435d87b30e3a225c605859b067e220c178830716aa201c6908bed093a0afc5b68b75068e1c943a180e50982138c29e40e598de0394656841907b609f464340e583521d4a05dc0e1059e1772053c90514ca02ec07281eb014e34840488903120a148448785d504f62c442f6894302b60a1410585c50b360bc4182812101c2182a090c1230f6230cc60f8b6b15061a8c48189050fde1ac45aa806d0162225c451812516be09c45dc86270122056c4a18025162216f45cb8513184e08040df84a10242198c0768cad041a080c6378c97043904863d88c33183e2dac54186a3120624143f786b116aa01b40588897114604945af82711772189c04880250b7a2e5c2898c27040206fc25084bb14e6320c290828502b633b42ea816b024213844cc416b953220245e6853718f215dc6458377051e168c4448cad02d631ba091c36f150a039c083878f0856048c356847483a31dbc3b484048177241453280a70f6230cc5b58a830d46240c48287ef0d62307c01280910b7e2e5c25888a307ba2a6448083eb195a16a407281eb1a421484676890f162225dc0ad820b190634045aa806d01622e945dc86270176038430540bb824a2d7c2898c27040206fc25088b50b460d7c05d807312e610b2072c9030f9d029e0488903120a148448785d5004a029c4ea890d119606f4480825303a20eac2f6849d047e0efc2e082a101c908fe4868a8514e6248c32288d1166d074607082cf0bb906f6633890c814f) (q (ReplayFast.packedGroup 6 0x1a8c05b890516da2d545af8b75184e03545cb8ba517722164488809d1532348465680430c122c720e6c90d09ea0984190416589ea0c8204ccb6d15062c2c0ab8b5f16ea24145c4837901320dcc03187148287080442c8c1f184e320c4888615003234446898a0518de20d431786e904b2111414941079506055c5af8b750bf21c940b286ae81ab027c61981a31a42320c65680d101ce041c41283bf10ae061c12782af05520a24676827d0c5a185204ec7cf05ca098429789050a0a03c454080d101ce041c0ca80d5120a068c1df8857049e0274439867c8087320c39f8a8319da185445a8d111a260b6c5028143106a010a0dbc017006e240c488889d0a5e24041ee85f30a0a13040bb81b7058a2fb20dbc26105ca0da43d388e711da122c251804901ce06dc218403f806e005c488803f02b6240a01fc905039a21a46378017122200dc69082e50f6230cc641803f0976143c2ed83a5107e0d546568a830d46080c5cb861f1532082c18685630be211f46808a3f0a16135c4118b1d024a218c2cc8ba5114614ec2d384a113ba2b741c58803191631dc10080c90f8a2abc3aa84030c69082e130891105ca12a425d85db094a240c44e848706ae1344540839d0ab5080e03e819501ce05fc0868856839b07344348908839b005c4888037007e12ec2ed891517ba129404f8911121a23043db84bb0bb6098417284a909321a3c4278477072e0e0c0f982150fae28fa04fc2c517d900fe00b8911006e00fc00b8911006e176c1d2890107ba17cc0bb81cd0c3e03441df88ef01ce0a4c256890d0f6e2304107403f920212ec2ed83a506d2027c5a287a7007e0f4431d86b50be211f426a8a3e839b2424374889b078d00fe48083dd06d20b943d384a3077200fa095cc6f040231dc2bb84a115ba0e2c0e6801880e731bc5418ac50af6325c64c822100e614dc17a812b0a95006625088b51906307c613820118ee15dc645820315ba006430a86df1005080e2bb8add1906322c25088b50c2a22ec40141fd907e189438841e7937e200201bc03712050736676888102c5072e60f8a8311a60dd4637845b0d9d070e0f382828343083c149417b95ba0e2c0b1cc470f55056654c89010036229205cc0b9052500de4838a0f006d02d65b68a8302ae2a5c52f85ef0169054654186a30d762d5453a4121890a07342b04037920e005c4888163121e039c3db8d01121a34840ac80370f0633b45cc8c1f15061a8c090817b18661ec43318799014a1b3446b88dd10de2f1448089430a0a0da4476815113020d341a78a5908620fd458589eb089a112c51581570fd6297c02386ff0b1a0acc2cc8ba501921d2c4518bb9184e08046378627007231dc250857706ee1f5406b8c83191505ee483890f01ce12b20b1c159002e244401b8783113a241c48780e70242058c01b81590242005c488889d178a2404583879d02f6243c48380e7095905ee48683d30b8223041ea8bab0a6a0d8c45941638cc61e6417280a50d9a235c46e8bc5120214141b48151130210c4242848d161e20c45158bef0bd613942388abe82b3005c48880370f0622744838905156a149c46283d5121e1efc073864d1286053c4494151846e206c33a414f8a4e1b3444e85e50fe6268428a8a0b069a1f2c476839d1645048648383e107be26ea052c91105ca1bec1e083e907ca14d40c94037824232b400b891119da2e644838c1f15061a8c5e289010f9e02944868cff0cb60cfc3db85b3041e243c07380371a4224fc32b85dd163a049413982cb02521aec3d9871d112e2e943a1816307c2053c6418b6d16ea0de46138757048a18545a081510f1631bc3cb84a10fb205644ee416383be0efa0accc971932265410f867c814b005c4888121178a24042828a61152e32b46768b99120e307c54186a302f630cc2d987b112860b943d38369121e34045b680e71a42068400b8121178a05ec690894316da24042d98d010f6230cc5308a97195a33b45cc8c1f15061a8c1f08159163a0494139812910c616645ba8ba511460de45dc8c270402213461d885902c628144f5886b18ee31e46378537084202920b1cd211222240448783690f4e32b448382bb02c631bc37488b118e90686191882b02ea072c58e812504e62d5421d87bf0252218c2cc807f076a0f645288ba51146309c100869103422ee4122885914b20aac0e141cb802e24440908bc502f634844838901121e039c4a18b6d0b6634041b487a705ca1ec46198a61152e32b444e8ced1732307c54186a3064620ac0ba8b1d024a09cc5aa843b0252218c2cc807f174a228c61382011772091442c81b703420aac50281c386be21aa0dbc9110cca134c29a84570e661ce441d41a192020da43d3843b076a0b94218844902ee1b34204821a82f7241c48780e70959058e4808ced0d9e314463b886b14b205dc4b485ff0bd61fd20acc993120d048600b8911120a149c46282851732307c3f78a830d462dac35884b1195a22746768907071a1e8c36781210f6e243c690890d1a02039c2568c3303b2250c5b988a315322764415812516aa1aec17c8a7504e2144c5dc8201109a1d8c25088b51906050c1c285370aca24745e64121802e24444828527071a1e8c48381210f9e241c0ac8915120104865b9812082b3319c486890f01ce12b20a8c90114c22a5c54189691562) (ReplayFast.packedGroup 6 0x231414281231a02023454c8a65121e039c63787b118662e6460f8b6b15061a8c3f786b10962228c2d3819b024e03741f7843316aa01fc00b813b13422d544818a8316be016c0758b0b08c60d543ae84b90fbe107a03fc07f00da1ecc13885130a76080405d4123918a191c42787b7093a21d427e40bb99da32b425088b51a4231bc63b857710d62b744b982211132320c645408d920a17ec3d181d880ff244444e87830cc6053c1ea4079920e283c0178c6f17322a0c3518b55126601b43d98ba50a7634844808ced12862db45ba808d002e2d54499894316da2dd46768911120622740178c6f0f6230cc5cc8c1f15061a8c48c84b11146169c03687b3174a14ec69089010a0a1e9c5308a9702761e0c33181b707be1b344868d010c122c74479807900fe1b4c5858201068a31dc29b857711a6320c41e408d995a023430485b312190236637802f0f6230cc60f8a830d46246425888a30b4e128445a8901120623cc2d986d31a02080463b857710d62b746888d1311520a3441a85bb0af5020654c8809163a2c2c541815908c60d1203fc90106d2240c00b813b1a26097452c83a30cea053411b88fd0bfe2864166403f8c5600fa03cc83f06aa1e0c33181fd142e065202dc15716aa2d7a017c02f1206016c27185d507521e2c00b813b0f9e2f74607805d915e1fda02dc02f002e241c02d8139121e04ec57081231219016e483890f01ce24143088a64809b052c48f4045875222bc4898298805f00bc487403f8c4a0652017c903039a241c2ea807f1212005c09d804503d627545ee8821007e258c27f802f0ad203a448286f506de31b448085f510e221e446c8080807f0734483890900fe01145ee89030baa005c09d882103d610644ea8cad1a422e5c6378c1f15061a8c676805b16aa2464258803f01c229cc58e81250dea32dc4318bed167a240454c8b6d174a0b2c15f801f04a630143a18a6d0476169c13e872f184e1e5c046890d1206005c02683d30f6e21c436b81a0807f07345cb8c1f15061a8c00b807f1212241c02289d500b62d5448c84b1027a33b448681eb08322f746568d2112061754637813b052201745b680bb09d2094c6028079163a0494536823b0002218c5f6865703622cf45d282cb003e1d0c13e85a70e5e309c3cb81bd002e2d5448189070baa2e5c484813b183e2a0c30980f11616020c605811d0f120bb45e6803f0cf906f654c808d1206005c02686d717d502ee484807f039a241c022805d16da2e5c60f8a830d46005c4ea8b55123212c40368ced17ba240c2ea813b121a32b46908c6f12022a5c4998a61098217cc30987b302ee2c2c0018ba50d5e309c3a187970b4e079c0418789068a02ec58e408d8106302c3c482ed179a02fc045405d802e275402d890d17ba07ac48185d5027617b4465849d00ba094c57b8a6d047e0e744418b3d181e244c046405d921a127446585ed120205dc072884b0119016e48689030baa005c09d8905037a0eac2f688cb093a240411f88fe808b240c0e6807f120e0fac2ea80170276208410189d5121a170427a890900b601743c188e111b6148c0f5876f0eda2cf43e98045073a127c4a8866910ee2f7c5a386ad0c7e1a2c3e588050e520ca20accb0b15322a0c58e880902b221b2101c907120624142478ab5098a130c4918ab70c9a1cdc4ea890c83cf06c45f541cd80fe039c30880170272241453241b792221edc56f407f80fe2444481889d002e04ec091890d0f6e23041ea4123858a2fb203fc123121a240c03f826102c9048e1628bec80ff24440e6890d0f6e196c6378c1f15061a8c5aa806d036e049453a8b99174a241c48489151202298458e8129152e240c0738b5f195a227400b813b0a0a2304107883b1a4201fc3808c270f2e0654585896319fe31bc60f8a830d462464036812514ea225c5d287430b4e24045308a97163a24444818ced10d631dc5a0854b13fe1d640918bcd16da23ca0e6c907058a039c2ee41b7859e03842ee4195890e17844da81530625058e38d85d2810731bc041412b8aee128456e838b1a0215ec6238572820f24440f38828802f005c487403f825e312a01bcc6f0af604aa00bc037007e005c3e4891081c71b2c32787d281ab0abc2ea890107ba17cc2d9890d0d5200f4164865f040e129201ec90106d217cc1ee85050f4e00f431d864112460b5a069c2c517d902de03e83be813f2db45ba85f90eb21e5204ec33b13fe0dea04dc89d0baa1e2c37483a915c60c9c497403f802e00dc01f891102b6240a01fc037002e240c0e68017006e240c130803f02ca340201fc1b7007e005c01b8903013e30cc60f8a830d462c2c0ab86bb0e3a02dc44b87b111462db4482891116aa027454c81071772189c01f8903036e2d5400b8911006e027454c87cf01aa02645cb8b6d15062c2c0ab8b5f16ea24140d180d101ce20940ca83bf10ae061c12782a9020a09f45748c870606202433880d3013503560db803f002e00dc48187cf013e080460f8c271222027454c8b6d15062c2c0ab8b5516be2dd461989050346348435180b7190632b406a8b97174a2ee442c873f040622041f78415055e2c744048bed10ae0af40718391180a08ec119827d179a14dc63c8c8b0aee2b741c5816310061d3c0394203836e00fc00b803712061f3c04f8201183e30cc5418b0b02ae)))) (q (q (ReplayFast.packedGroup 6 0xde46138201037e010a05dc9110046240c1308017027602de44e80b7042623b205cc90f121a0b1c5f640b7913a265c109803e816324440118903113a34844878d010162182448640b1814a021c58e8a831616047401787b11866307c48880231206056c19a812510c6225c4518b6d113a0b9467687c9195a005c09d8b9701e22e9454c8bb90462189c5ba8379028502b601b878b0d9a0172043c903004617540178017027605c40b7803b003e134c04340a586aa12ec1ab850b15a2107a046c903113a008c1ee850514a211fc5fa82350cde05aa03cc9030f9e243c0118903011a01e41d58a5109e901e604686610046241403c85ed120602240f585d5002e04ec4868bed014a0bcc1578a0f146e24841428cb7061a125c2c7836105261984186894303d603b43c889b10baa11fc56c862b0fa21f3434a8407133d029601787b1183e240c48287ef15061a8c5b586b1011a008c03c890d0c12049435d84f9112e005c08c874318662ee43138bed1a02250c33085ed04c202242ea813b19da056c1f880ad016229cc65b830d1906125c2c78361014902c603c802f0046240c0448905128617b4046890d1a02005c54186a30fde182409281190f62307c5b586b10d7613e444b874318662ee43138ced02b607ac1f880ad172e2c7407687911a42198c65689b1169a02c4031846306a20f244ff88ab01b62a646378b0b000614ec30282010a6e31dc09540b1995a307c4118a59052618ac34a83550006309c10081bf06b502b6017802317da0b2430481eb01da1e4433082611206175400b813b0076320c0528351181e0fd41ce89230e1102966908663195a208c52c805d085a31bc29d408d80f2008c482802f0bda250c481808903d6175400b813b07e201f603e8841169a1a7c49083ed010f222c311407d81ba120a03cc91100462414481815a80ef22bc193405b803a2cf4587404d890a09842ea889d036a19a41cf8b1e804b005c09d802f1206008c2ea8be7003e213c27a85090fa60a4c1ce8361181e0cbc4f9879101da2402011c017120e008c09c80251206051409d890514ca243c48380e7120a250c5b982a50dda215c3e7818111d6061c15481eb0d4223e42af80ac804b00945078906808b1e2c05c4025805e241c00b8023120604e409d87cf008a21a40128663009a08240998bec809b241c00b80230272250c482404598de01dc022802312061f3c33181eb121e005c4838139120a039c026807d016e1bb412a8a6508560bb45d3404d802e241c011813912862412022cc6f009a00bc48189070046243c3e780e7008a07ac53c807d08d21b3402d87e0808b241c00b80230272250c4824025921e21a4073878b0f9e24143668045078a07ac53c8079115e1f3c4828319076e1fec01284171202304c1048133177901e6229805b93a60b245de404d80ee00bc3d88c331732307c54186a3120e005c0118b55123212c44518903027201b40588ba51772189c3e7853b0942348467689050fde2dac09d8059010e016c41187550bc22c2c001820118ee01e40468537179a01341428cad11960872046c4a10aee0ddc487890701ce348446980d701be07ac03e885717da23e437682a9056a207c059404d9506013203fc57715ba12841bb88d30af6194203cc907002e008c09c8943120901de017801700460b743d88c331732307c54186a3120e2d5448c84b11146240c09c806d01622e945dc86270f9e14ec2508d21121e33b4482813b01ce01e403b866310ae2fb465682b5059222d44a1807d016e23e43768c8304aa19f43d289dd15ba01fc48380e70c160784486833309da1d8203fc12514ca048c25382891a0208043bb83ae80f322741728905118a241c1d1858100b625dc2ae85e5033211fc0bc83e1038601f448087a7088e261203bc94300fa2d3423487e080b70e8c4fb4023921e005c483802312221ba4481889f0276039c14d83a90f16210453f82af06a218bc51c8bc70789008e483807900fa2424488802f11160234483807900fa01fc48780e70ba21794484802f002e222c48889030276215c157889d0046340446087b710ea1dfc13f883b08fe11da011c02f18de2e6403f890f1506241c03c807d01ce174400b8857021a2c2c0ab8105165e05445d2853b16aa016c3048b1d023a05541008c770aee1ec46198c1f0d46246425888a30b4e128415788410bca3484481813b00462444481889d005e0b945aa8b990f6230cc00b813b183e2a0c03b8059010e0e8c3f9801f10462ac43aa82d316da0f646428a99195a0dd414340238176244444e87830cc6029406e88dd11ae288424281c90f7e15841ce835900460452046c90d09322304323884f10ea1dfc23b874d121901fe637802f17322a0c4818911002e01fc0928127011a31dc100851316aa2d7a046c02f18de2e6454186a300fe049435d84f9174a14ec48485770f6230cc60f8b6b120624143f786b10962228c2d384a11222241c03c807d002e04ec4628285024634040468a99121e039c6908b5501d632b40a58ced110205ec2db8c831915052e0178c6f15061a8c09286bb09f22e9429d857715ba1ec46198c1f16d6240c48287ef0d6212c445185a709420ddc43588a914b215ec231866c824f241409d89a081d70cf40f280dd8cc61ab203fc02f12222424483807900fa241400b813b1206) (q (ReplayFast.packedGroup 6 0x284c48385d503d608e45ee8acb196e01ec08d8904805f242445786ef08c900b63e78902804b2cbc598812f0269008648187cf002e00840128239180a07a40f68027921e0adc3708856804324443e48020804b240401089110baa14bc00b8a090037243c00b84bd098e006a011c9110e021ef40f94021920e282400b401f9222149c5bd401b856e215a00cca09002f243c00f8079002e006c00c8903004604ec0108025096e242419380fb17361dd2012c84f04c21f3c242881903d6016c59e8c010cd2242a00fc90f002e240c01180790032006c010895d0276007c33f82af1212215c0138326803f348400d8017120600bc0118079003200844f58d010f6230cc09c8b97183e2a0c3518b55123212c445182ab0baa04ec67687cf074a281403b81eb1616000c6378b3d02ae309c10085a718ee23ac08c801f16da00e458e84a10aee04741bb8c4b117a2f340b185370049009e5cd80fa804b3464469830117a9008609d804c803f2434070860a8037008c481801912222274024866911cd006648187cf121e00bc3d88c33002e01e401e8139172e307c54186a316aa246425888a300da008c0f5895d003216cc48082611206175409d801f05ce33b427a80210cc619840768a51195a34841868791073a006c607835500ba0094585800318de055c10085a714ea11e429d80828043240c0118019005e00f40f5801700f213d409f85b31202213c32385d50276075c012822b07460b540d286ab07c20c3400088f70dc20084234836b004e180a012c02f0f6230cc00b8079007a04e45cb8c1f15061a8c5aa89190962228c09d8903004607ac4ae801f05ce098402e8c6f0b4e208c676806d003216cc54c8901109e203c59e82f105da348401b802d195a2c2c00181a302ae08045f68c050c1229d463b82bd04662c7423c891b017e14ec097854b0a6e01fa00fc023007a07ac00b80790272006448185d511820e7c025814110ce009400f802f004600f40f580190b6624043e4801700f23014119823b0f2204ec09c89030baa012c5f6814110f621e4433895d03460af413b815b09ea239c1ce844300360b545918bdf181e14fc02f867b08e6030c5e8863d123618e40b48040803f00bc00c884f002e04ec03c803d1206008c2ea804b027205044338be713e607ac2d989010f9230143c8801f11be236443c88c10c8e148c03e84eb102100f600c8023120609840b24021805e006432389030046175400b813b08ae27cc3b0879907a2292c3f8401b9206008c2ea80ee8033240c3e780190046005c03c895d03d6098400d880f17da00846378c170726067a010c02f0f6230cc00b8079003204e45cb8c1f15061a8c5aa89190962228c010812500da29d423c8bb90c4e14ec250895d004607ac00d854d19da240c40786a1005a000c1008c770aee0ddc6908bed059200dc65685a2806f240c01185d5005e005c09d83eb003e0cf2016c5d502760d5425d848706ae00fc1d981530a161e4448080ed083d006e011802f0f9232b400c81eb121a01e4487801705b21ec46198139172e307c54186a316aa246425888a3004204940368a7508f22ee43138b1d027e3484680890302762fb416482c3057a00f4602823b046609f400d839f0eea0abc07886e1153223d40168c8304de032c39583ff0a3a056c58d810101f222b45b6809918de2c2c59784f7040214ec63b88d30af60bf44ee80d7188e010a00dc02f004600640f5890f121a01e400b87c90042240c164803d180a08ec15e82c3046609f465687b1186604e45cb8c1f15061a8c5aa89190962228c092806d14ea11e45dc862704c22c746908d01027633b405b815b05ca2c2c0018b6d01e2309c1008081153206fc29b84a118f222d42bb8add17aa223c00d846313fe072c01b86e911d100de01787b11866307c5418c6f00e600dc2ec401b804600bc0108261163a005c03c801916aa04e45cb8d211a0224343d88c33120604ec60f8a831046017463788d30af604b42ec865911aa006c42140438716176201bcc830501006e00d80bc8043243c48680e10c15006648187cf005e1ec46198c1f15061a8c0118911121a00641f781250d761c7403c890f120603545aa8a75112e228c5af81a3055e1f246568d211a02005c09d815b05ca22745b68b750086215c507841517da00845cb80f107220af45d280ed17721e4411d82330c4e09f45c48c27040206fc01f80810a6e31e401b82c10135010e541802f00462444486801907de049403c890f12062d545af815b16da2dd444e82e50f6230cc60f86a30d761c7453a889711462c7413087c9195a34846808017027602940438b0b172e03c408e8ba501020de45dc8537184e08043138c79037e02b201fc355107e084c01f84b28033008c01789110f9232b46908d010f6230cc48180170276307c541815b05ca2db405c8b1d024a0cd44318897114602ec585811d008602e458e8a83024a02ec585811d005e1ec46198c1f1222008c481815b066a218c44b88a301622db467682610f9232b4690890f1a02243403c8017027605c40b7803b014e215c5aa809b10820aa415a8b5f18de2dd404f85a7177214ec04e81a3049e006413e8c87068e2a6428288ed01190276488802f0046240c0ad8b6d0f9232b45418901152e298404e801880872e5c0788ba515322ee4118862716ea) (ReplayFast.packedGroup 6 0x6141528b1903d6134c19e8581050a15e451b849705da015c37688f90cf9002e00587ce810f2424504890f01ce215c3748841011d01fe50489090c5e198c33b877b074e0f4420e869c8017243c03a839b0276063c00280e7030a0a943d1823d121a28243d88c331732307c05f8b1d000a1fbc4878075031e2dac00584b11146284468080e701421bb40ce80ad0cc6215c6568683110a0abc15a80a3051233b454c81f9010e2d5453a89ad174a2e2403f40ad921e01d41cd813b031e001448888c5050a039c44584d30c4502864a18004812b281c3d888950a762774056405792021c3406e83690ee211aa021c66310921b1455f4005921e015c48280fb000a010c07382910f9e04e40c2807501ce05fc0cb818d03d6322451e87f9049a03e415c40578086243c0028905178616cc4804043920a001409c80fb121e01d405f890d0612061407389d5178605fc0cc804313f6217448486a112021e9c1b4890f09a62d343ba84570c8218ec3178243013e2b6c0d58b088087243c0028905178624344ea80fb0086242405f80e7169a1dd402b404381f614bc002890f121a275405f8905178624041b4813901ce01d40c2817f033208f40f5803b0e5a19d444e890106d2039c58c84d30cc6161c30b859d0085001607d8005122201d42da8428800b2434002890f058a2fb2047c24b121218bc44f8c9502be0e840634005800a242448886e91579015e31782e5120217cc1b487a708be090c02b83f30cca134c448405791da2fd4141400581f6241448780050b66240402b4071823e28ca02bc9110ff2059414a8528800b08f461980fb122214bc05f8b1d066a2db4482890f00ea243468080f30f6201c45858185141200ec60f800503462d5442b82af056a0aa467682e500ae2444172889d00ea222c01d852f017e17cc1b4808f0df6198c04a84d30d6e1674491804307320f4204ac3690cc6260407a408f830a2c54050813680af2a640fc8c9d10c626b444b88a300ae1f244884057995a273c58a8885026e1c1413e802b1466194c2fc8057012a037c03f808f190e175417d8c4b05a62f6c1cc87d2800b03ec079800481eb244429788e30df60ec4084831f08da041a002c901121e00ec3d380bf0be60da421c83b912220b944918675000a215c42082af01ea03fc0b040f581ea134c5a140f5852610c431580c78cca031c528407181f624440798905121e215c03a888b047a09ac0c2810f0076023c3e48b1501ea0254038813681eb2404227867881e7243c03a80f501e62a2407d87c9122103ee482890f00ea063a07cc2e3122103be4ee817d013503ae48084d302ea2242072c90107ee05ca071c451065501fe5dc8a0700fd03863ce8369109e191c5e986be80ff320c3f6809b00da01fa06fc289149e060c02b40dd94762402049c0931385036e532890481b30d4c06d40d592021e842554069921e241404480d300d208140b640d3830a039c1cd82a50289033655b8399066102ce457877b0c5e1cc2003c0070165032e3d88c3680ff2b7445a807e817f243c05f890d058e251a05fc033017e262448740bf817e319c48040c38f6231bc61c8130817b02f448840bf806627ba05ec89d036d007e48888c5003d02ee24988190a0e27d205ccb4b002d02963cc80190c8e0364052839d17a502de1e682c5038901fe5ea877700fd02c613089090f160ea444f85d50032005c07182670d260642056cadd186e02b203fc07d00fe217a056cc8b158a0e2c041cc47119201dc1b8838700fa020c2d08a0281172a0c092872f0556022a054c6f9011b023435e4087810e1af2026cc830099026e4ee85770e9e026a026c04d0aee322c1c440098f360022045ca83024a2db448289ad17121b4c5e4851d0115029606686b501fa042a04fc9010f4e0b5a029c79900a502766198c430139026648084470a19006e61988be8033006c480890d004202644828017013e241c00c8aa1076610bc0fb81f504b5027e5a580168033240c00b890f056e006c4808019120e24841eb409d8f621fb204dcc6f186d026600d894280db320c03640918152152c614833680270164048400d801a004a046c6a3104e0492043c1f90b2a045a041cd1b105d01fe68c86b880fb3464417407b98521d5a03ccd210c1d01de69086d080e7189c39f406d8ed61cfa02fc5a70e7d017631388ac80b717bc3d9404d98a231e2021c12112050106136890c807f0e3c488403d9196039201cc0d3121d005616287348023004400a402d86fa1ff200dc01b004200b400b8c5b12062d2c46740378422013a00dc017005a243401c89050bee241c4818aa1006e00e44828021005a243448789fb0bee241c09d8017027e240c00d8c5b0f320fac5c982b7004e215c0f888fb020619243b788330e15006e619890d005a243c0108039120a17dc48389fb0276005c09e813f1206175400d8c5b07d62a841b78a830d462d540368b93172e2db46908b0b00060adc4668bed004e055c58e8081057a0b0c00881f111f629ac2cc8c290bbe31b46058c83174a003c3ab824510b233b417682f1094202fc3cc8649002e06cc1648b0b153200844868a830ede1db458980d9096a013c26c8c6f166231dc2bb8c8b06ee0a3c44481af09ed00e600b8039002e28240108017120600b462d8aa1091d00e65048906806f00b44868021002e))) (q (q (ReplayFast.packedGroup 6 0x300463e806d186e03bc4118056809f02e4483404d803206a401e4043920217cc00c837f06c628ac12f83c2806f240437a852d003206a44854035921e00644808c6711c6001c00b82490032240401a84bb0be613241b483c2806b121c48083df00321e7446d88e10be60cb40bb80b90976006427a86f50a5a2f4c00c834b121618dc3f482930a8e02ea018c1eb07f500964c780188047008c05c89068047006448888c1002e14bc01280bd0852227401181ef0e0608e41138c0501a2122c4804025922214bc00c8909015e1f0c0584009801200944a18904804b002448085b3121a009400289070012240429782e501e100963e78005120e00cc48083690f4e17cc00181eb1632172c1fc80310f5e00041218bed0592192c31d809e803b018c41f80d88027241c29781f91532187c27d40098f9e000c0358b18800700144838033000600746338901120a17b4290849d0af20eac00986dd0012131401e40098afa127448380090bda148420085d7009d007648689d50027000c0098005091e2412009c005120e241455a87990cc624142f685211246190425a87070af2138426f846a8007243c001400792c603a40124003800a241c019801d0006241c48085f307ee198c0dd83b9009a2434427803d0c8e13146494003800a241c019801d00060abc48085f307ee0354331877514e60a8c0094003800a241c00e8901000600cc2f983f701aa2fbc3d0866301ca14e44868309000e04ec1b285af1736088c0754007920e0fdc29c88e10dca102c457862f0762010c003803717d9001e38c807f0dd61d242e781d301c612142b040039212007400289070066039448682df18661ec400289070066007454b81f90b2a2e5c480836907ee119c2cc88a3163a218c5d280e5121a340448485f3031606ec1dc8c8318de0ec46768bef0f42198c02186d51616327403288e311c227ec24d8b55027e000c01a84e7183e017c0348c8b0aee00e44ca87a5008e001c5f6406586d2198c032875f08d501564168906809f2424372888317da1404027863300de1c6200ec01d0f9d00de01b804f03fe302a01ac03503e2009a00ec005120e01ac36e86630f32007426284c300e2002449c88750c8e015426f84cd096a021c46d8359019a024c0e84087920e01540048ab70cc6132c3c086890d0e1a141ac80cd01262732038c005120e13142618ab7098e1b743cc81eb00d6243404388e313221b6c3508bed0112000432080710235022649183990cd20222043c005120e13142618778803b1b743cc866303d601ac00e8005120e00cc04b800900a621d44278647096a1b043628055062a236c3b6835909ea03342e0833113a60eb45d4849303b627d42578b3d1172021c0884097803a0014483890d05be17542004093875a27d2044c75f0679021e089873a80ab0ff401ec4f5066100e61bb8038803b1f3c36e801c804b13fc636401d800a241c01285e7109e191c49c84eb0cc61e6425a86c30d8a00741d88263166d007600289070bce17d4012884f127213ac33187990c8e12d436186c5003a0ec42b5803c809b0b145f64025921a27544868005120e17d42f383b1004a22bc059807f03d6241c372804d0db62fb401b404d920e11844ce85c2804b24240f589090112001448388e3176633b448686db05da2cf45aa89fb0b4a165c019818b00aa31bc1d88c830cc61e643d88b1d0bda0cd45cb85f3153207e44318ba5005a30cc6808b6d0bea179c4ce806b03461d9c0438c1f0a762fb447c805f057a009413e872f140e026c1bb804d107e121c1aa8153012e1452026cb0b193a312c5e68537009a2f54464807906e21204366807d0c860ab452c408f97361dd203fc62f0dca198c3cc86eb173e11c41e5874700de212441c82b10dfe188a01ac035056e091c013807f03a902260028907121a24244ce82df0b85021e01a825b0e1601fe47d86c90a2101d6480835d0e12253a034cb6d186626b41bc8a070195015e1bb8c8b007322f406b8038807b098c50d403b909e241424e85ed0a4215e4049800991c2002201ccbd500f201f42408370803f1b94027884480270da45b8400b878a11542fe4005800a00ec24e890f1196002c2bf80e70a3614843ad803d12022f0c488896307a5002e00580131222007c36e87ce803f004c48880050076243c005890118ce16ac05b8a648027004c002890f00ea002c01d87b70b6a007c4ea8bc301b5004e4808039000a02fc01d801318ce17ec48780750b6a149c465849d113a1edc5488bc105260d744c4804b0b7a140c4a740398072002a01dc90d001612b4073890e8017283c02b89010076002c48783d312222f0c0344057800a00ec2bf800b121e039c05f828b00ae0ef201dc90f01ce1dd4002803b14c9015e09d85b1068500ee002800b121e039c03a8185054a007401d89110b6624045e1884f093a232c3238a1b0ae2205c1db83bb052621d40eb89090cca19845a687c08077001400588c30a4e0074427849d121e039c03a8185054a286c2d98817120206e443a83610ec201fa005c7cf010e243c005803b00ae00143868bc30111021e02b81eb047a243c00280e7001600ec38680ed15d60fc4269862280ff01fc03a80870451015e002800b1222056a005c005121e01d400580d3121a002c3e7890f01ce215c5f682c300ea0e6c09d818f000a) (ReplayFast.packedGroup 6 0x144838261121e001c017823d195a15bc5cb87b1163a30cc330800d00b201ac0768c8300ae07a40b280550026014c12782550dc234044828b6d066a218c54c8857004e2e9401682b505520abc60f827d19da2ee401e88b5008a243c0178007001a08f402c80ed03d21b8400289070012005c130816510ae0abc6768cad0f62320c58e8055066a2e5c330801310c62e940168c33004e307c5dc803d116a01ac02b824f04aa0ad448282a904fa15bc0298a9916da3404014800b003a2c2c64e805b192e1e940fd891b031200aa022ca89053e29445aa8669042600e44d68b0b1712327450387ed01362b7404180c30e9e016c022400b8b2222f4005807d17aa2b740258a0717122d544d6405b800a2e5c00b8b1d0012241c003802f00b2015419a86610026218c5d28b85001a08f407681e904c20594013890f0dc2215c6808c83195a1ec44ff83510192007c5008c6e80b319840028907001215bc0298900809f0014004890704c215bc02783e30325012e3f6809a807b0174039874f0ea100e601e83e30072244200ec0590039004e00280170025002600480068017002c02580768057019c0154057814e244202ac15b12210116022891080a7001407889108043008448740518dba003a027c0051725002e0058370809b1ea43b48228800b0014003400b870e002c240401380262442025c00b00f1012617289108087012448840418dd2244201fc411122100f63818910806f1edc4884035913a2442019c8d91221009646f8910802b0fe404289068017243c005800f0012240a005c035001e18bc01e889b0dd200dc012890d0f6e008c483800b04822efc4e48791072a1c4c59a81f7106e00cc5d88903110609944308c0111b2023c14980c1086e0c743da80cf0bfa155c2a986068017009448688c1006a18bc01e889b0dd21edc011890700962404481801703820994430845f11b22fb42f9820f11060054149807506ba15a4491894f0182002c237403d9206003c0048035001e005c3748025121a008c48382650a5e07ac11e80370f6e012c36e822f12021ea44608b2d041e1d0422f85f311b2220c0e789230c8a0cb4402403b920217cc46083b5028e104435285e8806b00d400b8902806b003c01b890903d608f40118907007a1b74117803b0f5200d201ec00f0012240a01dc023120e0094486804b120217cc486884f0f6e2304624809e806f00dc48140398a860e5a01bc003000d00964ea80250012240a01ac90106d20b94121403392121d24387403189522442015c0e900562ed4519402f803200bc4888903000a233a017c0190006240a012c0071205008e00c80051205008616285dc802f005c003401f9866307c4518094803700340b34019800e240a00bc0050066241a007c903000f00843e780070032005c0078c5b0b662402007c00f0172241a007c00f12121b94457802f000e00640298ba90431003e00783eb0172241a007c01b0172003a00dc9110172233a007c0070032213c48385d50076003c4678907003213d400d8ab514ca0c9400080348037001c007803106d22a6448385d50032213c27a80a500a62adc32d8a83163a02a40728125119e2e5c00b890f056e191c6198b6d10c62e94016803d052e01441ce83990a5a0eb401b8b590b3604f45aa885717da096c04580e903e206cc0d6803f004621dc00f827519da02042428c6f12f233fc621809d0036208c0368577004a00e201ec007120e0064029803c807724141d58cb70b8e130c46d80a514a200ea01bc4df09d6100201ac01713f604fc0134031800e24e400c400f920e001c00c884f0f32191c00786630d6500966418c8a804700641d6890709ea213c323866b17520a0c275839d16b203da007c90f018a02aa003c0070172241a003c7cf121e008c0078007002e2f743ff8c5b15ce24043d68a73056e077c14e400f8f9e005c48782b707d617540038025001e02e400c84c507d6001c2e08c24801f02e40074025920a2cac0ae400f800e17541f5802317fe01543d6831b0a5614b4480801713aa1a0400c81eb0062193400781b3038e13c4275833f166d003e00c8b210661001e00380b9120d001e0038023001e1f3c00b8bdd18b62b9c3d48098801f001c4c885d5074600643b387690eda109c0d38149081d001e3e780170046243c0038ae7056e003c53981df0539003e0118007002e1d945a589070032092427a8c5b07c2240463389d507661bd42968041003224042f98177052618fc4278a511925001e0118017000e1a045f68017006207743184007809e24040038017121e0adc5954007800e117c02640078172008c00c890118ce0ecc4ea804112020f7c00b80230492243c00c8c6711c61bd42968c6f006e003c00384f50be605dc47088db13aa009401a88b90fba010c24440358032240463383b307be1e7446d88e10be60cb40bb8293004a0c3c45c8043175218843f281eb15e1003e05c8017049200644808c6714c22a5c5418b1d011a00d4585805b121e238c00384f507be1e7446d88e10be60cb40bb85d5025204943518b9710a61bd42cc8ba5016a2db4296800f006e1f9c02b84850526085c070405794c22a0c00b8249163a023402d8ba5121e0064633800719da196c4ea8cff03c61fa4453854f0a8e2d545c18bdf19060d1c2268a2b068a1464423807b0122)) (q (ReplayFast.packedGroup 4 0x2e483800a802700c4352400b8016004c011401b921e0b145f64015921e005448682c517d900160028902802f005c4814003805a0ed400186a5003a006a018c32d06d900ae00c8903120201ac129802f0055000e001803b122100b600183ce8057000c02b402980060592013c0030851009600180488047000c2d6401f8006010200ec003007d006e0018030802b000c01b4013800600d2008c0030065003e0018024801715bc0014009909e24043d385f306d2104c5848243013d000e00187cf1205000e00780090006240a004c00900a2001c481400983d6003c01189071202240c00b800719120da42f980150f5e1ea40ef843914620ee400484f5109e29444964009800e275448640078012001c4848ad3157a001e003823d000a241c004856f009e002c0248053120201ac008863b0d82013425a401180120124002890704c2004400289070baa15bc00d8035000a004c483401b852600e41d1828305a62442009c0430cd20a0a008c017163a27fc0028907003a2c2c18885410d8e0d441b0806300c2002c004804f00660094130802f195a15bc5cb800702ca012402a8053130227cc5a28d0110c6166454c82c9174a327464180c900221b3400d841b0025006e3d886cd003e1e2c63740138702011a008c0110035002e0048035002e) (ReplayFast.packedGroup 2 0x240c00380011206242400f8abc80030064017890f001a0004370823d177e001400a8021120e24340168017004a213c62480088003001400a801b12060064017890d03d208b40008907005617cc27a8b090016004400787af0f52009c01480030025))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4200080a000000080002000000004000004084004000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4200080a000000080002000000004000004084004000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4200080a000000080002000000004000004084004000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 74, 86, 91, 98, 122, 157, 175, 205, 207, 215, 229, 234] 0x4200080a000000080002000000004000004084004000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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

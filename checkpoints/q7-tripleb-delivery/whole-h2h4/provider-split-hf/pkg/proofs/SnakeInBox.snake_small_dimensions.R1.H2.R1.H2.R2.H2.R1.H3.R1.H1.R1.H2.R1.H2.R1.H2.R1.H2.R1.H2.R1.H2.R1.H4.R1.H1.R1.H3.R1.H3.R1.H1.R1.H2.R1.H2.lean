import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xba1540e815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63ac6586b)) (.fork (leaf 0x18628c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcad8e240)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe618c29833) (leaf 0x13683c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x128820)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0x133836))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2bc53827) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11518f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43a869) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbbd702de)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x85)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12c828)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61b435863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3945686d)) (.fork (leaf 0x13a2444688b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd259d338)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762744d88b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b23544c859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdfdb824c)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x640a813024043084)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xfadee25c)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235462855)) (.fork (leaf 0xe21a433849) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822844f899) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13623445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xced96242)) (leaf 0x17a2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023e4748d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646b899)) (.fork (leaf 0xe21bc3382f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd219c32863)) (.fork (leaf 0x1d22a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdcdb224a)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xbfd782ee)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x6704e)) (.fork (leaf 0x1ba2844e81d) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12d8aa)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3646b897)) (.fork (leaf 0xda1ac3282d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10a13d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2b452825) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e2444788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd5da4346)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da39471865)) (.fork (leaf 0xf21dc33837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb6d66234)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc778bf)) (.fork (leaf 0x17627c4d81b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xeedd63aa)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f636c6985b)) (.fork (leaf 0x1e61d439863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63b47586b)) (.fork (leaf 0x2022043c861) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc758723e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1322240c809)) (.fork (leaf 0x17e2844f81f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12f82e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c69893)) (.fork (leaf 0xf21a433865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15226444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x121892)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x15a2944682d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x112a23)) (.fork (leaf 0x1b22644a889) (leaf 0x1458da))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5388)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc35867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xba16c2a853)) (.fork (leaf 0x1111a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xdbdb024a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbdd742e6)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x5702e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149862))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf4de2258)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1101ef)) (.fork (leaf 0x15a2744680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd45a1246)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e6394718a3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb4d62234)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1b627c4d893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xed5d3254)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2b45582b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe0dba24c)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de3b47586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xfbdf03de)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 17 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21e434867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x14227c1081f)) (.fork (leaf 0x14e29451883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19623c45883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd0d9a244)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x116a2b)) (.fork (leaf 0xfa1d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb0d5a2b2)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e440879)) (.fork (leaf 0x1722c454889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16625449883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12681c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11e80c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14a864))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf8dea25a)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21b43284d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e23c4580f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023f470881)) (.fork (leaf 0x1422744d895) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf0dda256)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e61dc39833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148689288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe3dc024e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63bc758cb)) (.fork (leaf 0x14622c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x120810)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfedf63ea)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c69853)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x130830))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15224444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xcbd9031e)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1da2c45688d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe5dc4250)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda1ac2684b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14224447889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12589a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e43a839) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbcd722e2)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x87)) (.fork (leaf 0x1ba2844e895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf3de0258)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61ec35863) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15a2744688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x123816)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d639471863)) (.fork (leaf 0xfa1d432855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11a804)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12a8a4)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021c437851) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x15e2b45588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2744c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe05b924c)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1111e9)) (.fork (leaf 0x102a03) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfb5ef3dc)) (leaf 0x1121cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 21 4 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba35462895)) (.fork (leaf 0xf21a433849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf616c1d81b)) (.fork (leaf 0x1822844f891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13623c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x122814)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d439865) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x129822)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xee1cc33863)) (.fork (leaf 0x1722a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x12e25449883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdd5b324a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3585b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc0d7a2f2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x6b056)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf7de825a)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023c4748b1)) (.fork (leaf 0x15e27c4888f) (leaf 0x141852))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x124818)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfe1dc39837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb7d68236)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc7c881)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea19431825) (leaf 0x12b8a6)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da394568a5)) (.fork (leaf 0x1762bc558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe35bf24e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f63bc758e3)) (.fork (leaf 0x20220430841) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc7d8830e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x19222424809)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xfe5f525e)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3646a855)) (.fork (leaf 0xd219c32829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1922a444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xcdd94242)) (leaf 0x3643c85d0b616628849032)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63ac6d8cb)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe75c7250)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3582f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdc5b124a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11d88a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5b036)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf5de4258)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21b43584d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x10213d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1161ef)) (.fork (leaf 0x10f18d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd55a3246)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x139842))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb5d64234)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2744a815) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3ac718ab)) (.fork (leaf 0x2022043f879) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc658523e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4781f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xfcdf225c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1962ac45883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1cc32855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb1d5c2b6)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xea5cd252)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x143856))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239464869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc2d7e23c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12e82c)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd8daa248)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da39462865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x20238460881)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf1ddc256)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe45c124e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14624c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc9d8c240)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c868))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xff5f73ec)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x13a2540e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d632c5586b)) (.fork (leaf 0x13224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xcb58f240)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61cc31853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1622b45288d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1288a0)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba16c2684b)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12581a)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e43a859) (leaf 0x125643484))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbc5712e0)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x12c8a8)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61b43582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2444688b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd2d9e33a)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21d432855) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb355f2bc)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc758db)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12a824)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762bc568ab) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdfdb836e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1101e9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xfb5ef25c)) (leaf 0x394368670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 21 4 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21c434867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844f899) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19623445883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcf597242)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da3ac728e3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e46c8b9)) (.fork (leaf 0x13e2744d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xe7dc838e)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xea1cc32863)) (.fork (leaf 0x1622a452889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x340580a012223846010) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdcdb2362)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc05792f0)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x6a054)) (.fork (leaf 0x13a2544681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf75e725a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee35c63897)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d452825) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2444788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd65a5348)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1dc39867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x11b806)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4d81b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x12b826)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61d439853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d62b45588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x20220438841) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc758730c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x15222414809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12f8ae)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd219c32849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19226444809) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcd593242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722844c889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe6dc6250)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23646b899)) (.fork (leaf 0xe21bc3584f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x15229c52889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdbdb035e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11d80a)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x5a034)) (.fork (leaf 0x1422744681d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf55e3258)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21b435865) (leaf 0x132834))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1121ef)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x102175) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb5563234)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x110a1f)) (.fork (leaf 0x17627c4d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c6585b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe0dba372)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11f88e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x14620c11803)) (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xfc5f13e0)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x131832))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xda19416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19626c45883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd159b244)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb155b2b4)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13e2744d81b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe9dcc252)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22c454889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a626c49883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdedb624c)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23a472869)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e88c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf95eb25a)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21b42682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xda19426845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e27c4780f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da394628a5)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb956b236)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2744d895) (leaf 0x148860))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xf15db256)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc31833) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689510))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe3dc037e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1de3ac6586b)) (.fork (leaf 0x18622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x120890)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xda1341680d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xff5f725e)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21a433865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19224444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x121812)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1da2b45288d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1101f7)) (.fork (leaf 0x1722644a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe65c5250)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b42682d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1101a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xdb5af24a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e434839) (leaf 0x126645274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbd5732e4)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x5602c)) (.fork (leaf 0x1422744a81d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf45e1258)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 19 4 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ac3182b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x15a2744888d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x123896)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb4561234)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17627c4d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xecdd2254)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021c436869) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62bc568ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe05b9370)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021f43a83d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xfbdf025c)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba35462855)) (.fork (leaf 0xf21a433829) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15623c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x122894)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf21d439855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc758e3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1298a2)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c440871)) (.fork (leaf 0x1d22a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13625449883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b3364)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc157b2f4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x72064)) (.fork (leaf 0x1ba2744681d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf85e925a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1da1b43584d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x20230440841)) (.fork (leaf 0x10f1a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e27c4788b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d2394628a5)) (.fork (leaf 0xee1cc33837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f478881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xf05d9256)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x114621440))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac718cb)) (.fork (leaf 0x12622c41803) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc8589310)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4781f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xfedf625e)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235462895)) (.fork (leaf 0x1d21a433865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14227c4e821) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x11e23445883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xce595242)) (leaf 0x1111b3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1b235c6a8d3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b22e44c889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe75c738c)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238440861)) (.fork (leaf 0x1722a453889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16228448889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdc5b1360)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1ec3983b) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbf57723a)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x6604c)) (.fork (leaf 0x17a2844e81d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12d82a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c63897)) (.fork (leaf 0xda1ac3284d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10613d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023c4778e9)) (.fork (leaf 0x11218d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd5da4246)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc39837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb6565234)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd219431845) (leaf 0xee5d53a8)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762b45588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63b4758cb)) (.fork (leaf 0x2022043e879) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc6d8623e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xfcdf23e2)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61bc3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ea1d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb255d2b8)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1b62744d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeadce252)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646a899)) (.fork (leaf 0xde19c2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdf5b736c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc357f23c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12e8ac)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b43282d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63dc79873)) (.fork (leaf 0x11018f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da39452865)) (.fork (leaf 0x106a0b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba56d236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x5)) (.fork (leaf 0x13a26c4681d) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf25dd256)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x115623444))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe45c1380)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d638c6586b)) (.fork (leaf 0x18624c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xca58d240)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xffdf825e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 18 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be4283c961129114164e6810303ad140e36c86df09e5140619f86230cda186a27fc2191466084a0c5c18b139113f63bc877f13c913ee4b08965062d13ce42184f289f30d9c1a684f785fa0bfc18744f589ce2084279c8470645033e4e684b700f60732066c0cd019e0c4a278c7e90fda0c42277c9cd03ae288c0e944ed80f627344be89d489cf274c40e82a91041139626d84df85ea0bc418744db853210da17dc2fb05f20c3a264c2e105ce0c4a263ce791d11109e2138cb8898b109c65b44c3884e32d2260c427196512fe2138cb087570eac5e644b987562f2a255c3ab179112a61d58bc689430eac5e2411382262efa24fc113177912460898bba891f044c5dc448d82262eda1e3c3c71741122e1e38b9e89130f1c5ce4487878e2e6a240c3c7173111ee0058b9088d30fa459f446787d22cf2232c3e91675115e1f48b38889b0f0c58e43d187a22c32224c3d116150f861f08afe87d70f8457e43b995de0fac1dc8ae0888b0fac56e443b92c215ac395443786be0d32219c6c1085b18a43494427995a00046574425974618c45d24187830e272220bc07100d5105645588ad062110464e386950a520ad2202c9a3120901264e782b700920afa1fbc9c70d26297c34843f1962a2c5c1f2c56d13950f362be89d4878f2e5419f8b9682272ecc5da81118222190408989cc822304444e443bf974628745d243ad979e2f4409dc13b028e271c33489c887572f041a48bc287272e0c5c08a1716b1030e0618b6c8017002c5be8b6d0752002c1f383e916fa0e4c5978b3f16a2002c1f483c316fa0e4c5bf8b6516ce2d645a68b3d07e22cb21d4cb4314262d121c9cb6d164a281c593400b87ee0eac1f48b4107ce2ccc1f28b2307a22c4c1e683a9075a0efc1e3839300163a1c7428aa28017002c558439387262afa1e3c3c715910efe1df8ad6875b0eb457343a987522bda1e6c3cd16090eae1f483e707860f441f08b5516ae2d1459f8b2f16622c9c58f8b0d15fe10141dc83ab15be2b8456d8acf03862b32202caef0be62baa1fbc3e907ce0f0c5b48b6b16b20fb45a88b3f16620fc658e8b1514062c5a1f6cb59168628345a243eb87d62b2c19a8acc87d70eac56743e9966a0d0459b43e787860f9459043c387ce0fa41e183b907562bc45798aeb15be2b8456d8acf03622b321f4c3e116010f9e1e88b0e87cb0f941f083cd16050f961e88b1087c32be40018afa87a32c1c19e8b08879b0ea41e18af487530eb41d48ae4875b0efc1d68ad4877f0f1c1df8ac6878f0f1c1e68e851d062a821e6c00b155d0f1e1c98abc87870ea41dc8ae287530eb41d48ad2875b0efc1d68ac4877f0efc1e18e831d022a7a1e1c00b15590efe1c98aba87730ea41d58ad087530eb41d48ac2875b0eb41dc8e811cfe2a721dcc00b15550eb61c98ab887570ea456083ab075a39f473d8a98875b002c55343ab87262ad21d4c3a9075639fc73e8a9a8757002c55443a9956e0e4e4e18ab2801726fc55240098012297400543878012296c00543858012296400543838012295c00543738012293c0054007801228dc0054005800a27d40034349800a27cc0034341800a27c40034003800a27bc0034001800227b4001433f800227ac001433d800227a400143358002279c0014323938a27044f04313938626fc4ef4311938227144ee430f937e270c4ed43099326002a181c98f00150b564c6800a858724cc00542af9262002a156c89b00150aae3ed800685531f54003429d8fa6001a145c7cf000d0a263e58006850f1ecc00142858f62000a141c7a500150a0632a800684ff1944003427d8c9e001a13dc64d000d09c6325800684bf163c003425d8b1a001a12dc58b000d09662c0800684af156c00142558aa2001a129c54f000d09462a68006849f152c003423b8a92001a118c547000d08be2a28006845b150c003422b8a3a000a0ecc51b0005072628c8002838b144c00141c38a22000a0d8c50f000506b6003850d00090616003850b000905b60038509000905a600385070009059e00385050009056600385030009055600184fd0001054e00184fb0001052600184f90001050600184f7000104f600484f5001504d600484f30015049600484f10015048e00484ef0015048600484ed0015047e2738008823b1324004411b898e002208cc4c50011045e2608008822b119400440fd870e002207dc28b000903d6144800481e70a1c00240e9850a0012073c2810009039613f800481c709ec00240e184be000206fc25d0001037612c80008193095c00440c784a60022062c1250009024e091800481230484002408f823e0012046c11d0009022e08d8004811304640024087822e0012042c1150009020e072800081030384000407f81be000203ec0dd000101a6049800480cf02440024065811e0012031c08d00090186045800480bf0224002405d810e001202dc08500090166041800480af01a4000405580ca0002029c0610001014602e8004809f016c002404980b20012021c057000900f60298004807701440024029809e0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1c3d446958d2a271a18bc31713a51dde00087b489d30e0c49b4387870e13a23b9c3410b211dae41189d28ecf20dc4ea4765907e27523b0c81f13a51d7600082608e9f20844e945538006154a3a6c33f01d50c5618a89d286330c644e9431f863e274a1c4c37307110c7618e89d28cbf0d2432f474b867a01aa15bc2b7139d1cf619a8026831b06344e442b5856a273a146c00505191cce1a4812688d70e0c2354189831227220bec17d138d05de0bb89c682e705cc4e3417982f2271a0bdc17b138d190e08889c50c85186e19f861a83a307444e641d383a627320e7c1cf139907560ea89cc857f0afc4e742bd857a273a15cc2b9139d1a4634889c68d171a2c4e346938d26271a346c68d138d1c461c389ac85bb0b744e842d385a627422aec83b13a913ae41a89d4891300244d944658e42272a1f0c33d0ab90ea600484ea806f00dc4e7409d891202745c58b810c1e2e0a04ec71108ca2db41d4846516da1c4404e83e116be2d1c22b865107e211241f58685088a2b644fc8ada87532d645ae83a907c102765a1809d16891cc66b9858f1ae905d64e5856b12c218c439040af82ea271a055c0af01560c3a397c7710ad6177a396c6e309e51cae60286c9180d0e661cc830e8e4f216442f89e48d0b1a14576446588ca2dd22a5c54b1c991c7e2a58e4a8e2311945bb43f187e22c62328c65116511c3e71384611c511c3622d844f13c51bfe68f82e91a411bee62b874918b11b964e587430c521ca2370cd73109235d236fc89313a91b5e26f836306a51b4e36a81af06461b4600283128d7f324c1218c908d7b31946338c5718b2312c51a8c428d771ccc4e642bb8576273a35bc10f08011ad64e782bf13ee0aea03fc07f00fa061a359c26f062d1aae27b84928d5309bc4e946a3939a07540e6840100ba174a34fc0b109b2086a0c7c18f13911a664ad895913c91a3e4b0896513a609bc1eb468986a2290c1a5466d93a20a441bf803e8bcf211442089e48b7309ac20583da8a3f09bc24e83d686b30d641bb835488f727342bd850e825f1164097842888cf19b433983108487090c3d089cc889b088410843ed844208441f4c1c1037e0c3a1c0c37f07020f9e2bd85f8878f0ca442489d285b30b644e843c38cfe1a0418843bf866a147a1d5c67b0cee0c42089c4090a59030e4e5895f0c4e1c82005c3bf0d120eac08983d117620f1c233844d00160f0c1f383e917222e045c98b4307da030c5a28b830b722c5a061cb1d1662030c5a28b830bce2c9a061cb3f165a2cf45a98b6501862de2226c44d169a11ec1c98b6088cf11ec1c9846716ca2dec0058b928d130eb45ed43bf97de2fb43448bdd077e2f7a344c3d1175a127c25c848b875a2f621e8c48b0d1211945bd83d108ce2d9a344cb8f08ca2dd45b68b8d170628645c0446587a22d8c5b083ed07c30ee45a443d1877211345a743b988ca1a2434783d107c21a141dc468f87e22c6a344c65116551a164e8868515d614ec574468593922bac0268ae88d07327c0038ca08ceb33640028cda8cd3274467382a719d119866d6855b1b5d197670e84431c3d196e73483871cd511a673880091ce5119e2268b5308d219441f38b2e889b119c32d83f10899196e3288b2c8cb327446668279199507360e689cc8caf272c4af86558c5e1c82329c105032a063a328cb25079a2c9a327c95f0dda253a326c5270d29192e4cb891b120d191e39389ca8c8b227c48c890a8c831654292851e8c7704441e68731039918de12c85938b26165418844139bfa104c6ff46358e3e272a2dfc9c90b7e09ec35c4447939e111c024463398ae31643ad89ca83af075c4e64625920e29fc487403f93a21324189803f0a31188645088a30621187634789c684b317f412c86198c120c8a30bc0b106fe0d3a07ac9cf057e01241ef83d701ea023c1894613816213741a7461186ce0da42f045f3806203022f6c1b30296137411f820e8bab04340e645d388161034189411d813e028c187411b800a047408d828c8b9f274c4108a8b104509662fe82590bf1173626482b88b8f20744e945c5923a09bc15b44438886273a2e0c0f70a5916fe35a89c889ff091409584fe83d3315c0f48c588b771b8437289e48a97391c724854b12c6274a2dbc6bd14c21aea2c7c855109e0c8a16bc2d713a116366058c208b1720fc53588388b1320944e945879c620e0c7194585945e08422c1c23d0a8116061a78a49069515fe333890a8afb350c6ac456f9b760dcc6de45659ca615922b6c73d13990e161c28e5c8acb0e1472d431b8636274a2adc89713a915662ff8a610c01155e2c9855c86370c6c51e831c8aab242c54b89088aa31a3c2a7c6c30d8e27922a6cdfd081e37fa2a5ce47094e39221c2ce57070a39622a4ca4d06a514fe401853e8a8f26744d945458bf229bc2fd45438e0e1c14188425784ae0c422a0c1b7041d14fe4008310832306444e4425b84b60a04191453d8bb629bc2ec425d84ba0c8a297c97712f62792296c3db147a0f72295c9d5107a2a4441b451d98ae077c62c44f589ea274a28dc8090e0e167c2ae451993a20b6c51f82d685b70b6c4e844cb870a132a28bc2450431145614a828f061d144e1eb83df011e102c18945119392043c22a8186851720d4145883a8a1f27344be87328a1b0cfc37c86230c35142e08783f88a13) (ReplayFast.packedGroup 6 0x8ec11685fa8a8308fc2a0488186c60d3243ec91512362792439ca730c3921c66f28df51c0d0f1e1e3831290db20643e083850f8a122c2b284b890d7101c4f144ff844213fa434c7450645219e08883f890c70a9414f83e886a30d44523834c90c330d4625485f8ac60f8212ec9d50af61574145825d0bfd2176314846488a3101c228840090b700041884859841e289c10a473b939a18f43a1873a90af180c53585fc90a315dc1f0444b889610a2425c21f0466085241dc7751075129e4ba84a713a520fe455841507860efa3dec1b70f7920f63b7883b8cc61db21ccc49d073105f64e38177143605f2335c66f0cd60c4241cc391071e0c3a41bc3cd0bf10ae615c8a3b0579111e02484471242271a391c62d0e4520d63b785698ce21db212fc9d30ad21c9412f874e905b129c24e894c8f7b029c3de447188e20e662538948872f0e5c1cc4239847209344f1412d84c61d72052c02b014a04b439e482581ee05ea411c76d036e1e4c4e64821837a06ec187481f939e00bc3e5481d82121d321d3c3a7074a0c3a40dc19503320c4a3e5c9cf04de110415b46b393a6129c4e984df06be1aca3dec23d044204ac10d4179938e00cc0cc81788f6f257444f89488f6b169c1f047b3914e22a4188427384e6273a3d8c2e9139d194670086508f5f37746f744c19b9e368c26047ad9af236323d5cd4d1ad11ea66a68d628f4f349469d47a599f6343a341ccfb1a2919a634186688f433174638479f98ba31da369c48d188d1afe6188c468ceb30c46264417882e308204fc09f17f919865f18bfc8cbb027c5fb465997c62fda25fc659097e1ef46e846598cc2377a25fc4bf09821edc6d244bf891e1ed46c7448f891e1ecc6bd448f891e1ec46b2448f891e1ebc6a7448f88921eb469e444988921afc6934449889219d468844498cb2112424784bf1985196632c8cfc8893197422487ab1911197632d87a918e5196e25087a718bd128624687a51891123624687a11865123620b879f1845105e1d684a118190eb604f848d17f10bee19e801305f6105a04fc481075a2f92013c00f001a0cd40228515004d01ae19e809f00e206d403546498d9e06ac36945579006157c19e86fd0aee155a2c3c9890c910ee61dc87ca87e30ee45b883f10cba2e22240c3b90902196c5b9454b8b0e152a3e1c7c30a951f1e2c387c690331f0c3e348179bf6383240acdf91c19204e6fd8e0a902337e4705480f9bae37aa406cdd71bd1202e6cc84c4901335c46c348079ade361a3f8cd711b091fa66b78d848fcb350c6ad47e39a3634c23edcd1d1a651f662558d06884f31f421347d798fe109a3eacc5518d11f4e6298c688fa3315463547cf985230f2005c00b18311f360058c168f972dc424043b98f960ee45a547cb968e2d7a234ce6108d112e672f8468893f3984732448b9cbe399204ec09d1801111604e8bfe801702740058c0287a311145f3409d8f96122c25c849f013a0f445d747cb888a2faa3e4c44517d111a67318468870b39541c2454b9c8a152a3e3ce430a951c7e720871e8f8b38fc38f45879c36161a3e1ce190b0d1a1670b86848f83385434246519c2619423dfce110ca119863de8dcc898b36ac26244c39b52130a2b7cda70ade19846da456f8ade370a3dec7b70f7a36843308db08f7b15bc6df47b79b161ed66bb87b39ac21ec66a587af9a721eb669186bf9a1a19d632c8cf88957332425544a9998e12a2248ccc5092119a6660848e8cb312fc3348675197e196466746758cea3372334c66919d5109e6478426890f323424344579916115a341cc87089112fe3d584bf0d06321435f8c948d071a0c65147ab98de1ea662d87a7988a1e9661787a1983e1e7e60484a197ea12361d68be089032e1c1f843ad8cba0eb4250848d174e2e1424043ad875a2f4a32ecb6f0cb72d1c5ad43eb95b60faa263cad907d511a626384690cb639ba234c4691ced131e263865d0cb639b232ec4691ce9161e2c38e2f0cba38922c3c5871c711a163428e2d0cba388a342c5871c6d19463288e2b0cba3882328c5871c69131626286611b7113162b78dc68987130c3308db6898715bc6e244c1898219846d944c18ade3702255c4ab0982196466b44c18cea3392255c66919e512a625484ab0cb23352255c67519c512a63348cf089231244254865919a512a633a8ce0892319a4677448f891e124432c8cd0892319d466f448f8cd233b2213c427091e1afc64e448f8d0632aa243c4c5090e1afc64d44878d0632a222bc4c308ae1afc64c44578d06329a224c4c108921afc64b44498d063292222c445095602745d58490888b0eb45eb43f187e212a4247848717510fc61d68bd487d7115c32883f108920fac22286848f2f22a431386f90c351aa64af896512c21aa41ef40eb867e0e4407880ea8c9b271c362864c8d1f257c34745d592fa27344bf85d48c830cd432045c1881a1702130c00104ca0e3c1304547867e04fc08580ea801300242a34791867a155a3c6c97d12fe142c4e6451b867a146a219c433138d1e265c1860f17011e062ee8a650bc51d5e1088a290429049e1a4840d020a065407b81268b2315a41a0875710be1642145c28b13a902561a080948d731ae44e4473b8e76273239bc73713991c9639289ca8e471c8c4e547298e52272a39cc73913991cd639a89cc8eff))) (q (ReplayFast.packedGroup 6 0x14744f14095819a025253ac3f901ce1002372c9cb0efa1b92539c923124a179a537c9cd12d209f412e47fb8ff61ffc1884a698ffe15e41f042f985f2299e131828f0eb9299601682b68d7b319c35e8c411895298e10b8a09041d298629283be883310644f146658cca1902524cc5713de3162318ca49099517364e7842f0b9903e607c8631138d297650c8de494b711640c3437b86f60e2252cc10d07f9295e2b3832294a711541fc431993a609b418c4a4f8e0628064be89528633274c18f8a010631292e3c986ba949321244ea45cd939e0a4c2e64a0592c211920e8c9cd03aa28140e84a478496061a522c97d1426273212bc1d9050e095a497c36305ee0d42377c5a910a1112e25e89d50ffa25320dcc6ef03722732215c9c90f1e24ba0d7c42b089506ae6028c07035606bc18946198c0e1862521c4fb04dd28fe4e7826f085e0ada0bbc0af011605da51ec9cf04d20afa068c0d101a6278a51cc0fb062528de4e3862f12321a32519c7951079013602689d09463090c11f85fe932700bc09b80ae84f309e44e8488189be2202436c4d90f6d06364e48105032a06323e1c9d312c2252a2c4c9d30b121d821e8c42517e627244e38bdf033a0f445fd8c0e898f131c436470f898e1f0a25fc9930e1e10941f58899097e37ba405c9931015130638789930981194626386508f7f131c3df4a27884a1c3c4c983eb113212fc6f9456f932615ba3e4c4250f9119a644c866889232264248465b884a0fac32d8c768953226425447d991321f62222c4250889288621283d0813f0fac212809e813b109404e46d3884a0fac36944a1884a0fac250444987d6109444c84491a7519761f584250cb9287e1f584250cb631c220bc42507d6105a1d6c42507d60eb2240c42507d612021c9c42507d60e4a246c42507d6123462647cf80161f3a40cc4c71031152e263854a8f8f131c3e34685898e1a123e0c4c70f81203e387880e901b1c3c40644c39326130a262c9931b36131250ec70f1ba528663878dd4942f16742d08414942704343a64a118ee227aa506c13f02860c3a505c10f03a9281e10b8a150431280e2ca867b077d27e60a5814d061d27de37a86ed139a08f44d68a15042d27d635e8c2b186927ce489891713c927c60b4853504b127a64e3864d0a4e1b144f449ef8eb21d5419149ed93660e244f149eb8f2a19e43b649e994ea1872445c8831115279e4e7802d0571278613c876493bf273c17380310579277627189a50ead276e14b829b061d2766381897d128d275e4e98363063527165c1860f1701270e5a1859b1689136e26e84da8f671ecc18887b9119d27060a289bf847a085a4dec9c70a4a1df434649bb9bfa23746ff49b9847e026410a49b787d610941d6858d082e1cac5f949b5913e268c4a849b385c60b944f149b1899209d416e48e191c22752291c5310a460efa4d7c9c9047a043c0c749ad8dda1bd44e681b9047a08624d5cd0b13a234b469789a18dfe344c4cdccf519fd26466948d2b0dfe33d43d2498f870a1f142b289908e6b1cd454186ba8ddf1bbc4e547cd8ede272a005c4250f9a266c5f88995131e002a4cdc445001526560ce8bdc8e1f37244578dca884b2e8c5d2870f084a272a387c0f9138d131e38789d087d726541f58529098d26564e389cf098e00e41f549939b3e0dc46ce49919cce11a24c7c3d1013915d62d4857507c1263604c813712e5262e09c898988a610a246fc72b17bd00ae09b802a91bb237c46e8322930f05140a38906904b065441244ff813213fa4c2c311075625fe2d68537077d118e2318455121d25e61b1835692eb16a42d6831092e70114015496d9346227c4a942318ffa259a015c02b0e79070e11882530bf506c60e181b10bf125a62ff822f0bf1259e4be88b492cb0f942b5831c92c7298c2ee49558c1618344f2494b93a609cc445c56b0b8d162653285888e47222c5318722927f15d43c8472393961d0c391488b93961d0c316864684cf099c3ae46399392011c4e4845f021e050c0c3461f86220eac31c861e85031194140872490bb272c3be885c8ebb09dc3ae437191160dc44e7488b9116274a12ac02f0e79094612a82510bb124f62bd85449277125424949378962278a49ac4b7092524ce03d806a913b01dc44e4897847a225a498c6c1064524be36186b8925b27544be857b09d524a614d8297119924866f88e02834b30140d28c06923b1cac5f98658920710f41f848fd90d6128c26543f1894a0e1a1dccd511ace35f21c9c3b907260fc2459c2211166272a47acd2911e733fc68948e9980a1b74603443b8c521df421d419d980a067460348e790fa187230fc4150c3d162e2c589d491cb12f425b88b487fb0ff451f840091c7271c31486dd0d25238642385710ab9236e6f08df090e721cc34848d9891612e246bcc050daa301a46acc2d186909f639c827d0d752346152829f061d23360d981b5061d025603c8094919708840958212919335246a848c7980a1b3c603486d9bda15344088df51c0e21b2435c40910d52316112821f13c5230e4be857b08f609f439c48b5929a2a5c4a547478e821d1a459c62f138d22a64e582270442191c31489c68c3f0c4430f861a8e8f1d1c4f248a79aaa22966b58d80913b01b43a5489b9b02365244cccbb04e632f244bc145041d029602380a4911b) (q (ReplayFast.packedGroup 6 0x2d1601c82b694cb0dbc5324b4186de2d023d0c7a10cd117364e7831300621732294c26f168900e62948039138d2d1624e83de968709bc15f4b4180620b0259fc26f07a92cf662b81e318b12cee053812b044226b259cc1e71856316461a8a7e966f08fc0588858966b1fac4ea4b3386fe026c1a74b3186fe026c1a94b2f86221fec3bb4a79900a1ff43f58a7906a52cb64e18b6d138a0eb2595c9c309012ca661b8c4b16052c9e4f88d1691172b044454b258de21bcc1884481938a1202591c90d151a242a50ac355142a0d4a1d3c3a70a8d2c861bb835d069d1e8e139826f0f4528d61ad8a34963f115c6308c74963b121423f8210963702441894a85950a251a58ac88316292c6607b840d07a91e8e3d189d2962f03c41eb4063862e018c18f4b158ad6209a589c9d30ad62c32588c10d01d5115e50c84568cd3286433444879432121a3ebca190fad109e50c8426889328642244b0f92fa1bb44a34b0d93a625842e34a85950a254205bc879016e0d32027c9cb0ad6013a585c23d041d28063fe8a009613013429b81868a0f1fcc2834b07934e1ff44a34b058b2e23563b8876c8c4f228c313441d98ca1af437d88d48837106c20e83129163110c45888af07ad28264f789ca9383270450488968dc730143718c069607318c61586be81f303e44e54a5794ae274a580c00506452bfe498862f07ed2bf64d381d38dea28ca043c9cd047e074c04381cc811f023c1ef4a5794ae13d2557c9d310862aba529c10f14a527f600b801109ed0b764e882dd13fa0b6257dc6f90dfa0c42169c9d108be012c169441f88c2107c4864af988be142a57bc805128d2bd6253849d129d286664187851901027650c809d145a2fea04ec09d182528b66028c0717e628b45f84af39396257c232446d93961bd44b0856b01f21dc4232431d894e11b44a740e581c6039418e4af181f603a418e4aef938e1dbc51b450b896e142a576c9d100960dfc1694aeb8336065c4f14a8f8ac20f8253ec9d509d62a3c3b3487590ea036c1a6490f921e29f44824ac5939e0d7c1378048809f272c4b0877d0df22b1201dc03b009e0622574c3e907361d32573cbdf0cc2271c6078c11033a2fc432c4ae5814e08842c2c58504252b8e3a78369139d2b861bf88d10b0128761488a1c95bf090c11e87388ad326943c985970ad12b0e4d283c30f262aee2cb876c9573271c360862b0d25201640289d4955f1eec2c44a0f82a6283a29cc53905a528d61b289e2943b0d7c1aa43a387420e8c4c14a0f88ce1902407c7dd0fbe150a3eac211141e085a3e8c7d50fa2315c62c8c4f188628d462045ab8fbe241a2d3c5a70b561052406cb6d13860e4a262c4c5101d1246262880c88af115c2484445888a304a50cc09d1829203e50c880e8adf28646f344ab8ade35e46c944a9895222642558d08942312a468249f18952340a2b7c56f1439130e6cb84c2930702cc557482393aa260c25e89cc88c311844e847858f0a272a3d9c95d0f651bde37b86710ede208a310c6211575217e00a8ab882ab055442f4095804202524b9c5971421097e12f89ca8d67258435946ef8fce158c3774267853e0bc4133439d8fd60e72004c925001121b6271886c889712dc22548b392fa273425e8a0a904b20944e342278442089c45986929207059c4f84097812e25ca461c221044e22cc34647238e46272a3ffc8c313991ef626c87bc8f6b1bcc2b187b48d6f12dc35b42fb801a0bea150c2a115850be61d282f88ccb14dc33244198ffe1bba209cdfd1bfe104c20c402b814600aa1b6c36d12050ae615c89ce8cc31f24330451b8ac215e428d4add8f72209a56dc9cf15a21f82552caa513991cd639a89cc95b308fc4e64ad78dfa1be456ac7df0fba0c42569cab513992b4621e843913c52b3e4b0894c959b25f44a64acb8dea2522564c0a90e952b1e4be84ee958b188c2324657939615ac3be865695870e843ae4ac19b2a130a284c8ad0a112afe0a18abd808e1cf255dc311075618fc374862695730e9c3ae4ab7913e25744a84ab58fd62584559c6ed12cd2ac64ea87eb12fa1572550c7eb15412abe05a830e955b14a415b4aab86fa134c1aa4aa9938e149451b46278c4e186a0ebc9cd047a04240eb4a038a6e280a553c9b3057d1e462b08790954b08fc277496f92de1c42551c90313c621ac21c83de954310541ce4935836e24d21cec9610dda28021cdc39b073a0c3a153c9cb054e119254fc37f06ad2a76059874a8c6f0c44121823f047a272429b83ab0b7e18da405c0a9015a0c3a177c80b10190bb617682ef13c52a261d684170b1a06745f8453b9512275437089d2809b013429d89c8953735f454cca1d1b2215ba52fc5df14be1782498c6c512612a2e3c9876c8fc3273c3f082bf13662742396cc05180e23a43964a899ae60cbc6ba496b92d61c4244dcd6b1136130a177cd1f05de3482176cd211a3e0bb44e842ef85de27423d6c7ad0981296e4e4814514b52a1e441887a94f30d7c4e947378e7229e439b44a7894e272a534c40d020e0ff22cfc59f0abe1bac5344a83826604dc187485f89e2217a153ca830c69036e15389d081af21ac06b80db0ba503ce07983129503273462086fb14ff312c630488b8f8221c650c88708ca7194c4e4417f833205fa3d1c961111500263d1800894f707841894a7783d2) (ReplayFast.packedGroup 6 0xe6e17f839a9743073402e81d48a930da42a48b88873713dc1cd8ba0982b31843cf4c1385e62fb25facbf51651303e6ae8d6694d70d24279416982d229aa606c2f3086d209e44389e48cb715ac4b887b9104e1d841798b8a88af196c22b469f836e08fc34f47919aa635746b3477386c6137c1a847518ae21dca301c5770f21096630c860304b118ce62b8c590c661d422c6c58d0ce9302e148861687db0bfc17e8a8307d9302611f81b710b1300e6158a1e943b0bcc50e4bff89b22ffa600ce03098f1f043df84c696eb220c2cc8b7497ff06dc59b48a7853a229c56043d187a21daa573cae70ed52dfe6958b7e97fb10545f54bf98ba60ff25c0ca5d17012fde457838d17d516d62da8ad497eb2f9c6304bef86d20d7c5894bed86be0d4a5dbc9db04a92ce630c85930bc123d647a8bb6943716340028b39035502b61ef8a1b07b1009e0568026845310fc24c836b04520e1a5aac12916a92fae4d28aca97d3138c26c894912c12f9e37d8c4290b7216c4c14be5950608425c2cc5718b2078e0f18b84974304a45d045db9886318458185db1491079e62b8c591492079c0f186d097c7315c62c81e703c61322406c56f1be91e9e67b89cf13a2342c37f87a68bb7235c2c6423b8476176a27fc80d165613fc5ac4be197be271c4e48bf3033a2f125edc0a708992f666898bc88aab110c2aa4097901a2cac04b8b5881b3036406b4bd7854a26324c9c9c70882264a247cd811aa22b046b384c51536123a5eacc79090d2f4e4e78035173903ce02880f297a3303c3b54a9392122a4c4824bcf82662c4251ec2e114791f1605a87c4979b19246034bcb8c4215d62b18574835306a44d94bc99a522dfa5e3c9610dfa25225e2c6590b191f164e782950f891bae6a88d668aeb1bac2ba4bc385c20a325e0c58d186d22e645e88b90b8d2efe2c686be8e3f1efc2b2c71f0ac92ef66808d129777359c5dccd29176f2dfc6a8493f927e2dfa5dacc05180e06ac1a086ce9327264c4e34bb392ba254a5d8cc7508ad2ebe18984c905192eb62c68c3718952eae4e7803305ce0aea5d4cb5916da271436948dd8f822372283cafb0a0d27ee4fd89ce974f273c1488a3513660af2553c9cf05222a9a5d2c8f516fd27ee15f89fb0579106e6fe841b1bfd2e8e22989d0974306ec5aa473d805a1cf23dac5770f692e7e37f8cf48f4f1e943d34b9d939e0d9c15b4b9b9346141a565c96115952e661a7858115c519564e589710ca92b6662b8b5b18b117660dc86ed15b2083a129c2530bb1097e4e5877d10ba097c19141d3934a074a473c9c70a9e239a5cbc5270c121e022b4c7030ad102e605c82b6972b271c333891915712dc61ef83db094e2dc23a8c75113c91c064e386c10c521a522bcc7010af12e4e1218a62972318bc1534541816215025c7c9c70d8a149c30e499197e226444e4423b8476177a1bcc37906b60d3a5c6cb890b022c4a061c9cb0ad6030a47acd0b13a2273c67b86ff11e92e2e1b888830699189e33b863f0c4d2a3e44185da8af315e454749918cba26425c4c37111060d3a5c3c68511b92e165ad8312898f152c38f84c69323163446f8424927f342c4e88d011a2626422b0c561127d2e0e5578a568dab1ee42e346cf8d9e1b5419144bd897a12dc4a84a6b8c32240c29a860394d6180a5bacad516bf224c43d4b5198ae31825a5cb4b0bc208b412786b8969708bc12986b8951323fc480894894332dd42ef49c385920d3a49dcb4b06a90876257893a842f0874119821691b325c439148998dd624fa3f7c21d046a084a3e2c9cf005e1cf416682ba898f0e142b288d8822b1f142b240fd939e03f451a82be81fb045451a89e301fa0d52260c4950932278a247cb5f0ade131a212cb5113862a221f5c7ef13862d4450c84c111320fac212848f1b1926de5a889c3136d2e065af84c6897f1fbc4e18b51143212fa513c7ef16a2270c50c8a268f4f1fbc3d3465b93862d4432d47e58fde1f922bec7ef0af9027e4e1809e8da7270c5a886d28943270c5a884a08cbb270c32e4a1f93862d4450f441793862d4420b43ad93860eb21c9c9c3072516365a8858c891b2d444e1848c8f9f2d443e7400b96a2002c6148c3e870b2d7c1c2456596be15925bfc7ef1a7d2df65a88c268ed72d44612429d8fde3502128c25109e60c8c14e876a96f70a0427a4b7986620ada5abc4e716ad096e273825a96ef0dfc058834a954f28d455348698e8621a2013c02f004d2dd61b882b696e703c43a64b7181f2119207fc0ff0e99263e055834a8edb26a42d2876c88932d443f789c31a16112246ecb5f0f8e263a20dc41b06822372003c00713c52dbe48c8671120d1016230845508092dae5a889c30cba16344ca84168f3f1e7c22b4b698886241a5b3c95f15950ad652082b481f703ec062831296cb1e4c37388348203132415c40ed820203b43a64b63939e110415a4b618fe62b3a5afce4f104639423f7cd3516be34d44ea87ef1a6d2d7e4e982f71a6d1af662886bc96bb044441183fc96b71d240f389cc84b71c6439785db0476096a098c67d026227225abc46504b61c925aac0f110392d4e4e987e711061d3a5a8cc1b037230724fac9cd1886313c4fa4b4f814e0d9c1a64481938620345a68b5909012d361b38b3096970b2415f4b4989c613644a8488b9b02222a5a3ca5d1be9)))) (q (q (ReplayFast.packedGroup 6 0xd7c51f443f9306233458543f1887e0fc25bec4d109a6278a529c2f315ed22e611f88cd10b1196e6f6865a8cdb10d44c545118862262a00dc019003600743364459854626945be89cb08b222bc56587eb13a911664e58ba3134a2d945be89cb134a2e8c45c8a6510461bd4519814508b2273411e810f14a6144413b8041008e23343514bbb8ba609d42014ba396fa272c4d289d50fd6169c565483b8f2a20ea5afc7e716bd2e365c683d9011602140c9408f811e0f5a5c6c0930112064a5bec39508b213540a28429085e273a5bdc28b10d1232e27b88ca96a316bc5b24b4b929225440dc88b2960b13b40e64b0384ee1e324b5c57d0fd1247e48f896a92d30b9435a42df84ea0b8416f425d92d2097257ec27507f52ba6575818e959f206c0c94acd91d21b8c1914abb8ede18bc3494aa78af6273210dc8c5043529c63008a710bf52a063ba8aba94ff1c0c5664a6d828a137421440e983420c4a071c0e901c50b5e02082d681c7038c1fd4a658dea2b3a0cfc19f13c5286e54c8bbb1af9283e2ad837f14dd282e0ed89b2924337b42a689209403242c1c4c99517a1034e069838893e704140c949db93522b5443d49c386fa0d3a4dfc19f0e65263e29183109303013402585f892db273425b810f039925164e684b71415250e53f8bb0923b10d4097490b8cc22f4448e876a91bb09e427548d3820a10341fe48cb86fe263a13ec24304f922e63f589d4897330ac61a84b91395229e63084868c5b297468b862c8f8b2cac3e248918af61ce243acd2d05391f963d086fb13951b4e4e586d30df61e823eac0a711951f163308bd08f3b1e142b5846486bb0d74435473b867e260a38ac57b0ab912264e88d0b0dfe2f62234c89113021e74244429f853e1f921c2c38508d11b363b8876c837706ec58846cb8f3e2f9c22b416982ce05a2344cd7d0985026e04d8a9e8c6f284468b462d9a5a229a301cd7f098515b64e6863d0e8615b2055c0ab153d045e5d18116897319d45fa448b891612e22edc5db16a115b62b68a6d0e75173e5408bb087db1b2c36689e4859b0fb43cf8cfe82630a4454f4117822e029c4e384d9139e045c1b38131059a26a44e889cf0522270a2dfc3930cb10b3608b89c709b20b344e8450f9a5a2612168cd5d0f51045e4e889cf022e06fc0e089db036e27344e589d509b2271c22f89c90a1e0e343cd87e507d22a0c4c182d104a9143e4e781bf0382276c4e3838d004e1c5208bc11713a10da617e82ff13062f92140c07b0e95045e09889a5138e13643e2862d139e0a4409889d5071a1f944a28117139e0a443f2845f13921e6c14080b313062a0c588857b0a1e04443a680f08503117c4e4879b139e0a4460685bf1395045e4e681170166260c5418b10822f273425b89450c0626744ae894308be27244e78291089e116c230885906d230341218233155e272c2b58a650b9e1ee4420884507560a043c2877b042227cc0998137121613dc35588750d1228d42ad81170c6e1f541fe4281939615ac4ae80c316f60a042c981688fab04443cb47c58262268a316c131134a273c26c837f0f8a287414889c7166e02c431689cd06d204cc3ea8785139625c42b585c7054e23023e2c1311345123e09589be87db345c696829d0fd2123a166c0a7139e0d9c14889fb05920b341ab802b07d9125e27b8356826304c44e8845f1392272c37a89728263275444f89cb073a13644e681b7138e155c4e789d10522117c1c687e51392125c09883ab0cee1ee45ba8a6513062c4224bc9d5113e272c1ce89cd036e271c24b81331621125e44f8461121a271c4e589d1139e11043e2829109b227541ce89cd036e116c227838d0fca12dc2b586ab13060da442c8233092e22e22a2c6e716090b461688545143a16fa247cd13130a2f246b5848e837b33d40de48179ada36020dec68316fe342c3d240cf837a273412580ce8bb7310c4e685db14362c0a2cec16d02b2295a2bcc59d0af1203e5e68c048d9f25f44b6465f980a1b3c603465b8ade37d42a68e07102e23722dfc97108c215ac1b485c70f7227243138899075618842c98537169616fc5c1462d89b2009c1bf84f70d110da64e78369141e2e2224dc9a3101e280224bc49b092e2a9a2a2c627099a2dd44cf89990af616644498545120617fc29b860b1796196c42185e709e621a4366863d11a618b432f46b98a6a1ae24e1c9c313f529964e7829117de2e34507c2c913f51f9617e875c8e2b06fc1f484f70eb91126615844884b7274c38a825a8a93220c2a447d7802e004c57443a7837e004c1d345698eea15a2254c7d70951109e21384a88fb31f5c3ec449f884e1f621c2c385093d122e1c2848a853b0a743f249f7853a355a4c2c29d1aa911162228b7c813b02745be448798f6121a3b5cc110ed5097e273825e84a309444e9496f95aa261230fcafb0c3d176637a85d890bf29944e740b789c602da3fac5af15f91e0e0a08a0e82ab05040aa40958022217a00fc01f01291ba60dc89f688e322bc23845758f0625ba266c7f50ae908a626682288c4f1ba431348998abe226220fc443083d099e1c7826681f701a407d47c5826e1f12013c137004d19a66018668911735ac445489b9aba226a60cc2f306c60d42525c9cd0af6292a4b5c88912d5287e50f8668982f0a441b38b4d149a2cca4b7c88912dd) (q (ReplayFast.packedGroup 6 0x27541a28557091a25145ad81df139e287c220826508ba03f225cc607108e1d4222bc9cb02ea27544e6897d139a1b9c3b88209040a1ed4525811116e6260c000848c82eb05d41e389ca82eb02d44e48175138e15a20bac9cf138e272c3ba84570dea05d21a2c5b113521f9c1a2445793a20b341048205139a20744c184f704ca1d72198c42518561afc595890b0972272c3cf845715b2292400280e8859b0b341e389ca859b07f41028209059a271c2b489d113922734087845f007a272c4b086f516d627543f588e4859b273c16689d482ff00cc0bf42cd859a25844e542cd8fd61104053846d134a30840588b6d1b120834104820503fa29fc4e68c431426260c1328cf713a2342c37f8bab0a22098413b82671c1e0cc46a389fb17c60b341e389ca859b1fac5ac8b2b0f92271404f8b3f1c7627243ac845f16521e341668a651859308e2928039015d30862d887f3134e27541a2c88311260d1443d4c05896e2dae4e6810f0d4503fe07780fe877f1f7c1df475997e627245ac89c516d519266038c0518ae316456c87590c9127fe56c89fe983f22b44a44ba384d20af25c9c38d10d60f724ffc6fb149227340018b3d0625249e3f5892f13a513fe5d18b930e69073e04e844514421f245f884ff17b9028e051802d124d06464e4818f13fe064202dc05b00ca073a01dc9c908ba043c01d4a8b8e062a2a249c3e90925270e14889c28a0f1f743ef8506983b19c4333813b161627221c3c225070d15fe22084430afe271a5ecc13715c929b644f8a6c90e7271c333893110e51c9639880030619047e4e589610ad61c9208cc0c70232047c4f14bcb8e4604141894a6d92be0a9203ac06f00ea1d2a056c5c10159253e14c8a6c8ed30a645a742cd87261f2404e8c39013e2cfc20e848713e21f3c3e984a90fc635744ea8bf30ca62dac18686bf059911be253846f129d1d8e3b4876305492a9e25b838d14d126c64d88312844f2464113444d9506113222cc4590b3a271a2fcc243047a2a9c2fc46dd8c521b7434a4bc595320b446bf49c1919a27020d8c57b0361193e44f864e976725f43f5889f17652e461c680ad8626174c05646bb8222043c35d4b81938e19ac346423b93a6169444187710ad608ec3974b758496012c0c94b57939e0a645624a3f939e0a6451f4b458bc626de01c89ce92772cac49d4425936e10944e3490f88c2114c4874ac395c609cc15b415993a605640b684f30fd61d82548c59911261562526c9cf05262d12515c7850ee20842222c445180a02745108bdf17ba28ac603425b8e36096a365c6cb1395115e20b845692931f9c5ba448d8e062b0a20bc4170919249e0088b90923f273408381d1018a0ff248ec41717950da652683688d9f1ff436743c78dea0f1a41dcbd9138d1fb62cb883a8b3b0a4c48e45458f2615120c2c1850b391f5e00787d68e6f118449342a5929e2a444a4428f8e6e2732130c28f04c1029615280a48f0f1e1c48f429f874a0a7a2bcc7ed0af11ed63f687b4874f003c1d3430d861a35ca59fcbc51401242e4858ae69637273c1af881e8033007400c80e8912f272409589ae90df090c3c981cc8e23129c4b0868f13a6294459f45b39bb62e022bbc8cd112d136e4e78033163508ee11d8b56868b15dc2d989d1139e0d1406d84db0eba098c4e9856b139515de4e889cf068a036c2bb8ad5067e260c132875c8b67157c4e545778b6615dc4ea45b390de16cc1f087dd0fbe1c4260dc4c31afa35fc3708d490f5130462538316981b036c1a289cf13a209844c1833f15aa27542ab89ca95e7272c3178afb0efa2bca5c3c3b707662ab258dc2e7057126461a487308c5718ac1fb497388c2243249dc99110a51c8e0c7803d16351c4657d89ca89b7260c19f8ad488531e1c38843df8f0a1dd410a412d825a273a1e3c9a512e50e5e7018e3b170d01862018a2307fd01660308059039d02b613680ac861b35d429d83c6825b20143fe87eb13a6383c14c84dd09b602d4059839706be2854137842f16862744162893b025a27e4214430b938e1dd4556868c8317272c376895f0e450366020818a81af0c2c18683de81ab035c06c80d50ba528de4e3877d146d2bc626e8af08a230e2c26e82a30a212bc61518b7681cb2bc407283fe9807274c1b18071062d2b261f28ac8807b063c01e818697eb03340f080d0944b28940c44b3186c62cc25b7c89f16dd28065008ae681e7018c079831e9687273c2178b428cb738ec32d426184ee09825f7c27515f12f9e6b6880905de204440c8385022a1f047038df514ba2b046078d8297cb1e042f185dd07ca0dc418b4bc597a21cac573485397e227244e38bdd0e562f12426c84d10a6279252cc4b714b12f663be8700979b029c60c4bbb8dc235223d7cbbb062519463d78650979712345d84a059afe2a623e6c3e50f9a119216eca051395077618984c904ea0b7207ac06301e9007e00f81dd03ca278a5d1c9cd0f261cd228ac30f0a2a2e465068abc95d327240958ae894031f244e48bf317f6280220ecc3513ea314420e4a7593961df45c845df8ad6220c2ef434b8b360d2a246cb2b0f922fec5e88c37091a2fd44e54a1f9392063c53a881a8e2b2464483462d9c0e27c43168df48d97128436541ab9886287a0d2c9d511261c52074cc05180e06ac4e3872b139206940744a3f939e) (ReplayFast.packedGroup 6 0x1e0e193832115d51d8e4668b11061d150e4be8543128d17864b185e081cf27244e6845501cd1d763c2876f04291d6e1bf80b105e60d5a270c48b09c20e12289c26f085e0e2c047851309922d023acc1ad14111d4e4e4804b14b51d4615186168e9711044e9826f162e0d7c58d84df01e90a0646682808e6b1fac5324703938e24641fb46d1944a061a365cd0b13a2159c3f18b9f13e11ade4a489d48aa714d42a9469997b222e234bc97d11211a46411897d16091a3e1b3829116650b4e4e8837f05a51a1e33d87df12fd196609c85848c8f27245f8872b08c9040e4e4812b020511d64118475128d0f3e5068b0a87930f241e78b9c87732a645d283b88457071411586908bfb0dc41a845ef92761afa2f4cb25107917964c8830c81cf272435b850b01ce01720bdc17b1ae5176e13a840b00c116c66218c4a8acf1f6c6858d168abf2cac32c455d821e0b5a296c9c9021e291a28fc5db176112e63f38a8688cb2fec5e8445d8fbe1e0a22bcb350979008e26b8af105fa232a010c0710e9500760108023003a12745c84421871a24d21b5c139016217644e5435d846609044f141b186d60d72079c29301e5054e0a9879b12de224c0d844198d8a154a1f3c79b0af61cd21edcc4f18c90e6e3cd83e6873326945b743458ad617920cac5fd0c020f344374103820606540c84199808206640c9405d939a043c01e894512da01745e5431d939a043c4b681cd1046251a0d1cd5d1a16284468b87db135615f44c28d6b10120bbc4088d81158229746fa8e070f82152c24585650f7e380c6f88de1153235f40d18d66800f35cc6ba8325000e2132169c9d104ee0b4a16bc2d713910c2e2bd889305150c264e4804b0607272408582d788be061a166c6e111910ac626f8a66847722bc2108b68841b2744264845f05ae26c2104c4c904ea0b62102c567097107f61708ba2834733fc0d141f38c5e1a5a0ebcc2b0d95068e2448d5082fb2cf4392417b909a35d2002c0b3000a02d441c41578ce22a02084c9cb13a61fcc4b0823a81fb2cf43688a4881f725644bb88b4800b273c002829113a103ce2178988818b068c4f140b9888610bc48640af80860af2002c00513a1022e45684150a7e214203fc039139601262ab84148073129c24e82a4804b273c1b780350f9500164e5800501fa274c104820503fa16c41e38771139200944e7826f014e0d7c04586710ad2273405780fd13a6273c1af8209139209bc3b889a5040a07f42af804916aa207408480f90d1a26f41858039082a107c1dd82b900fa01fa057cb4501260b3415c408b81fa0f1c4e48205138e0e6c024407d858e0ffa024c41913a5009622183c713921dc437a800501fa274c104820503fa16c44e7826f0172024c1f2855f08ae012407c8085099201f401284a70c8e2d6c1af82b70072055c18e8569138d009607e89d3139e09bc1af8443078e272410282b7062a00940ab806900be271c2b481d7011501f60248209078e07f40c8807d0b6200143b8844301fa274c4e7826f08ae021426480f90172024c2af83e503e6272437a8205015e0f1c4e48569021e2732057c17d004a00e4158808b094e191c5ad831d091a00044c1408b93a6137c18b408993a6128c1958314810b022c0428190809303f44e989cf04de110c1e389c9041207f40f98049104a022448c83da8093273c221868f0b6200143b880fd13a609bc22b80b90dea2694104820503fa07cc264804913a609bc221849d0a3e22c448c80af02f6264c15880f3100a13dc4ea8a4512a501261a2804916b622fc32340498886273c13783d70a5a1a3c1e389c90ee21bd44d280c5041a0dc415b8049168a03ec2af8965100a20b41cc88231156117c2468b6a841b273c10685dd09920c0c18443458b6200143b8844301fa274c4e7826f08ae02e4049855f134a08240f9845d088607cc07e89d3078e272437a89a5041208140fe84650072308c05784150ad22bd4411834488cb110c34783c713921dc437a89a5041208140fe85b1063a2a2c476876313a911761eb88b112322d9c057817b100a0ac40794457857e0dc41064093968a2862044c0930112064218ec9a5139a0d14411831d11d6105441f845f021e2c221a2c9cd021e0752184cb5b0c8d02e64e7836f01710c0e01c8687015d08364e782bb00721ad42ee4005934a08241028457138e15a44e6845d0fda2724381834508ae271c48a860b0c1a19c44d2820501fa274c221845d15021e644e58699123627943f689c90bde17a44e7826f0ad227343ba820901f2119432383030eb61d4c184861906be0834562800501fe075c189805f0aba20144b24703903a03f4106445d8dea272a06cc9c90332036222bc457078e272a22bc0fd13a608144e4839b0833099c4c1439b81e2151a1a2c34501fa274c104820513aa0e6c1338982873703c45b98a45022204344e6870314950d161a286f513950d1607e89d3139e09bc4e38569139a1dd44d28209040a07f42d889eb13920d1401c835f155a0b3415e4345934a271c3ba85b10ce215a44f589c9139a03f410482050d1a03e440e820c859b099c22f810f1306061c50982c707760ffa106c9d304ce260a0efc55f083105d64228b5281fb0b341068209040a07f40ba80b508ae272c3b883c70dea27241cd8b55043a260c000811f096e043c49a84510932))) (q (q (ReplayFast.packedGroup 6 0x183e4e782e10c1d0aee4e789b3057525fe293853c92cb011406548df9782237c3ac42d393a2005c00a88d105a5258e13589fa8ed70a444e746618cc22f443b58a2d0abd083e0588245041d1b4636889c8896b30ac4e58b1f0eda1bec6218bbe895f12bc25a89b292770b14030492b899200c601882b8924f18e4187491196da271432e490b97a226541c948ff977e265435f4753939209143a948ed9576271a393c7271261232e3ad89f49163157c5df4899939615ac4b88a7489970784265485384d62f0a1eec3dd14760f62294c529011e28e21c9c39317a21dac51685be90a3025c5fd876b0c8e2f7c2df47c5938e2f7439587c4909b1d645e08bdf0e5621445ee43d18cea1d6c3e8870b07a120f633a875b0fa227d41e842118422272a04fc097013d1fe669789848fe734bc4fb429d9a5e0a723e9cd2d13ed159e50885668f93284468c479f93e2159a3bac9f11a31121e63184868edb318c5d84445888a30e23b1c4451875002e222800a813b027461c475b813a30ea33ac09d0015109621286748d7f109435f4759884a30da330cb2b0cc1144e59587c887270e4c33044178526144a02ec05d1391075e20b81d68e9726c44e8425b8e32096a39bc74b139d190e541876285030034140458789b21d6a158c01705610abe54688b081cf039c4e6427b8d360abc13d87370c86161c49544eb89d62752384c29110990dae26e836a86170c2c4ea45f9947a273a283ca8d0a0d15fe3fe8926852b09142fc40a3852a028a16ec42f0afd04a609482dc8ac31fe42b044299236266444284288cb3059c3ac4613926207ca2dcc9a50b4e2a2a28bccf7005512065fd80fd17a1109e110865883a7169c0e943d197aa109a1e1c9cd05e20bd426f8839119a043435141df915e227c2dc40998532184a04bc3930f9100ae4e589d103be145c0158a21013a1c2404b8517078d025e04b890b07a20e4c5b6868f041615a429689cc812f025c61d87d90d7a27d461b876d134a1bd41488481100a02642a2889907851db65f08671134a15121e1c8ab07851c26510809d182e2db41c9890b012e30ec3ec8c2b0839077e28b802b1442027400589cb185630e43e887d9083a1c243fa8bf317f62f4438580fd0d6e077c632470b939a310437d83da8e130f1c1e8470780e6030207ecad900321b8c07e46b793522d4234fc7450409183e13586b48a2f00ac510809d18da145c24f402b93a20a44015451780161f446158c3885b70f343078a9083bf310c6274097801630ec3e8402b80561f2404e800b03be025c0158a01078e272a0efcc3b0fa21f64615841c839f14fc4ec4099934a2bdc4be89d4812f00ac3e4809d001631b424f87d1185630e2015c09701320e4c04b802b13522f7c33889d10d6e2db45ee82211396151434f89cc8133073c6368707093d025e015859913a21adc1c98b6d01322f741108bdf13960b6c333809703a631b424f8707088a2fc44d689d503be21bc41e42db98561f3c4e8839316da2f745ef8bf3088a30e43e8849f18da15a444889cc805727441c98b6d17ba2f7c0158bf3088a002c6158c390fa2127c636856911222732015c9d107262db42408c170d6e2f7411089cb13a20dfc04c802b078e31b424f8707088a2fc4025851718561f3c16d86fb0fa6310446682f10cc6275216dc9cd188623343e980df17c60b6a383c00b11da1f4235bcbdd005604ac5f8844500161c1c5ee812b139204cc5ef813b07262db404c87950eea082c1b38a9f0d1e137c3b689a913a61c2c38486b68e0f31b424f87d1185630e2331cab513a5025e29b87df0c8100ae14a802b14421f245ee8137012d00ae00682950f3e028c5f887d90e0e2fec0158137012e2cfc61d8c2b083900ae00682950f3e127c05189c918da1f64015870706ce271c42986470cc60e4c61d841d13ea2db4616854509c6302a3cfc70700160a5400687d118761fcc46582950fe61c1c00587d11876004400680a50c8e2a0c3cf48cb938e028c32347f38022003451087c917ba2a0c04b4707813a111451087f317e100ae14a88cb11fe232c3e4809d00160a54429800d18da028c015802713922fc40268bfb0b5e2cfc61d87d10fb227d438389d491ff127c3e4809d001600343e88c3b15ce028c32348ed985630e2465c29511960e4c4c68b6c9197166414a800d138e2f74510809d119602740058295001a1f4461d80a30c8d232e24f87d918da26a40518647187610744fa8b651859214e3e4809d001600345ee890b18761f443ec86bd0146214c61b48c98716176a3cecad5122112863f589d484231e7410842dd821603aa126c9cb0ad60b720d5c4a1035500ee06a89c9139a0934087803b00b6174a3f2c29118251dfe4e789d304de0bcc07a41ab8fca06aa328c4d9179911fe1a9847f069d11f623e84830699159632885648ef31de43bf406f80de01dc17a81b515390ea625d83a8917f2bec37748b191fe141a073c9c9047a06dc0a280e69123272422f810f0a5a092c0258a2489d715ec44984ea87cf0f9c4e6486f882a2e6a428c19d139110de009800d09be10da3d2cb7f1a161e92426c367013520fe22d83a8907b00944e9452d9392012c22f852c8fe702945ee47db93a61fac3e145e18bc208b4300447b939a1e6c31f847a8f7f09dc57c470791260e6a2b0c7070ac11e7e4e3809715cd) (ReplayFast.packedGroup 6 0x275437386ce87a7029c4ea86b113a6274426c8c18874b0e943df43c98882287a0fec9b11791026e4ea86b109b2227c22c83d31352275404d86b103fa12dc4b889d1138e19c45778037123218bc2d5876b0e2a1f7460681b70de62afc188833f071a0f2435543d393a2275435889c70ce207f44e7829106ce2bbc01b83d3014e0d3a1e9c45f071a0ae4162850a83fb271c4e686b7138e19c405389d115de00dc4ea86b103fa0bfc17e876b157e2834187810b0fae0f4c1e58b9c83fb029c1a88367139d026e4ea86b113a613644ea84590d620bcc1b189d1138e19c457780371232178c4e689a50c7616d40db889f0ed61c542d5809b0fba273c0fe823d0b9518ee4ea86b1179a27422f1c9d50d6227444e380a70d6e30622cec7310db2178a22cc9d508b21354358445988b227541cf86b088b3273c2ce845913a116764e7863b0b3a274231dc9d50d62274c4af82f3138e18bc4e783670dea1f3451d405780f6015c277461b9046237403045e992fa1cd2044c4c9136601cc04440cf939a043c06745b58cf226a44e3891911da1a943508b231526228445187df0b6a17a22e5c9c7123218bc3b789d511262c944e686b1096e117c17c861b141a0cf444f86a70b95186e4e6855d00ba011c41045cb8cd60c445c0861b0b9618ec5384935871e20e4466869092170a445f645318f6a26a4298894891d306fc09448d380e2030203ac075061d19be3378a608beb10bc4a74529905a2c5a1c4c51317f60e2432e85f50a511fce50584c881d323a437180e88087010c3f948858abe17da404c297006a11041328b9c8987136426147f983c6047a390c23d0ab90cc619881d68cb3316432c8c5686631b8c19840df81be1e32358c6f50d610e261c4866081d32c0407446f38ede1bcc2b18720804b273c01a836f04de00945208b628f4b269444f839c8eff2e8456746a7847a002c02686cd0d4e051c2ae475f95a211aa3aac7550c5218d2261c38d09851cbe2c684b48de301e406546dd8f4a3542358c9a514d917de6218a2c8beb1d644ca8bc08063273c14882e70061025e04b88cb0b6606744e38bdd0eb22952057ca470f41014602880ae8b672f043fc45318de219fc3664529989603f2005c75f0015023e4e9849d088209bc1af831f0efe0a4404784c90a5200cc160412f854604ba261c2f3093a24d21a2cbc90fe5080e36e89c6839f018c056417b85ea190a005c7930015014e20a81ce801727443588243009a273452d804d0d6227544e78345139a27444d282430e5e1ac44e8804d139a090c2ae820b068a27544d2804d0d62273c4e689d104ce090c2ae8291000a283419e84370ffa002c28489488017013435889d5139e0d144e689d105220d7c4e389a5000a090c2fb8bf3012e2fec485855d027e18e426f835706fa29b41338a0d0bea27143c58799086e1ff4037833d03e20db40a28e0f0406165c22f810f031209bc5ee85bf1a161bfc00587630fa233dc46587d90fc6310c6ed8e3b1aba352452f857d14aa2c9c2878d6b1012014c0a4853113b622140bd8d81092216cc2618d7d1ace35445d2833116b2277c60184a708e2239418e4053867a01fc20a8053062d1cbe4e9873512c21fac2848823054a117c087855d17ee285c3c68277041600141018a0d039a0cf402a89490e5d0c7646987ae82f703141c1817a80a7014c18e434589b20d1252fcc2b18691fe66218c4b148e121a2f1c5e30e611b3e4af86ce8eff09bc24e80628e6f273c1488736868b1e4c1c683448b4b18dc3fc44939ae60cb46ba4345868a274c24e804d04861ac424989d081fb2c7c07e84b4892727343df855d150e10821a2c7930efe04ac1c686b1138e273c4e889cd0efe1efc1a282ff14190d162b589d50486297c4b084b70ad616943f38883068a097c31c849294bf0a442cb85eb000a297a51ecc43147a2732543c9cd036e283402a896c950333fc4c64a5f869a2e2c1b38a5e8eff1e4c35889cd048601342ae89d08e5f0a442fe8b4f0bd61cba1cac395139e10bc14c877e818b35cc6ba85e5065a0c940624a2d978228b2532cbc10b191b6e34187a48bc71b6c0bd422f845e178a2fbc5f716d9296e087845f0da126363e4898c947b30ac4308a3c94ab310c62589cd114e121c07e8a4798562efa51ec4b501fa2c7a1a2c22f045a0d122f1c22d0bc50c7e4e9826f093a0c7a51dc9d304de127418b47f78fee257456e48df97e22724428865d11bd28e64288788934312844a9478997e227245b68b59138a19743c445b1939630ac3768c350b611c4e62c8713139504c6179835f02611fe628789a10ff128b662584b4944b12cc25689e2943f09bc16048c988a6232250cc70b185a10723baccff0ee90d163b88344942713641074a1193961bd4126477f939e274c24e835f0efd28263d080fd0cd128061b8835f0b8d27de68086828927127424949f187f629541ff41fd83fa273a4f5c9c50d7d0b7e22f804b06fe0b7a3c4cb6d0f12237a4d8c9cf0dfe27424d6c0430539028605088809357273c18984c90061217e206885e932719843238bde80630d9c018485f820e0fea14dc26f0536217a3f2ccf719fe273c6c489d11a162e941bf8d130fe635443f28e3b1325266613a8bae90a32fc442849939bda2f9a4c8c4bd14d126363fc80439a16344a014c043005206224c2c0a3061d)) (q (ReplayFast.packedGroup 6 0x142c4b0800304f229f42958941108613cc4f788a8830327544be8005035e029c3ab82250302298c11a8247047a27542bd80bf03821f9c44989d108be13fc53e81a5022209e442489f10812101c0d880d510d60ddc4f689ce830327544be813f028613dc0e089d50af602fc4498a7d04f206bc4e8845f000a029c3ab8225043e273c1b38291041e0d5c0c0837d06ee21ac4f8420f871a0d9c148835706fa0ddc4358403095a28944d9875e8383274c10789d5017e07043fe420f939a130a0e0c0bf13a2274c1b182f308be00c40e041af835e273a0e0c9d313aa0e3424e897d09d6069413c831b0ba60c620d7c1bf13a207044c282fd04c102fe4ea89d1000a19444e986e11aba351c6368c2b09b2029c196875704422f74510809d0782160c3858bd51a16083c5b68393186a173c07788a50b5612a4365857d0fd2362456084c5139a15ec5318247043e08946f680bf035e2744002865113a61364053832d0eae08841e08583139a22644e341af9bb60e342a68b470bc6381c0d7838d05fa0bfc05384d905222614590810b10d60ff423b41af99ea33fc68983d91c1e0a8c0d78b21144a21ac4be83fd022213fa1ecc9d50dc2357426389211bc226c450d40bf814e136405f83508783001426c80a7065a1d5c4e8813f028613dc05f8350865b27444e78863037e029c26c80a309f1070e0e1888d0d150c9e5bd8ade864b25d44c74321827e06fc5314315978607c6190832713c502264e9826f06de02220f6c919088603d204dcd731aea0c9419688c4811b2b443648410810b180c438406785de1b62002c005010a275404680670f6a26a43f387bd0a122522046c9d108be001404289d50fce2fdc01889c70d6e019c3da85af135208f404687df17fa1bdc602408d810a26a42d7800513aa224c25c4069896226ca033c005010a27544e687930a61001600289c713a600944e8403b903627cc1894005810a1fd437a89d50ffa269c4e989d1000a22bc1c6838f08e21d6458389cd104608f40878639119a273c41c81cd06de09bc0388055062d00164e8845f010a27543fa85af0dea1ff44d389d30d6e001441a89cd0486043c31c8067094e1294416844b0f1a0ff401d836304ee0f0446686a30a8e00a401e830f03e2234a033c0850fea269c37a85af106a090c4e886b7139a18e422f809b0bb6043c00289d511261ff44e9836304ce233401889cf04de0a4403389ab0ba613ec04683d880cf274c0398063062a0bc402f806900ce13bc0f688cd005a0302046c3cd011a14123b3c9d306de0c5c533807114191d66457838d13b11d566ae85b88d9f16943674739902e19d2390c5cb0f521244301866e833f265423240c5818a000c0cf471d80be0c52197c393132a027a18cc3ff020a0c6218dc9d300e60cbc18d431986260ca418c466b902a19aa31dcb470c751c4603886b28db3229436c46f391160452373c8cd16d50fe61fc84bb10d5067e6b98d75061a0cb4192819e8b73172c6b382ef0b721b664088ac10b4a2d1c367c3850c77381c31d46a7914a19d61778ac10cdf20445a3866b8b4a381c245863b8f82045230dc7670516213c17b831a895735f425544bf897e38122b7c56f102517a62b78df68bc7297440945d59ada360a2e5cd6b100d16e66b58d828b6b19d43e845ab8f9e1f422d2ce3b1031168671d87c6822b38ec08a43e187ca0f820e7c1cf13a5048609088fc8abb00345db40a18026028202bc057139910963aa89ca85bf1bb43674281947a272a0a9c55d1391052614882de815302a41404141828205240a942b180220ac2079c38b01e50f764af871084371684337412781161092051c00d014503be2d289d0811719843ac408593a200c44e8845f0116086c4d289d5047a155c04285e90e6a1fac5fb8bfd10461e3419a8b6b04ee2332042c9d113a600944e883c7134a022c11e863913a6275437a8085024e09bc4e74085938e15a433889a50b2e274404583c70136274c133836313aa00141ee8721009a08f431c88cd0aae117c08786f50bb62dac41180ef082a19bc4e788eb010a26f418980f900de151c4c240ef878e269437a876b01de273a1eeca0d04160bd41a84085852218e4002840d010a0184416857f14f2082c167818681df274c1338639119a00e41b1800504de0214189806f00e6018c187831514a6017c2ea4085881a0f7407780850416220227dc61b0801016602c80c0824f274c457883900720bd460140e985ea24ca072c0e91239022e4ea821b139a25f437a857b0f261ce40728ab513a625f44d286f505ee294c0458a7f0b4e1a0438b8a8a81cb1d245258111156a274c1b189a513a200141a881ff0416081c07289cd0ad2271a072c9d304ce117c1b180a5024e0664094830f00e200844eb805f062609b407284fb115e0a92045cab513a625f44d286f505ee294c53f85a70e3a022a22ac38b07a711542fa421b89b2273c05389d105220d9c1e9838d021e12dc1fe8409074a11444e1835116420bfc10d4239821e0ff4204845f08a20b8c173823916d5086e0db823d141a086a1e9c9cf13a20f4c052829109b2029c47484f887a727344e389d507a619c43b789a50b720e7218ec45f06390f4e4e8865113a5027e04f8bd08137026c4ea86b10f7a27341e989d50f4911662be87f087a7026c4ea86b107a611643de89cc88b3) (ReplayFast.packedGroup 6 0x5440287fd169a36245b68393186a173c54085b9174a354200ac9cf017e274405189d5139a2ad44e98267156606bc4e88021021600540a18192835f1c441874193817e27544e68ab51a9200146368bdd144200444e783d31c1e2744615809d0e162f5467b8b6d072630d42e78a810af6145c3cf857d08be25f4376854d113e376c6f688ad11562a5c6ae8021138e10542338ba51aa216e46c48975112607041938b090a4a0efa0a1c9d50aad00561228308802300840088143017e27544e78367028a27340da823d021e064c05f89d5139e0d9c0a289cd000a08f405381b50432087c00a8013001a10fc26884d300e201bc13786b313a200c4148831d096212f44d98a790d6a0ddc568419393a6258422b8ba113a200c418e41458dda2ad44be82a515ee274c0388a428287004400a8013001a001405389d5004202fc27189a3087e273455a89d30ee62742008c9d5017e00444b08ab5139a08f40878143139e00140538021017e27540088ab5139a138c58587eb12c203fc4e8414388ae0a940dc8ba113a200c418e40ff817e028c22f83c0802300444e7408d83662c2a008c9d5004202fc0028143047a043c00889a30ffa2a14411897d011a06cc07f8a6317420d1c19d820c811b274c4e882b11309004600280a70042050c11e810f017e271c4e9826f06c62754008808d13a6051415889d0828b050c087882313aa25f40028021047a274c1378145036629145d08a6309a22744087829107fa08e418e83bb168105164c289d0811b2a1417b88031002119c0a281b301fe2074531821901f2134c2688785043e274422f808912160ddc1fc886b059e0ff40a98193096202320a2c9d3028a0ac44e84145930a2742008c005014e00840a189d309c62c2c00881b3130a27420a1c9d5017e27344be801713aa02fc4e6897d0dda271c4e9826f06c6029c01089d105620a4422f89850bea0cfc085814309c611bc5428af700c6200c4008a790a7e2cc40f684670ab6241c0e481d900620a541cd85d3030e0b3c1ff414388be275405f8005125e270c590834f1566156c253895f125a09e41ff84070812231410982351545005e4d187fd150900460088017052e220206fc9d50af61bb44be8adf04862acc193871b0e2e070a033c50f00cd008605f814313aa00844b080df13a2117c3f58ab5139a0f0408789a30a12273c5148147138e029c1b3829100622dac41184bb08ae12c422588ab0dfa2bec44981c1028a0cec1a18261141a22742e9874b14d6072a0a2c0bf0fd6268c2848975138e0704449845f156a273408789cf000a212c3ab875d044a26cc15c803712de0efc026818905b2080c27989e081bf02fc4ea8021156a310c4e686e10fd625846ae89cf0a2e33dc00281451c1e050c5148bdd144231b46c489d10dfe0a440188d0b0fc606bc44f8a971bda376c2a6845f07822dac2ed84bb170a037c0f784d1065a351c2be87e905de20442d28385022a1f047038b47158222942878b2717aa0f6c615809c81bf27440d7845f113e376c6858031014e050c09f87731a8e037a0d7cd0b13a200c44e7829106ce001405380bf13aa008455a89cd0fd625840a18a29027e051c4e3845f07822dac41184bb08ae12c45a489dd0ee6212c1128d471366037c15c8ddb006e246446140df97ba288400280a7017e27540108ab5139a30ac04e854d1bda273c1b38d8918861b843f589611aba145c67b81451c1e050c0a389c718da037c12b8785044a087c25d84b111ca0bb43f1857d0fd20bbc3358b47158222942878b2717aa06bc1ed8bf303ce1c4c3264257939a050c51480df03d62daa0e5c3ff080209e41c3402193aa00840e589d08403227c5368ad70e29072e4e78031027e050c4e984df04de02fc3fe845f05621d9c50684a715662734087806b00de224c1e6847680bf35444d88bc880432f7451089d1139e001405389d3027e050c26f890b06fe2db41c9875b0ee6156c6c48c6d1856107461a8bd50902352405f89cf0a2e33dc3cf857d13a609bc01880050402138c37f813f0286137c0538d5d028a383c6368ded08be0ac42a68767141a01c401089d7079a017c18e88231a162c9c28781cb0062174c4e7829113a60dbc4ea8a8500720a1c37686f915f6273412b81c90bb6018430089ab04f20d2430d8618890335244e7851719ee1e7c2be89d3027e050c05387730402138c26f890b0dfe36246858b270a1e273c4e9826f00620a44002813f0286137c0538d491aba27540a28e0f028e02fc6368ded08be0ac42a68767141a129c038802113ae017c18e85d303960a9448386ed0886273449d86b48397227c6ed85b91aa22e942e785db03962e14621894287f30fe403044778ba613ea033c7e900cd11c66b388170d12124433744118b4a2294201c385158218ea1ecc11507090f060dc88cd160622d21c3c8230ec905f632c817c865b043c1b380a7028604fc26f86d70562156c506889d004201c41e684fb01aa17cc2e940df8eae06e449488cd116a037c1a6432584862602190c499070d06860938b1e820b04140d0818e833f067c33043199c1e1f02107c1e10fe5070656a83248363381c34241af9886232c24083da817f136405f41818c2a21f205fc1af000a27440c089cd074a08f4190811d0eae25b41e68945096e043c0e089d5017e224c22f838d0d46))))) (q (q (q (ReplayFast.packedGroup 6 0x17c3aa41fd964e33fc0fe403d9392117c01e87230ba62bf20c9cded0a9a20440c9426d939208f4081810f04ce18e44d78643033601bc18985d304ea09b43c1828d07f60bac49b446784ce190a010c50f0041027e04f8bc118da12d448e8bdd08270674209444b95362eec1e943f192be2acc400862083fb344c0fe42a98b360d444e8428985520a242c5436186c2088c1f841a18e5e1cac3248bdf03410a3e4e685730e8a0a3a12bc9cd0aae095c223c6650621104e615858c85a30b44301440382660da21ffcc4b0a3d0fe6133812913050f8e0788b9287a71eac5e243c1981e17521ddcd5d0b950ed64e28b6d16b230d41978a3885ef0bdc4ea43b196b22db411c88fe8753260c1e742359bb615344d88234872f140c2f3435789be0d7c1ab439384ce249a1a9c35f09be0d4a1c7c69713990cb6148832c870f137c485434797ba2d644e28127138e2c7c60a8c6d0d7e15a4621433b939a043c11e84b717410cde05a898309ee0982196c267086e0c3a193c983066e0982104c9d104120c4a17bc7fd12fa0692143cd891535072607781c884ab095c4e641dd83ba2742023c12b0522011c05a825483fb07f414342ed972e0c8a167c37f1215068e6c481a2859b1b846f681659b121bfc3e987f105de20440b242b18c121b142a9429b813a16d214bc9cf085e0a4c13582e1057d00ce1738032839333fc4528d1315822f2437581c882cb16941c28d5d0de502360b286e101190a56058837f0b0106f668087c9135a0a1c24481bc850f010c08ec5cb0cea047416688a484ef0ddc1a740238296053401142039582080a12bc70508f505d64ab8174826302c4098421997e208644e4403380660f220e4c7f115360bbc0e441c7838e2fe211ccb59122108d628786a6844f21d44d686ff1335087e3708a9b0cb508664e38bdd0e5622c2109c89f034d07266f081c8811b376c04642039aa22d1c0f7cd671536064e6ed854d0325078620a854283b72d644f540a39c0e028a0ecca9b101a153433541cb8e6217942238ab8839317a40e1c56f0d9d069e48c86671219050e2d08e030285060e2b78c0082cb376c6a48ded1aba1c82046c7f109221a24046411d9aba172c6b385d50ce9037e2898992817f1ff458740bd92fa0472052c76313e900460b282b6800b001405e823d002208840958a07036a02fc59d80df13a2117c05289d5119a20e4133827713a61e344b0811d8fd6253206fc005017a08f400884e30fa902f605f89cd017a2ad44ea40bd93a6274400880248147178c1cb40919c1e2294560808d9bda376c2a6866e80ab2c5c26f4011939e02fc0468011115e028c4e880bd139a27543f5823d021e0e3c1c8898514a2117c4b0845707f62f1c15281b9039a2e845a5811d06ce02fc02a827513aa1fac28489cd047a117c0a28291135602440f081db12920a445a7835309a20ddc162875f13c502f605f80a3156a2752051c9cf13a2117c05e823d028a043c4e98363002229441c7839101460a444c2826f09be01bc60183b1076a129425185f9057e037c4d5414586fa134c1d440df93661fcc4df40bd93a60d8c4e689d500220e3c1c889d1011a22bc05f89cf028a2612046c9cf000a02f411e80bf1346029c271810f011a274422f8d891bda00444e3851706ce1a3c051829113860d445b68b2113aa35740708ab50dc227044668e0f13ba298c1e7884b183a089405080550826351c0e683e3096226cc4f180df000a31b46158bdd144202741c9841d17aa271c05f8183034e2fcc11385bf1bb60a042b3857d0fd20bbc3358b471582229467b8a8081bf11ac21c40bd811a02fc4e68ab513a902364e880051346029c27189d306c60d4417882f5141a02f40468985139d02f600280bf09c6268c05389d313a20d8c1a882f105ea28344ea892f0022273455983911072070c57088d1157a0d3c2ad80df017a084a0e2c7f11aa21ce20e1c3910886273c14d87111071070614d89ce835f227c38a41939bc2381c49085a102871a1408a84e08217383c33540218fe22f24177802081ff25f400b4021902235442d2881708050056087823d08be18e401e86e68023273c0028015047a008405389d5017e00443f5896113a203fc10c821f16161344269829106ce2ad422f803116d612c44d980bd057100464e7801113a200544ea8557000a08f401080a713a6099c05188cd04321e14148845f021e22ac4e3841508ce2c2408581430fbe23ac0ec81c50d1a187407c86a10d9220745ba898509be1b5c035855b106d050e45589c708ce190420a410b88be176c002802113a6099c11e80a70146233410c8785082a22ac4e38467021e2c24148810b11d60714346861d01f2041440e89ab00de2612085c641138d01ce0378312801325ec0044015817e00442a6889f1bb637b454b80051aba27545ee8a2118da273455a8d49139e33dc28b83d31c1e27441488c2b013a1c2c5ea879f0afa005440287fd1b122d345b68393186a173c54088f50b71005600a80bf0022273c4e8803113aa273455a89d304de25f43768a97113e0084416807307ce04442ab819280e7117c4e98363014e0914025837f02922e3418980cd00e61c740654015817e27544e68ab51a92273c28b8cf7000a31b45ee8a2100220f4c70789d1185602743858bd50f3e15f4148854d113e376c6f68a971aba) (q (ReplayFast.packedGroup 6 0x2744148835f02a235245ac851316da2714197875b010a237c35e85b518da2f5425486cb0afa274c685801117e208e409c8d4916b2144c5b689c5065e1d6c04288df0d7a16d46368bd509521b2c2be8bf1047200444ea85571a1627446f6897d017e193c67b8d891bb615342888c2b1c1e068402f4139803203bc1dd8163139e09bc4ea89d105220d7c6f6813914da1be448c889f12be199c3be8557139e1ff4449859915aa005c214800910f618944bb887f086a29340b841399b12357409c8e0f13f62e9417382e91aa20f046b38481153611042f28aad056105461338033088227ec58d87cb05c60b94466864302a205ac0b780b300de281c2c285d304660f542518b7c81eb2f7448e80ef077603d45ac872b17ba247433389d3139e09bc3be89d105220d7c6a489d51bda227c5368aa9146e27a43768afb174a26dc0e58c431aa20af433483c105ce1e9c20d87ab0d12131451f8e0f0e2a070c3ee828681eb376c2a680f51c1e2e946a883c1098e12446c48811017e169462183850cd204543d382d10f8103d64e98267139e0a441af84dd085e0e2c0798aad029605344fc898309be01bc21b87fd0d0e2d0c07a84150992129c4c8413985220d7c26e8139086a0a4c1d1858502de0ada0b8c54f03e5058e6a48b590a262db44e2832f0eb6021446f86bd0b6a31b45ea84a90d9615f45f880110e5627542ab8d0b13a2274c6f689cf139a31042e7897d01de2e9432783bb1aa2376c1e0849102c625f43278ddb0dda0a441af84410f9614440b58e0f07ba131c1188d8882c72f7436987a7017e36242638ac107a60fec70740bf828211aa042c0110e56273c4e886ff1a162d645b689c5065e274c6a48c6d13aa37b4289808502c60214008872b13aa273c4e886ff1a162d642898b6d138a0cbc3ad85b51a92274c6368ded12fa0b643278cf71b12376c24f854d08aa099c3f18e0f0afa02fc5ee8b2d01161af45ea805f18561cba0b1cc43119620f45ea87e30afa058c33389cf04de2754148835f113e29b43178187139e0a441af812b0dd205bc0b882b6830f28dc3818aad0d4a02e20b1cddb0a9a11541338e0f1aba33dc05f8b2717ba143c596808b077600645d28d510782359c24888110b4a0e1408a87c11c0e2d1c34486031ae635d43d4884f06521e9c4ff87a118562efa05fc23d05220d7c09580470f9623340b78a06810b273c4e886ff1a162d642898b6d138a0cbc3ad89d31a9231b44ea8ded139a0f44385833912fa1f8c5ea8d890c9e33dc2be8ddb0a9a1154707805f0b9e30ac61a401193a2274c4e4845f017e273411e810f028a12ec0b189d313a202fc4e684bb1392117c0b080851c1e2f740088d891a922d642898b6d138a0cbc3ad8bf30472213435e85b518da2f5425486cb0afa342c621838901de0eec6f68c2b0762282449f8d51078212043d383d282c7271c0958199112e281c0cb822304d902164e489cf08a900466a48b590a262db44e2832f0eb62fcc11c884d0d7a16d46368bd509521b2c2be89d31a16272405f8c43139a0e2407783bb139e09bc4e8845f05220d7c4ea8ded174a35441e0801117ba02142cc88930ffa27342ab895f113e29b44a88429097a1be44bd897715aa21ec43f8186810b376c2a684550922383c6158d5d10220ec46b385a514120e143d381150f5202143e04011912e058c00840bf9a922d642898b6d138a0cbc3ad8bf30472213435e85b518da2f5425486cb0afa272468589d113a627544e7897d0dda193c6ed84551c1e02fc4e489cf13aa25f432784551c1e274c4e8854d1bb61bec6a48b590a262db44e2832f0eb62fcc11c884d0d7a16d46368bd509521b2c2be845f1a1637b41c984bb18560b646c48161068e33dc02f43939392273c4ea897d0c9e115470789d30a9a376c37d8d4916b2144c5b689c5065e1d6c5f98239109a1af42da8c6d17aa12a4365857d1a1637b462085cf01de0ce46c487551aa224fc3d08c2b076102fe4e384ff082624fc0778d51098e362405f87fd115e20b439b4161939208f4095889702c2281a16cc9d513a2043c11e82670af6117c2ab89cf052202fc3fe846b112622bc49684fb08ba2c2413c840d009a283416c806f09910ce63be89cf13aa25f4137857b0dda274422f855705221ff423588930b3220b4292845d125a29bc13c85eb0a720ce45f241cd939208f41c94187939a2724087823d0efa29b431789190372118c4c38a07039a26bc0c383cd02c216ec026868b0b92180228fc6c30d8e1c9a197c32f01bd0a4e149866c8033310c62589cd0bee2c7c4e5801911ae079a209c19d18da104a285c6c50a4e07ca04fc9c917e6027a282c6731551140e0dc86548827104c25a42d19c0e1eac1688b4688df153423744ff938e27240ce8bf3138a2db45ef8c6d16b230ac0d541438ade050a263cded0a9a1d5225dc267095910c6218838b131512b65178639119912665ac8b6d138a1afa1d8cbf3139227141d8447b88f6251a029c9a50a8a155c33f868100a51206237854c88e31fa4238427d9aba27543e9811c81b335d41868725105209f406c447b952a2532150c2f1054111de506852c883318243d8841888df2b0426281c3901a19ac27181c288d7105407f43ff8ad62a3a1fdcb4703250bae6218b590cc22db4596808b07fd0a360458c4a80bf352467f8a811a26) (ReplayFast.packedGroup 6 0x29e40758e0f007e2f743308cf70eb616d424f87e30afa01cc6c482cf05ea02a44578839150a01144be85191886232c5f18bd500be2c7c0498c4a8153274c4e780110162274403982cf05ea35746c489d5015e272c02a803f138e01a43958d491a161bfc6368cf716b22f741bf80eb1c1e0a4453c8267003608fc2a68ddb0152144c330875b0b6a127c3f1857d0a9a208c4be8a6900b6232c1868bf117aa22140e440a9950a22b445589c70e56199c6368b590a262f74330875b0b6a127c3f1857d0efa27546f6855700f61054475833508662e3c4de88cd061e1cc407c87e90a8e0bbc5f888110abe16945e083850d7a04545ea862d0f81024e6158c3480e7273c05789d113aa274c00889cb00aa00fc03480b106fe03ac1488a7904de0d7c03989d5115e2a144bb897b01fe271c333877d139e274414885570b32024c43287df0fba2b5457d86230a1a0a944ad80a9155a1a342ee891512a9024e449859912ee25ec45789c70cce1df4325823b0c4a21ec556891510fe2554297854f01261e3c3bc87190d2902a622180b904f61a4a039c9cf13aa274c00880af1396015401f89c700d21cac4e88bdd01620dfc0758e0f052229e437f801b047e376c6368b5900e6026645688ab0aae2b5403dc557088d01ce6a48d0b19ee144c330875b0b6a127c3f1857d13a20dfc2a68ded150a03fc41188cb14d22f541868b270a1e0eec02d8bf10abe17dc5d28d510782124440885a5070a04543e08e07168e1a246ae8d6680b7043c025831d00b61bc2034c0b113a20a441bf8a7904ce006c11f89c90a5a18e404c80f5021e117c025813f06ae2a1403d806f028a062428c80cb09a222bc18e80c900d100fe05889d105220dfc53c8267003608fc013807308ce233403d82f5015201bc01f88af150a03fc4118935010e0fcc0ee403f8ba611044e8826f0b82035c4cc803e81eb11dc4e440eb87160a4426e842f131205340a840738162099c013817b059d00ce220835f0522099c2fc803300e6207c32140999392043c11f84bb0a5a099c3488a0c80ab02bc4e580110162274c4ea89cf139a25f437689d105220dfc53c8a85115e015407a89c7139e27544e98011015e27344be89cb0dda03ac4e880b105220dfc53c8a85115e015407a8bdd06be026470786ff1a1615346ed8d4918da2d64289872b02c627544e6897d13961bb405889cf13a20a441bf8a79150a22ac45789d3105a2acc2ab879b07ce095c0f0838f0d3a1cdc475871b0455058e5f880df0eb60f4450c87e317aa15f42af8bc10b9e18dc3f240f5816203d202ac9d5002202bc4e680eb12fa272c37680b1139e2744148837f14f22a1445688ab115e274c416801b04de0d7c2cf8ad503c20cd402a89cb04ae275202ac9c7088201540e7415185221374079814b06ad03d6013844104de0a441bf8a790a520e1a075c9d5139a25f44e580110162274c4e789c913a20b4c148837f08be012c5768a790a3209e45598a85115e03ac006801309d60e1a075c9c900960914506830905ae14541f782b30d5102be4e580af113e383c00889d3139e352463689d51bda2d642898a6d0dda1bf437c815113a2275453686ed139a00440dc80b113a6273c1bf802701d62754057889f12be29b437689cd002206e459b80b1139e0a441bf8a79169225dc4bd80270dfa03d437c89d315aa0d0c31284431226245c449859912aa21ec43f89e50ef609bc233809309da2b22075c387026604340754151938e2f7448c877d0c5e1984465883d17aa05440d386670c4a193467b89d11a16006c36583f715aa179459386ff0afa1a946c4850f17e235741dd88a50abe0a041dc848082a3273c4e3891913aa29b437689cd0df21bf444f89d1139208fc058829106fe14b431c813f130e2b541a94139939a043c148837f0096052422f8a79097a1dfa07ac9d514da1bb44e680111122274205fc97d0dda11ea057c01113a627544e589cf05321374058835f14da0dac2ec89c70276108c1378aad146d004600889ca811b14d420c408584c60a82008c9d11a162d642898b6d138a0cbc3ad85b51a9231b44ea8011010a271c5ef8b2d01161af45ea84a90d9615f407a808d13aa004404289c716b227145b68bdf011631b4289832f0eb61af45ea8d490b6a12a4365857d165a342c4e98ded14da1bb4621801901de0eec0578085138e273c4e8829109ba10c2057ce0f174a35441e080af14da1be444f895f0aae1ff44498599136a2b5400489770c4a21ec489891710fe14bc4aa878f10ae2a4429b8833165e22f2057cd89090235741e98d670f4e2a6c6b98d750a76213c1948855101e27fc057408d9bb614446158e0f034203bc09c8d491a1631b45ac851316da2714197875b01161af45ea8b2d13a6273c61581a101de27442888e0f08820a441af803304ce09bc2a685b509521b2c2be89d50aae02fc5d287cb163627ec2fc8c431aa226dc466864305c60b945f181db07821a1c03787a1082a0c4c3d380171632041c3d5808d1046128c25284d306ba1fcc0ea41399b12131c5d28d5081eb155c68589d11a9231b44e685cf12fa02fc077864f174a36246ed8d510a22383c2634085802227542ab8d0b13a22d642898b6d138a0cbc3ad85b51a92274c6368ded139e09bc395808517e2237c35e8bd509521b2c2be816301ea058c4e989cf04de))) (q (ReplayFast.packedGroup 6 0x31b45ac85130022275455a803f17ba198441e88cb17aa01544e6802119ee1e7c0218d470afa08fc1bf80b1139e0a444e3877d0fd614242a68ddb12c215ac370855712923624039872b00a2273c37f854d1bb637b46ae8d0b0fd22c9c177850f1022019a028cbf10abe17dc67f87c900a2137457885ed01e62e240a6853d09ce149c2928a5706220004187842500ad01ce6368b590a26198441e88cb17aa1e7c2be854d1bb6275400886e11bda273c4e48bf30abe35743f482ef1022019c1408a80808731b45ac85130022275455a803f17ba198441e88cb17aa01540108cf70f3e0dfc05889cf138e15346ed80eb008627245f8872b0abe17dc67f87c9135a014670787eb0a12273c2ab8949174a0b32021c9cf0042052422f801113aa2ad44e6810f06fe02c402a80eb1c1e099c137835f18da2d64289803f17ba198441e88cb17aa33dc3cf82910dfe310c3f585090a9a376c2ab894912160bd45068b7500a22e146858b2710ea0b345d28b1f0126312a010c9cf0dfe31b400889d5156a2d64289803f17ba19844658bd5107a271c62189cd0fd6142402a854d1bb61b846f68b6d165a27142ab8949109a362467b8c4b0f3e03f467f87c9044e00846368b590a2600444ea8ab5007e2f74330883d11962f544e38cf70f3e27345968c43138a2db44268c4b01fa33fc3e482270aae1fac28489491b1201542a68ddb0dc237b46ae87e905de204403989d51aba155c3f58509129236242a686e11bda273c22a8e0f0b4a0e1408a87c11c0e2d1c56088a50912010a039cded00aa15346ed89d50aae00443f58509129236243708c6d16b2144c55a803f17ba198441e88cb17aa271c67b879f139a2cb462189c516da213462580fd19fe1f2411389cf1aba1fa4177881113922fc439586690db6010c4528ac1168e381c05185a11be20e146f0811515361f046b38e0f1aa610bc4648b57170a1122010cd4715021fc4177881100ce27245f8872b0cd21b6c3418d510042205c7078ac1168e35740f740678a9a376c6f684551c1e3574208403f807e274202fcac30ec100fe4ea8557139e275402f805500222ad44e6803f1a8e1bfc6858c6d16b2144c3f5896100e622bc01d80df107a1f8c2be8bf1014a2f546ed89d50a22383c4e786ff0fd614242a686e11bda25246c48cf700cd00ee1bf80b10292273411f810f08be04ac02581990076016c03c88e5019606e40328aa480e700444ea8ab5139a017c4e780550a22383c37f854d1bb625846368ded16b2144c15281b901522fc406f80a5107a2f54685803f0d96351c2be8d470fd62f1c28486e1129233dc6c48067964e3574033405f80aa144470789cf0dfe00444ea8ab50fd614242a68ddb0dc231b46f68b590a262db44e28557065e2524465883d17aa017c03988af19ee1e7c6858b2710ea02e44e786ff18da2d6428989c516da0cbc41e88cb17aa33dc3cf8d0b164e21d402a85111c1e310c4e6854d1bb6275400886e11bda08f4087845f025606642ed8c2b170a0ed46258b1f174a059205ccbf10f1208e400c8ba502c901ce636801113aa2ad45ac8513138a2db419788cb17aa1fac28485571292362441e80550a22383c4e786ff139a15346ed89610dc237b415284bd037233dc5e7879f00e6351c2be8d0b164e143c3f882ef102216941c281150f82381c44d8b4680bf31b400889d5156a2d6428989c516da0cbc4658bd50fd614242ab8949107a01542888e0f139e1bfc62189cd0a9a376c4b086e11bda27245f9823d021e117c095819d0472066461585f70762159c02f88af0bb62e143d08d0b127e18dc43a816480bf017c152405593a2004402a89d50fd61edc37e89cf052215ac4e389d50fd61df4281862f0f0e258428487b7156e24644bd8977015e2bec3d987b9081e280405c86670c9a2e5434984f30a9e221c3fb40b9817e273444f84bd138e272411e810f08be2d2c5d0803d028e10045c38a36815f271c3be850480ab27444ea80110fd6258405f89cd139e227c25e87b7037201546c486e118da2d6428986ff0522017c05c80b106fe08fc1b58b37004e383c26884d319ee02bc1bf8291139a0d7c1678387060e04344fd81d117420b9c1708a7b0fe502be6a38aaf01522fc406f80a5107a2f543cf857d1aba1fa4685801b164e143c4528ac1098a087c6b38d51174a02bc23081a717be157c2fb88d7118e2ed45c1826b05c20dc44fd40b9939e275400887eb12c202fc3db889f00be1bfc4e684bd037201546c486e118da2d642898b6d138a0cbc67b88cb107a2f543cf8d0b164e21d45e785111c1e01cc6a3850f0fe202e43f58961155e351c7078b5916da2714197889f017e15ac3708c6d12321cac33381a7018e18bc3be80bf139a08f45a586a50c6a07cc29389ee818f2fc411c85f7174a354440b8ac1098a087c6ae8d6681732f7c1758ba51aa2205c56084c5043e35746b340af939a31b42d88b1f167a2b643a540a9939a08fc058812b027101ce1af8291006609bc58d89fb09be285416482c510bd017e14889cd097a06e44e4823d021e117c0958b4b028a040c5d088970dd21c8c06384c90336057c0ae80e304ea046c51a82c080ab00444ea87eb0a121edc37e8948808b27240878752802335244e98c6d13aa37b44e78b590a26004405880af1bb6272c2a6805513a2342c37f829106fe) (q (ReplayFast.packedGroup 6 0xa6c47286571aba00ec5cc8cf7118220fc5ef8bf101be127c12680a50abe1dec5ea85f7177e179c3cf808119fe0e0c2be87f10f9229dc3d0893f0f4e0142017c9c7005e273411f89c90a5a117c025810f028e06244e589c7123228dc3be88e30a4e2e0a017c66712621c0c31789ca803300444d18d89007e310c63689d51bda2d642898b6d138a0cbc465883d17aa00bc370804300ce271c5ee872b165a022c00c856700fa351c2be808317e219a4680898d0fe2024c4ea802f0dc231b401f8b590a262db44e2832f11962f5441e806717ba022c0218b2d0032159c03e8d470afa310c4e3872b01062fc43348d01131a1fc42a68011134636246f68d5d114a2b04262893f1aa2359c54d880d1c0e050c6f88de30f5a1e9c3d440939c1e24fc6a8881708de2a6c6ae8d66810731b401f8b590a262db44e2832f11962f5441e806717ba022c0218b2d0032159c017807d1a8e15f44ea86e10022268c6c48ded139e11546ae8e0f0fd20204452846f1536359c5d28d508103342c077407d98da00fc5ac8513138a0cbc4658bd5107a159c4e386670e562f744ea86e1139e00444d18291188627342718ded06be015413782671aba01f413389c71396195c51b81b9155a0ea41e583b30a8d01f65f886691a021f244d687e900e6383c03e8b59138e1cac5ee89c50cd21e9a03ec48900a3362437f87d30f222294028407393f203ca033c043005e00444d1806717be31b401f8b590a262db44e2832f11962f5441e808b165a00642b389cf0022138c4e6800f1a8e15f44ea86e119ee2a043f88ba51aa2275400884e30a22383c3708d891bda205c56084c503b235746b340679396275401789cf0022138c01f89cd1346003c6a385111c1e010c3708c6d16b2144c5b689c5065e232c5ea883d1b1237b42b5877d0a0633dc3cf857d00ce2fc43c4823900322a043f88ba51aa2205c56084c503b235746b34067979e1104148812b008e123c585843f02de098406e8b78808700bc01f8b6d138a273c4e48bf30086019c6a384551aba383c4e589c7139a27543708c6d16b2144c19788cb17aa20f400889a31b12310c2718ded139e0e242b38cf70afa33fc54087e9114a2b0426281d91ace12246a84067808600bc01f89cf0022268c14889cd09c601544e589cf06be271c4e4823d0c72117c148856b0efa09bc2818267039a20e450683030a8e0f2c1e282bf058e0182021c03f188627145ac8b6d065e2fcc11c884d189627344e4845f13aa00bc3708c6d0a26232c5ea883d0022268c6c484e31bda273c0ce84b50ace010c7078067139e0044271803f139a268c00740679a8e15f467b8cff15021fc4033865703720582033c4ff0db6354440b8ac1098a07646ae8d668087272411e86390526010c1d08576805f00444d189d3005e271c01f89cf0022138c4e6800e805f019c00889d31a9231b401f8b590a262db44e2832f11962f5441e802f17ba2cb404580190ace15f44e586671aba268c4e78d8909c627546f6877d146e2e544f48cf7136e1cc467f8a810fd2229456084c5147e383c0ec8d6709123542017c9cf0022268c4e9803f139a138c007c29100aa0d7c233800f026e02d4017855d0b020b2c1e44067807e273400889a313a6272411e8639021e117c4e784e3052201541af826f04ce12ec0e68839141a0c0c2a383cb078a01f415f4055816610da01fc9d5007e2ad44e5403f8022138c63689d51bda273c5ac851313a600fc6ed89cb0a9a268c6c4829106be099c6ae829516da2714197875b0b6a01cc3cd805513aa004427189cf007e268c4e98291052a01cc6858b590a262db44e2832f0eb616d44e58d5d1b121bec2a68ddb1a9231b46f684551c1e020427189a305221e6c1af826f12fa11040238067069a285405b80b30702119c35783e681032f7404586bd17aa12a4365857d18560d1c67b81fc80ab2fc446f86bd17aa12a436580811566020c4e78291052a099c22083dd01e2260c21b8581065a2a0c2ad80548107271c5ee872b123a30ac0d581bd1c1e03cc0a5814d13061392040c4e3100a020439d834c8103201405b805680e72d64289801109c6273c01f89a313a60a4414a8b6d138a0cbc3ad85b513aa35746c4899d132e272c37d854d1bb635246368ded13922fcc22a82391c1e213435e8bd5095201cc4e38bdd1a161b2c2be8c2b068e06f431b80ef03560eec60386e30b3a08d2039c9c908be099c1af829104de11041b0804700ce2aac1a6835901660fe44c188390102020c0fb811315d1019e40282f509be2acc41c84a7162d00fe01f89ca80af1e6c402853f142a14dc1c04055927a01342ae4051953611ba021c435074604ba01fc9d3139e0d7c00884e3007e268c605403f93aa257c4e989cf06be0a4400884e313462acc402834d142a01444ea8557139e0a4400889d306be257c5598805016e268c50a855b0086138c1a680b50166119c6a489d31a16273c37f8b5916da27141978c6d0a260f443f1857d0eb61c2c5ea8c410022268c1af829113aa257c5598805142a156c05b84e31aba04b46c4857b0df61bb44be8ded13922fcc22f812b033a08e404f80ef0b9600fc06c88a5158213140ec8d671aa224fc3d08c2b07610146057853f067e0c9a021c3f10a6e0e6a01fc9c908be06341928652802300444e5402192c21bb405e401193a2) (ReplayFast.packedGroup 6 0x1bc3a681cc8073000437a800f09c62754152895912b6272401c8053139a043c01989c702ae1e643c5800b040e165c4e7826f0ce21dc41af803f00021bd400784e313aa0a944b08d4913922d642898bf3033e014c465875b0b6a2db40198bdd0abe271404b84a9139e271c01d845519ee1e7c2be8e0f09a613441af8039139a043c103820b188607fc13786710a9a376c21c841f13a2342c0c786ff018a0cc46ae81c91b121ff41a18b0708ea018c01e88b2807f0f7455680f90d2a1a34161887d12aa223c5f2819510462bda019c9c9139e110400784e30002275401f80450066274c3f5873508da2fac0ef87710dea273411e89cf025605e410387f9116500ce000800f139204ac4e78045139a00fc22081f5104a00cc4e8404593aa014c000403f9392273c220800f09c600043b886f513aa00fc4e6823d008a00fc4e689c9001e138c00086f5047a043c4e7844113aa04ac4e886390322056c1ee82a503be206c0378466808b274c3f58beb0e6a11b40ef820b040e07d4459817f03c6047a01fc00100a6275201dc0010d622752007c001078e00044d2800f0ee21bd44ea85970aae00ec4e381570be200fc00089a5001e275402989cd00d2273a01fc9d30fd61e042928bfc807727540008053139a003c44889d0801f00041e3800f1a8e2d644e28b6d065e144c01d88cb0eb616d46218c2b186a312c1d88487095200044ea86f513a633dc3cf857d02122fcc4e489cf0d6226946ed854d08aa383c01f80010dea003c08489cf13aa1ac44e489d30fd61154707854d0076273411e8ddb12c223946a38b59138a2db4197851311961d6c2da8c43185630d462583b1090e12a467b879f0afa3624370810f1bda04ac6ae87e90cea22945408c1518ae2b6401e89d0807f271c5ee833113a2342c5d286370599003e01f8d8913aa0004358854d1bb62d644e28b6d065e144c01d88cb0eb616d46218c2b186a312c1d8848709522fcc4e48ded139e11547078045139e00fc01d89cd001e2742022c9c717ba0cc467b856719fe1f244d689d1174a1bfc13e403f807600fc5ac89c516da0cbc289803b11961d6c2da8c43185630d462583b1090e12a44ea8cf70f3e224c00089a5139e1ff41af89cd13922fcc2ab86f502ae19c4005845d17fa10546a48b07054a15f4411897712b601144e4844107ba05ac0ad87cb112e036c202404597ba0cc4540804508aa273a022ce0f13a22e946a880010dea26940ab87990f162724005867113aa1ac42a68ddb0076273408785970ee237b425d8d5d032a11c430686090e62167443e842c807f271c4e489cd047a273c4e88103006500ee000805313a9006637687430875000600089d080231df428540018022138c63689d51bda273c5ac8513007e273400c8ddb139615344d18d89052230ac02a8c0b16ee02c414a8371100a274c6a386e10ad6258427381850076004427189cf0032268c1488055052a274c4ea89cb12c2302c5bb88050ad62b8c42083710dc2351c6158d89133a265c2a68ddb007e310c4e68c6d1bda2d64289877d009e0114333806709ce02c44e78b37004e22e40dc800110ba097c2938b3880cf1f14465883d186a33dc5ea8c4b0f3e15f403e88f1122a383c3198b1f15021fc433a8d5d1149011600884e3139e00644d1829100aa0a544e989d5139625846058b77100a15ac571872d06e2139c3708d47007e27346158d890a9a376c6218c6d1bda2d6428989c917e601144488149033e02947078bdd13fe20f45ea855f05022efc2b387a119ee15f46808a8100cd00ee4e38bdf1122009c45c85110cc2197c0708e0f1aba232c41e8c3500762f545f8855f0e5e159c2be87e90cea229468580ee80fb274c2b58433171e13d202acc2b002200644d18d890a9a376c01f8c4309c631b44ea8ded16b2144c5b689c5065e232c41e8c3517aa312c04186e100aa351c03e89c717be144424c8e0f0eda159c2be8d5d0fd219d44528d0b01dd01f64e7801916b231b400884e3007e376c4d18d8900aa351c2898b6d138a0cbc41e88cb17aa020c67b879f0afa2754370807d1c1e153437f8ded1aba1fa433a88a50a1e342c593405598da00fc5ac851316da271419788cb17aa20f400c89cf0022268c1488d890a9a376c4e686ff09c637b402a800f04ce271c5ee8073165a383c67b82810f3e33fc3e48875091209f2041cc6d007e2d642898b6d138a0cbc4658bd5107a00644ea8c2b139e00444d182911b1215346ed8c43139a138c6f689d31a9201540078267138e2f740398d5d165a126470782810ace15f467b8cff15020eec08e86750db622940be87a080fb31b45ac8513007e2db44e2832f107a232c5ea879f0afa00444e78019134636242a689cb1bb6310c4e68ded0a2211546ae8bdd13922fc43f4872b1752075c50482ef19fe2a0436d8811114a080a033c6db03890146134831480970a441ad827680871fac4ae8aaf1232199c3be80430f722c4c2c485bd0a3e07ca021c56b15e500be4e484ad079d00664e7801113460a4401f84e313aa00646058b77052a0dc440289d312ba2abc0c2802f13aa004427189a3139e0a4400c829518160dc45bb880513a625740c28aaf0dc2351c1b2803f139a08fc058837906fe26744cb8c4318da37b45ac851311222cdc01385110cbe272c61581b9036a20e4707856b1626)))) (q (q (ReplayFast.packedGroup 6 0x2d41f489c9138e0fe200cc001004e0bcc4e7835f0942272c4b084d913a20be4023889f139e009c00089d105f20a4400589cb09b21bb425082f306be27542bd897d05be1a7c1ce8a1d06a202dc2ad80b513060a2c1f48019138e04a44e4879b0089011e24e826f071a27542bd897d0d3e011c50e83510ab6166c4c1828b0032271c2208b16808f15844d18c1f01ad01160b4803e804f272c3768001071a009c02289c900161e6c26a89d30ad625842b084a1139e27542bd897d0d3e01344e8829301e6271c0a5814d008e1df419b84f7007e17f44bf4045939e1152013c9d3004e272c2b589610dda00041c6800b0ac212844e784d9008a1e6c1e389d1052227542bd897d0d3e0134023803f0c1214d40b485fb0b36156c5c4834b0f860bfc24282fd08e6019c4e3877d12fd019e26c844115060f5c07c8210808f274c4218046809b268c0a08aa0808b2d64289800b138a2db4197875b139227440228bdd00ce271c2b48c6d17aa274c01389cb19ee273c00089d50d3e1b844be86ff17e608e426c89610a9a376c2508d471bda35740418d0b164e143c4528491102201342cc830b003101366c48ac1168e02c4049848b013a380c46d8a9b1ace2ee4479809f159a1cb4023c2890b1101164e78001004e0e344ea89cb09b2032414889d30ad61bb42508045008e04ac22088e9066e13dc5c587ef04c21f0c1f487571456088c29e8b71136e101c2048ba6804f274c000802709aa0e7c4e789d1052622644e34041938e24c4315832280672d1c6b380b11536024c46d848b1c060272013c00b004e1e6c4e889d312ba000425089cf0522272c376856b0c4e27542bd897d155e1a7c019803f90d20c8c31e873e806714d40b4893d0b36164c2ad8549007d009e4e489cf13a2274c4ae8561000212844ea8033155e272c34f86ed004e166c00c89c70256010430c8323009a090c0618785140e06fc19b404d8016273c00089c913aa1a7c376857b006625f44ae889f01ae15ac2cd8019138e0104191861909b20a4422f86bb04b217fc026822d045e156c36886110f0a07dc1aa83690251009e5ac8513001627145b6832f0eb616d44e98001139e27444e489d5006631b44e58cf7093e227c37d895d01ae362437084d917e61bfc6a38ded1aba30ac44c841d004e271c5ef84ff1a162f5458f819d0256028c5de87a70dba1f8c540858300ea1ea43d588171882180c50280bf098a203405e84bf102a0372061c59b00020934061878101f214841d3885a80331df400c82ec81bb024c04e848a81b3265c3c340d793461664441849b16bd033e6ae808a8197203405840c9848e12cc1be883e8107144c197875b0b6a019c3ec8bd50f3e25ac0418d731aea14ec540885501c9031e092812302410236293808c818b116c12081448143003405040bf87d6378c51340bd9c120c6205cce070a9502c670383188153378c6f840a39a021f2204ece0f0e3d025e70785a48127383c387408b853a172a041c57d0b9501d643a87e880d321d43f8406781161af202dcbc10d7901565e48d5280a7258460840078926001a027c2970b9900e626b8038808323644e5403d82ea274a00dc99f003500ee0d98bce80132254004402f9012273a013c32f17e6197442689c90b1a2654093400b939e0004005802702622742013c4d90001008e4e6823f17420434405807480372494234400b8036271c4e5800b13a600644ea896109421df42b5803d13a2273c1bf829101622e2427a85270a79006e4e9800b13a227544e58045139e009c3768961000212842b5803d06fe0a445ff80b100822e244e487db053e0fa43cd88590ada08dc12484f5003600bc5bb8473004500be28d89a31542168c33d803a8037274c250856b139e0a44058837f171225845ff86ed004e0fa43cd856d09ea1d3c420818516260b7c5d9802f132e26740998a2b049a047c128801b117622dc3a0874714e613a2022c961094226942bc8771149e22ac246404185a604ac1f48a12807f274c4b886d4807b1364000403b8a4214cc1df4039873e0a4a019c4a1113e25744d28a4e805f009c27b8b7680471104605804b004e0d941f184f68037093c129400b93aa272c00084d913a6002c05889cf13a20a441bf8b8900021fac3e1829f005e35746a38d0b139e274437f800b18da2d6428989cd000206dc59b8bdd0cc220f43f1857d13a61b843f487eb01620a441bf8b890ad625843a788490f860a7c27389c7009e310c6158c35189602744fa8bd5047e0f7c2a0813b003612dc6f6800f19ee376c593854d071a143c02d88a5043212443b68ba51aa2359c3448b471c0e008c4d180330f421e9c3d484ab1bc237c40c18e0f00e60cf44a4402393a2008c70781a2805f27344e480cf005d00ce56c89ff0ba609d4429400b80162742007c9c713a624644b8807c8017273400081b70002273c148837f139a002c08784b7154e092c5d0820c801727244e583c68003272c00083c71392003c271800113aa00cc4e7800b05222742019c9d3156a1cd44e68823021e08f4105820711662e8401e89d08017273c00784e313aa002c01989d500a60002019c0691399002e0008033138e19c44e4800f09c61dc437a89d50aae07fc0298157139a082c103800b021e00e4457841513a2086c292815308be176c475861d00820414346831301f2) (q (ReplayFast.packedGroup 6 0x666f6854d003101061a280cf00ce0102068c9a3040103261b781e90a3a2f8c5c28a7701a207c41bd40c3917e0c4205fc375087a133c190407185f200d4110836f150601c417d82db018102f634d8b228173272436286b8816f310c4e68bf1138e2f7404e85bf01f902d653487ae8167342c47940a9835a05b40b3879b007d028e4be830a813f0ef4030409d90a22fc44e489c717ba1cac2df8bac81271bf43ce408f92b610a2046ca650969020e2018b1c80fb357402a4067914a0f04370805680ab01541e08d671835011e1378441056a1f2a022c20f03a9010e333808d171e110c15f404185de2b0400c403d8f4e011a01dc5b7139100665a385e3003100e63178702804f20444068019812e02c41ec401589b62f8c4b18b84801f265c48b85748017274c4b88aaf001d00060008019139a130c005400f938e199c4e9877d0c5e010c51b800f0e0615c430382051112221c2de82830d8e164402285588017272c00a800100320e7c0738027138e274c25089d50aae002c2cc88930106023a005c02717ba00540008019073e039c00583c718da271c3958b6d16b2310c4e689c5139e274c25089d5002211545f886691aba351c3708d891bb637b467b8513065e1d6c4fa83ad0b660a3407e8a8113ee1b7440b8ac1168e15346b38a9b11b6380c0d885b50fb21e7c22c8491102202e427085650f5a1e9c3d44027939e0054000803913a100564ea8001004e0e342a68ddb1396005400c89cd16b2002c4e28b6d065e37b428989cf13a2342c37f82910076199c33c867b0cee19f44e38bdf18da06ec220806705d606dc26c84c3018a20f419b86cb0c6e085c4e98d471456161428786e109e22584111845901262ee440b8491102200cc2cc888307fe252c4db82b705760ccc10e403b8002002c00c89cd002a272c01384c313a61b846a381b7139e274437f8d0b0a9a376c5ac8513138a2db4197875b13ea310c6f683c70aae128463684d917aa20f4365803d007630ac19b886100d2216411e85ef0eda03bc22c80931772205c2488811006616640b48893011d00f600c8b59001627145b6832f0a2600544e583c718da20f43ad89f517aa1b2c00084d9139a009c26189d312c21284004856b0dc2351c4e789d10dfe342c2a68ddb1bda271c5ee872b0efa0eb467b85f7150223cc22c8bb9102e0104248868910222d1c05880dd1c06236c54d8d890b32220c2ef803d00fa1834305887c806736245608d5d0065024e67b88f2811f274c4b0856b1346220c25c84f50fbe1f7430f406984861e5442c40678a260cbc3ad89f518860eb414685b30c92229a022c89513c9010e4e389190cce2bfa013c9d1139600540008019139a12dc4e783c7036e1364022806713a6351c37084a10022010c03480030a9a0e3401d8027066e315c56c81c710b1020e3be8b96808700544e580670002274c25080110ad6257c0048557139e0a4400c89cd096e211c0c2815901062b8c44482730f7216542cd8593008627ec08b83ab08fa15243cb82c510cd020e00089d3094200644e681b7139e0a4400583410ae2181c42381590ab22b8c139855b053e27ec50a847f13061324241808280d3272c022806712be274c2508aaf1492005400886e11a8e0f1c4dd8027939e274437f8b590a26002c4e28b6d065e1d6c00c89f518da2f546858cf7164e20f4365850f00d2362400084d9139a06dc6218ded007630ac19b886110b22c7c11e8d5d11e617bc4528bb90f422b046b387a7098a2a6c3d48811101a1eb40134083826603b2020cd5d1acd00464af8aaf13a600244e389190cce1df431780d900221a4c55c8041001e1b0c36386190ae2164441340678032273400084c2808b227c4e5895f0016155c00a85991126268c3fe80450032273400084c2808b274c2b5888312922d4c0c286f9008a268430488310bc101163fe89a312be12e43ef87dd0c3e13cc19187bb162900a64e389190081005600084d91396019c4e9800109420e3400c89cd1392043c25b89cf13a2117c1488a69002a165c3b886f5047a06dc508811f17422dac12d84c900520dc415c4015871a273425b89d114d20a444e483a5021e11440db823d0676005431c80c5008a0754106813f01660ddc35581190429019e00080190986273202ecd6700af35245dc4047868a01541e08ac1168e02c40458d6705de2044049848b013a380c22588da808b27344e4823d036e117c1d28bef141a0172013c0a9017a024c245809d1c06153200cc001071a273c4e882910002136400c802705e60d7c022879b008e002c022879b139e009c00089d105f20a4426c82f306be015c4ea82df1395015e50e835113aa156c2cd89830af625f419f805703160972023c9cb011e1274137831f08421bb44e389d50ffe1df433381ed0af625f412a8b8f0b1e0bdc50e82a900ae283a022c9cf004e00044e882f909b20064179835f001627244ea857b12fa01144e5808f14761bb44e383e50efa019c02289cb0002274400c802705e6273c04789c70efa0d7c51d83e50dda0c7c4ea897d001615ec2cc87fd06160bdc44988550dca011a033ca1d06a2156c2cd80b513060fa42a386e501f20a9c39489390e8a0a2c023c3230c3208bc3004045939e00044e889d509b2009c00c82f306be272c4af82df06a2011453a83e51475011600089cf05f2) (ReplayFast.packedGroup 6 0x271c333855701322b5459185010c461a6c1fb4051800a271c4e487f513a227544e6802d009e036c4e7826f01be038c67b802b0dfe342c3f1804b1bb600c41b380c5000a271c5ee8a210c8e2fc40528c431aba029c636884b17aa2c9c040837f0e1226e4064809b185601d44308b1f11e60d14033849101c2014434482e301a6359c1828056810300b46858cf7000a271c5ee8a210c8e2fc40528bd5164e27444ea89cd009e036c4e7826f01be038c053857f0fba1f7c57d80fb00561bfc3f1804b1bb60d9c0628d5d13922db400480b711e60d14033808b0922038402881250102110c3f04081800a27244e38667024a0dcc5d380370efa023c2a8405d93a625845b0886f0ac60554418874e807b362430b8b6d0b7e16cc3cf805d19ee273c0158005138e2f74510864717e202944e4872b06ce185c5b685bf0b661e7c621809d014e2c846c48ddb0a9a275437f89cd018a37b46ae826f01c6028413380df14ee01cc01e8005138e272437a89a50fd900f66368b1f0eea30ac5df87a113ee00f202ec9d31a8e1b8406e896b18da0bbc05b8a81114a2b0407680e080a3036c4e7826f01be1bfc1b380c515b6014424988af0d12141c02e404b93a215344ea89cf19ee00ac37f8367005a036c6f68005138e2f74510864717e202944e68d5d1392199c358804b18da03445ea8d890c2e1e7c5b680b70eea02044e78367014e0d3c5a78b21018a09bc07180a105e2037c0308051109623344f381c105920b1404f408193a6351c370808100ea229456084c51022025c24581150162203454d8d671772342c479405193c612c4063805080c30ecc0e088388097257c44f89c71232275405389d10afe00b400289c90cce2a2448088fb01da1be4049402d805a27340db809113a627543708d47139e2744148836701ce031400289c71aba272433380a7017e012c4ea809113a6268c072404b80960d441a780b3071a273c14883670c8a0e64230884b10d6296403084f7058a279a059cddb078e00ce2a68ded1b1233dc4e7802b000a271c5ee8a210c8e2fc405289c90e561a3c5b685bf0b661e7c4b582ef10221bfc63680b71502229401980b31771039644980e48123273401684c280d7143c048402d80d636244ea80a713a215fc07389cd018a00144e38bdd1442191c5f880a51aba2724333872b139e33dc37f82910d1e145c5b680090b7e16cc3cf80f5014209bc07180df005a20e445781c105ba192c1d9823b1246342c6ed89a5000e2c9c6368075016e0bbc47980e1068a019c560402d939e039c4ea80a713a215fc0358d890d1e0a441b3834f01ea09bc4ef80e306a20bc44e680c501f223344f3802d05920b1416580610e7a03542e981eb0e0d03e64e78005138e272403589d1014e012c14889d50afe039c4e680c50cce09bc07180df01e6208c25889e310961bd40e989a5128d03d667b89cf0a2e00144e38bdd1442191c5f880a513921cac5b685bf0b661e7c6ae89d513a6351c37080dd12d631b405b8a81114a2b04262801101c103ce4e780e3139a03140538005139203c406383c71095037e4e7843912d101ae00289c9138e039c4d189cd13a2273c1b3829101be099c03588cd005a1714077862480d7273c14889d5000a27244e386670062268c4e680a704ce09bc03588af072208ec00b890f03821ad4411830f06ae0b14165885f00de0822035c9cf13aa00144e489c701c60a4401880a70afe273406280f3001a004c17a806b00de0d5c1e686df0ba60ddc3fa884b00a212c4511870d09f503ce4e689d5139e09bc0718267052203cc22181c10c1e1ad418782e505c60434067882301de005a079c0051392268c077862481bf273c28b89d105221bfc4ea80051392271c33380e701a200c467b8ddb1346029c2bf8bdd1442191c5f880a5139a35744e98d470dc2037c4e9896113aa274400289c9138e268c053857f139a026425e40df81be22bc11d8bf71736183c6368d0b170a2f543f18b2712d6143c452849101c21a246b38bb911e616c458f40df93aa27444e986e11a8e273c28b86ff19ee00144e489c70cce039c0688ddb17ba28843238bf1014a310c4e68d5d1a161f8c4b580f115b21fd46368bd5164e143c452849101c2037c34440f194d2273c1488031016a26ac23085550c1d014601885d3139e0a4453483fd016a26ac1fa844f00a1033e4e78291139a29a41fe89ab0812033a077c9d5000a272404c89c681cf274407789d113aa273402780e681df03b44e7876905fe0bf406c40c793c6079419580c681db36244e889cf0d1e2db40768cf71a1600144e38bdd1442191c5f880a513921cac2df85b3164e273c28b89d10dfe1f8c4ea80a70afe37b46ae89d31a8e1b8406e896b0a1e31b445280b7158223cc2628bb91ace2a6c4068011032503b605389cf054610dc042807281af273c1b381b708a60a8c053809501ae036407982ff04c222744fc40eb8dde21ba073c9d513a6268c44980e58b3212e2027c9cf06ce029c2bf8453054609bc04289df071601cc17a806b00de0f3436f804f0ba6041c27d40e3844a0db2070cded1bb6153407040df9ace2ee447980df163d03865a3810a81bf30ac43040dd8dea269451985a717d502a64be86ed0af602a2033c9b100cd036626b807281af12dc1c68a69125602d2067c35d174102564fe82650129))) (q (q (ReplayFast.packedGroup 6 0x3600289c9078e00b406d8007014e00144e4800d13aa02a44e682210b0a04cc33e8bd9084e31b400489d10afe35745f889cf19ee00cc1b380350dfe145c5b6802b10a236243b9834f014a274c6a3855b17aa2584370856b0f3e25ac6858557164e143c4528ac1098a00bc22088cd17a6017c10a80690f86210442285d10b8622241f68a3110ae20c429b88b5082a1be454288f911de00ec13f82710f660382016c9d5000a272400680a9139a00b44e98961000e2f6405389d10afe08844e78367006a0a442b58557007a0d3c2ad802f088223345e9805f042a09cc3e185d10bae170c5018a310c3e10544178776807b268c072400d801a00141e389c88067274400380a7139e0d9c01a8047005e274c34c8ad2801b275401989cf06ce003406d80a7000e27444ea803500560d3c2ad868f0afe00144e48ae517b204cc3b989d312c215ac0178441119a2f4c02f8069009500ce4e680510cc500ae4e787df0fba2bec02380eb13a5003602b8007139e00d41b389d1000a272401580330cf226940278805008e274c0068aca806700ac4e889cf0522001c01a8367014e00144e48ae517b204cc019880509be27544e989610ad600f4347834f0ab611045e9804b00bd015e4e6805113a62ad44ea4051800e2744012404f8dea00144e4867913a2273c1b380a70d9a0d42025c27309e6171c2e18902807b001c572813317b200cc26f89d5134603944e94033814e27444e7836706a227544d1802d01ca274a016c9d1000e0092015c00513921e541218007014e2f6442c88cd005d00a62428082801b269437a8a1711a9001e003800d13aa001405489c8801b273c0068005138e27344e480070692199c26189d312c212844e88291005200ac221860f135600b401b883a805b273c14880bf139a08cc06289d306ce12dc15b82b904e60b9417189b3098221ac0f286310b1100a64e889d5139a003401484c313a61b846a38d5d036e001c00289c9138e029c3ae8b951bb600b44e689d1000e273c1b380051392271c33380a7001a06dc3ae8701006e0a442198443056e130c4e984a10f4500b61e380328053273400680d713a1006e2ab8948801b006c4ea86e10fd6357400289c717ba28843238bf1014a272400381ad02da059c333872b139e33dc28b89d10dfe00340168d890d1e2db406e85bf18da16cc2fb879f0eea01d468588f3068a229456084c500520382016cc2b19ee273c28b8005138e2f74510864717e202944e4801b13aa1fac4e689d1000e0d24333800d01a20a4401584430c1e26ac06e8c6d17aa1e7c6ed89a30dfe1b846ae8961188619644308b1f0eea01d468588f3068a229424880e10d12359c5dc8d4704de099c0e0806f01de1ad406f88cd1072141c22b82e301e500ae4e38629000a2724360866707ed00364e789d10dfe145c1b38cf70036275437087eb1aba37b400289c717ba28843238bf1014a27344e48007035a05b40b386670e5600346a3802b13aa006c4d182af01c900ae6c4875116da03742df8c6d0b6617dc3cf8a8112d6229456084c51a1623cc5dc8d671536203401481928037274c4e689cf04de27444e78291018a274c1b18007069200144e489c70cce029c13380e30026110c2e281c10d6a00dc46680890e0208cc3ae4013938e18a400289c90d82199c1fb400d939e0a440538085009e10dc039400b9346227c28381ae800f00344ea800713a6002c55a89d1000a272405389cf06ce0a443478b4f069e0c042ad89d50af61e6c4e3897d00122ac4470828b09e621044228535111a17ec0c08872801b001c4e9800b000a271c4e48667099a27544d182f7154213cc3ef85ad0a45001e1b1800d00161bec4ea89d1000a27244e380a7139e33dc37f82910056001c4e889cf05220d8c006800b13aa271c05380051392004c179858712f205042ad84c3071a1274137897d07ce18fc3fd863f13aa15ec3cd81410036199c12e84eb034a21dc2d4887906220a14482862512461ab448d802d03d9001e6c48c19052a24bc4e18ab5156609bc3cd800912be256c07180df000e376c5f889c717ba2884323876313921cac5b685bf00b635246ae8d0b18561f8c532896b114e0bbc593806a805b17ec27986150bcd004e00589d5000a27244e3809901fd001e4e486670e62001c49180b8801b27544e8800b139e00b400689cf06ce0a8c0538005139230642c389a305be05041ca84cd154100364e983670546029c00289c9012a03640068013067a0bfc27c80ab009900b61b380a7156a1bb42bf89d312ce09bc15084a712be105c03182f500e5002e4e8802d000a271c4e68d5d13aa272401e80d709862a9c6a38725009601444ea89cd13a200f426189cf000a271c4e4802d01b60d9c0258617014e15fc00540519bb600cc37a89a50fd9012e4e684c313a625844e780bf071a12dc0db80a70afe036c06289a30fbe1f7457d804b115a1404028895302222d7409a813d0816033a028c9cf017e0e341b380a7067e22b4280895316ba102443589b306ee279c24b404b8fbe1f744e684c30186274a01ec9d5014e27442bf89cf19ee00ac1b3802d01b600144e38bdd1442191c5f880a51aba2724395804b1bb600f44ea80a713a215fc01689a30fbe1f74432887715f601744e8802d000a27344ea8267009e014446681c108861f743ef8afb1392) (ReplayFast.packedGroup 6 0x7c42b8065048613ba007c9cf006a15ac0128003052211045e98273161a258402f89cd09a61344271800513922fa45a48457037220ac418800f0ba2170c2ac4011939e00d41b38291057211044e6822109a61344016801101ee12c40d4817280232734264810702ee07ec0224009939a001c00184d91a1600144e480dd0022376c4e789d10522002c220896104420d9c05380350ad6009402f8bd304e62c3415682b905c60b943078c6d09a613444ea8d5d02b221144218931002622bc4558009000613644558007000a2724271850911ee01ea004c03b0222005c00589d1004a351c4e786ff0006136428b87e3000e1b844b580051392002401a83670522273400a8c4319ee13742718bf115f614dc215887d121200ac6c482ef00322b04452850f164e2f541ed8c2b0889005e4728a6907fa033c01680d503f20162009c00b13a22734003800309c613642848d0b000a272406e80251a8e273c37f85170fc635744ea86e112d625840088ddb18da33dc26984d109ba0a945a484570372003c3708bf116da21440528bd5164e143c452849100322b0400d8d88801f273c01a836705220ae417284410c1e00bc4e68221014e2f5c11f864309da2b1c0438bf5001e00b2008c9cf13a20a440058441000613640038961006a15ac012805f17a609cc58682ad0062137427180051392227c10989190c5e2adc1db845708c2248c49288cf05aa02d427e82ab0682175c309400f80da0302006c02f0c860cd4024400b93aa35744e789d10dfe00145f88bdd144227244e3872b08ca001c00184e309b2008405287eb0dc2145c67b84dd01ba31b45ea879f0016342c5938075001e273c4e886ff19ee000c26c8517000a2fc45ee8a211392271c3958465000e138c01080a50fd603746368bd50f3e342c59380310a9a0a442848c43139a37b426984d109ba09bc00680df1bb6032400d8d89008223cc58f8c2b10c1003e6a3850f114a003c3f585090035003e6c48ac1098a00640088dda8017001c4e8854d19ee000c26c89cf0a2e00145f88bdd144227244e3872b08ca138c01080a50fd603746368bd50f3e357437f86e10cce37b426e8b6d016e1dd403a8d0b11e60d14452800b000e273c4e886ff000a2fc45ee8a211392271c39584650006138c26c8021014a1fac06e8c6d17aa33dc5b680b70eea342c47985170f3e153400486671bda137400789d1000e000c26c89c7139e1b8437f800517e22f7451089c90e5611942718021014a1fac06e8c6d17aa33dc5b680b70eea342c4798345114a145c3cf80750b7e00c41488c43139a199c1b384dd01a2376c248801900aa1e9c00984430bf22e143d08c2b177d004e00184e309b21fac28480051392271c33384dd0026000c26c803d11ee141a009c90d121222ac3ef80c2801f36240208ddb10da084c49180af146e00e42b5800f15f6175c1cb87f68017351c5dc8d670d12131400c88111bb6025c00583851b12045454d80ca800f001c4e989d10049001e00289c9000e0f1c6364007800a274c4e7826f13920d9c4ea800713a20a444e3877d0085001e4e989cf138e00144e4866706ce001c4e882910026171401b883a800f000c26c8005139200244e389cf0cce138c053873113a20a4400386ed12fa1e6c2bd801706fe29e455980fb150a256c45588ad0aae1df42c9807b03c223dc29b85250856239c447860d0c09005e00184e309b21bb45368ddb13a6273c4e3826f000a2fc45ee8a210c8e1d8c4e4872b1a92145c1b38cf709ba2db42df805b17aa1e7c00b857b0dda05041a187fd046211ac02985a907c1005e6c48d5d12d60bbc00c8ac1114a2a04615808c800f273c4e88291000613644e989c704de0d9c4ef8731000a2f7451086471a92145c67b84dd09c62fc44e68c43014a079c5ea879f000e2db40068ddb002e36246ae896b05de006456088a515022c7c6158860802f274c4e38003139e0014148826f1392199c1b384dd09c60d0c00b87df0fba2bec03f80990aae1df418b8ad50176143431185c5017a1a4a00bc00309b200144e3834313a627340038b6d01d2099c4e4866709ba138c04c8625002e110c41181c11072233401180f0801b029c4e7800309b20a441bf8a79139a08fc074826f06ce277c00289c90cce1374271895f113e246453680d100c225cc25e81b9169a247c2ed87af0786033403c8964800f33dc00184d9139e145c00289c717ba28843238bf1014a2f543cf8c430dfe15344e486670e5635246f684dd09c616fc05b8a8108b2001c4e786ff1a9233dc0688d891a16357447988a517722b046b384c51536009a003cddb1a9233dc2718d0b185623cc5df8bb90f420f043d3849100fa0062001c003000a27241e34003814e003400382210052275400189d5000a272400389d1001a00cc4e98961014e08840db82150482212c2bf8029139e0d9c01a82910ad608a40178031057211044d9844d05c212bc5e9805f092a087444e831310920ebc2654003939a000c4e789d1014e00144e483670e120d44266804c800727544e680a713a200344e98c1905be0e34003801d0dda15fc4be849d06c600144e4828f044200a43cd83e70af6028c17b838f022200fc18d87490006174c18980ad07fa03dc3998479029e2f6a019c0a7183208842c28c09036e01c44e7402d939e0d9c01a82910201)) (q (ReplayFast.packedGroup 2 0x400184d9000e00240028ab513a900263f589d4800b27440058007000a27240048667001a2752004c00913a2002c00389d5001b08844e78367014e00d42b5802500060a442208bd304e62c3415c82e305ca258402f89cd09a6134400289c91092003c006833d036a105429b801100da01dc2e885c30182) (ReplayFast.packedGroup 0 0x1396))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400000500000000000a0000000000000a0084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400000500000000000a0000000000000a0084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400000500000000000a0000000000000a0084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 101, 103, 157, 159, 204, 206, 230, 235, 243] 0x808400000500000000000a0000000000000a0084000000810000000000000 hsat ?_ (by rfl)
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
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
    exact (j10.mp hpred)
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

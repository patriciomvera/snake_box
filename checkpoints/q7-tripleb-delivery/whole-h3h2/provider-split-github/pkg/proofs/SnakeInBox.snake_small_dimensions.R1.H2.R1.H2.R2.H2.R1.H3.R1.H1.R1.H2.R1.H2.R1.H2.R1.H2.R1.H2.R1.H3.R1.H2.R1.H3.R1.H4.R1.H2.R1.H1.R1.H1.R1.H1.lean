import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16a2744c895) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe618c29833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023f478881)) (.fork (leaf 0x1111a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a473869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x12622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee19c2b847)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1d436865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x13e2744d893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x106a0b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e27c4788b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822e45b899) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe619c31823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ce394718a3)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d432855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x73066)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a23346288d)) (.fork (leaf 0xde1b43584b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10e1ed)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15626c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x17e2dc53837) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc33827) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3983b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a228448889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1c61ac32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x87)) (.fork (leaf 0x1d22a452889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a432849) (leaf 0x12581a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca324628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62744d88b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1ec3985b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622b454831) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10e1a1) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x12223c46889) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1ba354668c5)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1ca1b434865) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b22644b889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3346284d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2744888d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21a433865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744a81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c69857)) (.fork (leaf 0x1021f42e83d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762d459893) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x110a1f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a625c49883) (leaf 0x138840))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb355f2bc)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xce19431823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2744a815) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x2023c460881)) (.fork (leaf 0x1722a453889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23a472869)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18624c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1d432825) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e2744d81b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021e43a859) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1ac2682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10f1f5)) (.fork (leaf 0x1c22844e891) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x11018f) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17a2ec568ab)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1b432863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x114197) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x610a212422843084)) (.fork (leaf 0x1131ab) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1da3446688d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12689c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235464859)) (.fork (leaf 0x15a2744688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43d85d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x15a29416825)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de33c6388f)) (.fork (leaf 0x108a0f) (leaf 0x129822))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16625449883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xb155b2b4)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac33863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c2344668c9)) (.fork (leaf 0xea1cc32855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5702e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b633c6584b)) (.fork (leaf 0x1d21a432829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da394668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x13623445883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc53837) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17627c4d893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3646a855)) (.fork (leaf 0xf61cc3585b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622b448831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15629c51883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14224446889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219422825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea39462865)) (.fork (leaf 0x1722844c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x10f1d3)) (.fork (leaf 0xfe1dc33857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x18620c21803)) (.fork (leaf 0x15a2944682d) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21b43584d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4c821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be36c6985b)) (.fork (leaf 0x19a2b44680d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043f861) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb5563234)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023e470881)) (.fork (leaf 0x15229c52889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434867) (leaf 0x124898))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1b432845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021e43b869) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422744c821) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f636c6585b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe61ac31823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1111e3)) (.fork (leaf 0x110197) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x79072)) (.fork (leaf 0x10f1ab) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ba3446688d)) (.fork (leaf 0xf61bc35863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23646a859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce324638c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x14227c1081f)) (.fork (leaf 0x1101b1) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be33c6388f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746a89d)) (.fork (leaf 0x12e25449883) (leaf 0x1378be))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1d239c728e3)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d439865) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x4f01e)) (.fork (leaf 0x1d22c454889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21e434865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e25c4781f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23646b859)) (.fork (leaf 0x1922a444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1762744d81b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c456831) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3384f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15629451883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16224447889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1be35c678c7)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xea1a432825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1722644a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc2b837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12620c09803)) (.fork (leaf 0x15a2ac4682d) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a3144684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4e821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ce33c63847)) (.fork (leaf 0xd219c32849) (leaf 0x123896))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be3646b857)) (.fork (leaf 0x1021fc3d86f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762dc59893) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb4561234)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be35c6789f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x85)) (.fork (leaf 0x1622a452889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21a432829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1d239454869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b235c6a899)) (.fork (leaf 0x15224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xca58d240))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62744d893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea35469855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4568a9) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be344678c7)) (.fork (leaf 0xda1942682d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x11318f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec5a8b3)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca19431825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea39471865)) (.fork (leaf 0x1422644b889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b45582d) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x114a27)) (.fork (leaf 0x14227c4e899) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2b44688b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422744d895) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021f43a85d) (leaf 0x131832))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xde19c17827)) (.fork (leaf 0x16e2d459833) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021c436831) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ba3546685d)) (.fork (leaf 0x13625c49883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb255d2b8)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2d45683d)) (.fork (leaf 0xd619c31823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a233464851)) (.fork (leaf 0x1ea1d439855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x5d03a)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a32c6288d)) (.fork (leaf 0x107169) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3345686d)) (.fork (leaf 0x17e27c4781f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646b859)) (.fork (leaf 0x13623c45883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2dc59897) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19a32462845)) (.fork (leaf 0x1ce1bc33847) (leaf 0xce595242))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ee39c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea35462855)) (.fork (leaf 0x1f61ec3986b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x112a23)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a224446889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1be36c678cb)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023045f8a1)) (.fork (leaf 0xea1b432845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22e44c889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1322240c809)) (.fork (leaf 0x1da2f45682d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b435865) (leaf 0x12781e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844f891) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae34c63897)) (.fork (leaf 0x2022043c871) (leaf 0x132834))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea1942a845)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc78881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xb6565234)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e478881)) (.fork (leaf 0x1171a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433829) (leaf 0x124818))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d239c64869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c4b857)) (.fork (leaf 0x14622c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda19422825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c718a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235469855)) (.fork (leaf 0x1021e43b875) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1da1b435865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4780f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x17a2d4568a5)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe61ac31843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x10d197) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233448851)) (.fork (leaf 0x1ea1d432855) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x7506a)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da374688cd)) (.fork (leaf 0xf61b43584b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646a899)) (.fork (leaf 0x1962ac45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce19c23827) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61ac2d83b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1422741081d)) (.fork (leaf 0x10e1b1) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19e32c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x13783e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1be36c6b8d3)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe619431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0xf21d439855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x4e01c)) (.fork (leaf 0x1722c454889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23646b899)) (.fork (leaf 0x19226444809) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1b23542c855)) (.fork (leaf 0x17e2e45b897) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3583b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1101a1) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x14224447889) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1da394668c5)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xea1a432845) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1422644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc33837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11620c05803)) (.fork (leaf 0x15a2ac5282d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3346284d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19a2b44888d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf21a433865) (leaf 0x123816))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422744681d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3646b897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762dc598a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1d439833) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1141fb)) (.fork (leaf 0x16a2b452825) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16626c49883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11a804)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac32863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x109151) (leaf 0x5)) (.fork (leaf 0x1d22a453889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x19e334658c3)) (.fork (leaf 0xe21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239464869)) (.fork (leaf 0x17e2844f897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb215c2a853)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca19422825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1762744d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea35469895)) (.fork (leaf 0x1021e434859) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1b43282d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227448821) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x11218f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1722dc5a8b3)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca19431845) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea394718c5)) (.fork (leaf 0x13225c4a889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b45588d) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10d1ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2744688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43a86d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2d459893) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c437869) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a625449883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb1d5c2b6)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c31843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5a034)) (.fork (leaf 0x1762b4558a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba334658c5)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23646b899)) (.fork (leaf 0x15623445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2e45b837) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4d893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e22c456831) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1662ac51883) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16224446889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba36c668cb)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x118a2f)) (.fork (leaf 0x1ca1a432825) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ca31452865)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1111d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12222408809)) (.fork (leaf 0x1da2b45282d) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b43582d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844f891) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ee35c698c7)) (.fork (leaf 0x2022043e861) (leaf 0x107607262))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xba15426845)) (.fork (leaf 0x1111b3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822f45d89d)) (.fork (leaf 0xce19431843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e460881)) (.fork (leaf 0x1622a453889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4d897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d432845) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3a473867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43a869) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1822844e891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x10d18f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee39c5b8a7)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c61cc35863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da394718a5)) (.fork (leaf 0x111197) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2102202402803004)) (.fork (leaf 0x1121ab) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61bc3584b) (leaf 0x12681c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xda19416825)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23746689d)) (.fork (leaf 0x13625449883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45a89d)) (.fork (leaf 0x1c61cc32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023846f8d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d439855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5602c)) (.fork (leaf 0x1d22e454889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a432849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be2fc4f897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x11e23445883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2e45b837) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62744d81b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235462895)) (.fork (leaf 0xfe1ec3583b) (leaf 0x130830))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c456891) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3446784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a224447889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1de39c678c7)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 57, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da39452865)) (.fork (leaf 0x1b22644a889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1ee1dc39857) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x14620c11803)) (.fork (leaf 0x1da2b45582d) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21b435865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f899) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19a2744680d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19231c62889)) (.fork (leaf 0xd219c32829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d239c72869)) (.fork (leaf 0x13a2544681d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235c63897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc59833) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16a2644a893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xb4d62234)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xd619431823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10e195) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7)) (.fork (leaf 0x1722a452889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21c434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4781f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c6a859)) (.fork (leaf 0x19224444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee1cc2b853)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de39c718a7)) (.fork (leaf 0x1762744d88b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1ec3986b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4568a9) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x11718f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2ec5b8b3)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xea1b434865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1722644b889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635469853)) (.fork (leaf 0xfe1dc39857) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3346288d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1181ef)) (.fork (leaf 0x14227c4e891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744888d) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2744d88d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x1021f43685d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1762d4598a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16625c49883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb2d5e2ba)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619c31843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4b817) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234466891)) (.fork (leaf 0xf21d432855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6a054)) (.fork (leaf 0x3543a85d0ae1582ac4502a) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba344668c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x109147) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623c45883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023c440871)) (.fork (leaf 0x16e2cc53897) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc33827) (leaf 0xced96242))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16228448889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10615d) (leaf 0x1b235c6a8d3)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 85 [86, 87, 93, 69, 117, 21] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023045c8a1)) (.fork (leaf 0xea1b432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0x12789e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e27c4888f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee35c69857)) (.fork (leaf 0x2022043c861) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe15c27847)) (.fork (leaf 0x1722d452895) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139842))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xb6d66234)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x214c45f430f9626277c329867a861b182c58f430b963205cc26b825685c30af417043098e9a1d4c17242ff85fe210a182caa7060306d458c42ff8f9a0bf63e582f485f3205440d8b3085ef23e45eb88fc85eb242448181f485e32c740f3822085df16cc48488c285db19fc58942eb8a66140a172c98905c90ba6197833103dd0b9e0de896505cb26340fa42e38d062c4a170c2b903dd0b7e096812f03e50b76562850a85b714d428142d9924e24a40f842d78a060b46195832903dd06f658f8961037a2592166cfb11f8109861308e0a858f098470442c384c2381a15ac2611c090ace1308e028437086c69042b18436347a157c21b1a390ab610d8d1a8557086c68c42298452344a154c2291a210a9e1148d0e854b08a468642a38452342a120c24119e90a861208cf2853f0904678429d848233ba14ac24119d90a4e0058ce4851f09ac646428d84d6322a145c26b19110a1e1358c86850b0974635426384c6316a141c26318b109961328c4c84df09946254255987a09bc12a8c2e850309bc615427f96221712052cb0f014909f64e58bdd139d09ee1f9812084ef07e42ff892d0be909b60928b1484cf387443a8e1e84c337fc0008e0084bf33dc3798cf884af06cc58c4177961e05d40bb4031962a04840188126848333a41018cea8453341c6848175963205d437e8b20843f33dc5b48cf8843734541038d1681bf195406f8b1c822333546698ca716c632a205cccbd022232fa005c00b199e32f465f8115001609a41358ccf017231f46468c9f001609ac12e8ccf0172334465a8cb7194e32a464d8c8b04ee31ea08acc9116c2324a05cccbf197a31cc5aa8c74801709ec05c826b191e09a4640826718e2098c6308115043e08a412082570436002c7df8fbd17e1002e0058bfe8437086c606425784be305a120c257184908a61208c34843f087c622411584c2314a05cc26b04d209741318265194632946488c93191a31f463f8c7318ea31b462d8c4d022a09541148c2d185e30a460e80b91835045661e8c3718720454136427b84d609a412e8cb91976329c6548273193e323463f827798d6318c5a78c6484e732a46538c9116ba324a137c26f183207dc60d426f84523072136c693162909ae6418205190909a612e826718dd0976134826b04ba09541148c3f188230e46168c2f1852307405b8c1a84d70994627426984c63172133c26704ca0984628426784c6317a132cc4700063122131cc5503f2315a130c21f04ba310a10fc241043e30ca120c2570482308a12bc25f04ae305212fc25f04c23ef47dd8bee84c3002c5fe425f8436302a12ec21f04aa30c210fc241043e3082120c2570482304a12bc25704ba3eec7dc8bec84bb002c5fd42578436302212ac21f0452307a10fc241043e3042120c24104aa3ee47db8bea84ab002c5fc42418436301a114c21f181e08a41208fb51f662f9a120c00b17e908a610d8c02843f087c1148fb71f6a2fa2114c00b17ed087e602821b961e3002005cb0b17e500260048ba5001508660048ba30015083e0048ba1001508360048b9f001508260048b950015001e0048b79001500160028b41000d081e0028b3f000d08160028b3d000d000e0028b3b000d00060008b390005080e0008b37000507e60008b35000507de0008b33000507d65888b0d165907ce5878b0b165507c65868b11165107be5858b0f164d07b60058b050011076e57c800a83b32bdc00541d795be002a0e9cab70015074655a800a839f285c00541cb910e001a0e4c883000d06f643f8006837321f400341a590f6001a0cbc879000d0656425800283272124001418f908e000a0c6c8450005062e420800a831320fc0054187907a002a0c2c717000d060e38a800683031c4c003417f8e22001a0bec70f000d05ee386800682e31c2c00341698e0e001a0afc705000d055e36e800282ab1b6c00141538db2000a0a8c6d70005053e36a8002828f18f400341438c76001a09dc639000d047e31b8006823b18d400341178c66001a089c631000d04363178006820f18b400341038c56001a080c5f3000503fe2f5800281f317a400140f78bc6001a079c5e1000d03be2ee800681db176400340eb8bae001a074c5d3000d039e2e8800681c7168400140cb8b3e000a05dc59b000502e62cc8002816f165c00140b5800e165400240b3800e164c00240b1800e164400240af800e163c00240ad800e163400240ab800e162c00240a980061624000409b8006161c00040998006161400040958006160c00040938006160400040918a960022047c547001102362a280088117150c004408989d60022043c2b100090216155800481070a8c002408184de000203fc26d000101f6135800080f709a400040798312001203bc185000901d60bf800480e3055c000406f82aa0002036c153000101ae0a8800080d302ec002406781720012032c0b50009018e058800480bb02bc0024057815a001202ac0ab0009014e0358004808b01a4002403180c60012017c031000100b60178000805700b4000402980560002013c029000100960028027000d008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x226471d43dd87ba2c5477b83f71de90f7677a8a131ded0f6e7ab83591eb10f665928f810a363dfa1ebcfa104323e8a147cfa900123eaa146c28519420a3c1e8826918f90a1614683d707aa0a121ebc3d118f50f566318b1b18ca0c32133ce1f04ce2c8414d8e1c87a71bc43c243d198e6028c63a43cf99a6335436586c503e906d67348e7d1cfe39bc7388e631712396a0d9c89313be16ac45f4075963206cc03a81b4879316d44ef8342878f07d41e2c20503e50f0642c88c68777146c28643b78f721edc17a43b3922a2cc21d8c8f511fe16fc1d281f5121e2cc21d2c90d07490eb63c58b1a87571bc43c543a9950629aa1d3cf3b091e3cf21d2c91303e90e8e1cb87cd065d0e864af8b1e87371e0c58d43978f9e1f4c17a43919d823b0c4d68b1e871f1424592408386f2020c1bf438d8e862c5a1c5cb150d4a0ddc1c4c6af03e90e1e3408b1280c3018458c438588ea11dc0f94381819203340f7437d884a108c0f74377962a1a9408386a086eb258458f436f8d8e1b24598436d94ea29c45378a7303ea1b041b5c6c316610d9679d8a771e790d864d489af03e90d7e4e88bc113a50d662618b2286af2c8c2588b8509550d4e58e824904490806590829108ea01162368b6d08cd00ee4fb8a05166100e63ab8753166100de3aa875b166100d644881f0805320443fb402794f229f45984019805200d401d8037004e011400c803901f22c5c589835704022c7a19bc32d064a191c09243359aba35ca18fca0713a908063038b1a831b184c3d6412990b207d207cc129162900e60148035006e00ac01c8019008a00ec01381f7063e2c4c58b8b2501f20cdc1ae8b1913be06341ab8334831b2c4c58a820107d60fdc58e871b111a0c6c329818c86a32c8c20c84d5031d0d3e4b48b1e864f0c9c59143359636181c58f418d93a203fc0c681f0864f106426b818e863f2c4c58b8b25066e03e41938b1916262c944ef8b1701f2080458e8811063d0c9e58989df1626223432388c10cfa1ab417a418d831a064c45f431f911a0c6c32983508633088c58e4305892a2cba180ca6517ae29a2100cb15049204aa0fec6e90dc107ae59184a9172e12b20c7c4a91645060e7b5820d1ed905e65b8822282ef2c74122833c824b22344e8411b9e763cf45418a8503e904660fa885912d103e619a8b228147028c30f8b14814f3a4c75440a59e02082478140539f160c1200ccb23004e00ac08d8b19164a00dc58b8039006a2c4c0228053007600a400181f7066a0c9c053861f00322c4c4ef8b17164a0cd418f8b1e803307f419b80190232080450380a50d5a191c35340a59626277c58b8335140e05a41ba80a502be2c5c19a8b1313be02940c1835d162e0cd41a18b130c8e223433e83190f6203e40aa81f1031e135c20c84a8814f2c4c4ef8b17162a0494051824904b62d4458e88110ca6223433e88c1022e240c0fa815f06321ec43b38b1a814b0bd444688c0803300a4013805303fa00d45898037162e2c9419b8b1d0c3e000c01d80450072046c58c832713be007400d800f001a06ec180822102ea2db40f58b1b02ee18040bc8019014e191c44680a50cfa0c6434887b08697106428143199182240c1988318831f2c84437818f036d0c7e58b881106860c4c42c86030bfa0c7a193cb1706ae0c9c58a824906362c7218fc1f103ea1c6c1ae41fd963a2c6412281bb03fa0882107c20f1f290c161078f92849b29c45378b30840320d41268b1c836f299c5904195832a0c7a08dc35314162c8c0158035162600e41b289df06de2c641ac83530c3e00dc58b80530076009c0018b25066a0d0c1af836103ea046c26b8419036e0c04281817504022c6c41c876d06f5046e0018039164a00ec013802b163200d458989df006e2c5c19a834306be0d641b081f506a6046c30f8053003a006c0fb800f001a2c841828377163a0cdc122824d02be060c1ae80a502d2029c1a5801902f205dc0db84df14ce055c1b543059642000c01c8b250076009c0158029006a2c4c4ef8037162e0cd41a1835f06b20d840fa83530236187c029801d003607dc007800d03760c141b6834e86f71edc3d8437796420d0c58b8811106a057c0c1835d02d21c6c1a5836b14ce0dd647088d911810d3e19e834e86db05d45908343162e20440c1835d0e360dac533886f03e217ec58d436b831e07c42fd8b1a86c3180458d435f90b22c7a1a7c34f01490d7658b874302f61d020c1c183162d057e0af8b1686af0d5c589435b8c8217d20c1c18302fe1cfa1acc353006e00d4589803b162e277c191881916350d5e4ef833706450d4e5a98b1486a319f4460811705e90d3e0bb80a709d205e21a6cf3b08f23cf21a5c8cf11be23021a1c8bf17b222f2107cf8f041e3e42193c327162505a61a18b1482bf057c0b4873e8693277c19d43478df62c821a2c907152623021a1c6a117721a8a191c32316250d06326867a867f21cc47f433d963a0784110432793be0c9c408830e837706ec58c433b8c8e0ce650389cc866f206458d4335953a102c2554331827605f40fa432f920a241c5984327963a2c4c112826d104a0c8e33d8bb90cf10c8643a8b20863f05440f8431d91ee2f6447a431b962620441874319962e1cfc460818105e90c5e1128b1c85cf0b9c58f422184422c7218ac469170211aa189c88b0623) (ReplayFast.packedGroup 6 0x151675785439d361506744853d9ce6100672e83e384ce392215ace1b05690abe70c82ae855b385c15643df9c260a9a133c2b307be0f8c70882671c410f8e1f18e2e87bf0f7c71e42619bc20982152cddf05490a766ee829c87d3376414342b38a720acc1f48dd70802379a1f4c3e91be914e66e085379b5614b66ca852b9b0214966b885239ab60fde6a382ab852a34ca151ccd905010a561ed83f705560a8c67d8cd705290fde6918d2487b733041ebcc95195509be614826e859b309c137428f859a0a3c1eb8fa6851f0a3c7d742cd859a0f6c1eb8fa487b70a3c7d6418383063da41ed8f5e8307060c7b943ed87da3d9c1ed8f5c87db060c7b843d587aa3d941ed8f5a87ab060c7b743d187a20f7477f43d1814a3c2a163c2c707ba3bf2163c0a51e110b0e16183dd1df10b0e0528f04856b0ad416182671c510b0e1f18e36856b0f7c72242af855e0ad41338e26856b0f8c71a42af87be390a156c2ad055e099c71242af87c638ca156c3df1c810a9e15382ad04ce388a156c3e31c610a9e1ef8e3e84c3098415384011bdd0a9e1f48dfc854b0b1c15284011bd90a961f48dfa853b0b0c14e84011bd50a761f48df8850f0ad414384011bd10a1e1f48df685070a0c157811519fe0a9a141cd231a510a0614082ad054a0a7467e42819a46349a137c28707a20f54141826f05020fb21d9cf6107f23d8a1d8ca1307ee2c521d2c7b50f721eec3db83b110d207d42df88f9074a0eca17fc00705fd0b5e592853105ad1486592853505ad0566101816d02b10fee7608ec307220fea1d4cb2110d20ea228fc001112a21bc426451d83f217e42fa43ef96421e543c88a6086df2c8429883ee83fb080c0fe436d94de29c41b7836c8a3708244d18a1c8a33080c0b7815886b707e41ad432d964a0cb416d427384e62c8a28bc6670ee209da289cb130cfa2ec4171450d93962efc4e9450b96361e345d9878a8a132c9428640bd840a02f2283c50b1649140e2818b248a0b1434592446588ca2c8227fc789163513ee3c38b1a89f31e3458d44f58e922c5a278c001109908361068ab889df298c59044ed94d62c82275c005111113a65308b2089cf29a459044e5843215ca084c1091625137e33d8b1289b319e458944d58cfa2c4a269c7fb1639133e3fb8b1c898f081431f44c592ce2c7a261c963163d09c600082708977259458f44b984122872259c20302b112c61038718820b0414589410b82162c4a019c1f7006511ae2358b2088d311a459041a183422c5a0cdc19b162d01ce0018072833b067458b419f833e2c5a257c4b1164512ae2558b22895b12bc59144a9895a2c8a253c2030dc112962598b2289471d1c58b449f8e822c5a24ec21915e900260048afa89371ff458e44938f0a2c6a091c123162904860908b14891f14145924227844e2c72112c225163912360fc85f489171a8458a44898d522c52243c6a3162912063ff8b1c88f71a9458a445d8ff22c7214fc0090aed099623d8481165d012e02585b9162d045614f811519ba337c66a8cd30222117408a8cdd0222334c66a8cdf0d6a2c5465f8cc3195a099464880df192511765898135162a32f46618cad04ca0a2e64886651925045622e828b197e32f408a828b197a122422e848704ca32bc64a828707a20f54141826f07da0a046138b45185112261458cbd08ba2c4c6548cad090e099208acca7195a045413244879922031c649419983322c5a242c9db0ca609f223fc2bf058a07ba23ac0db01ae07ba238cb131016181c176446d962a094c02c8120881f103c0f74467801215da093c1271629118e4d189ab1661118659184b087db0fb461d428b8516331a1ecc3d91f09117e1ec8f8288bb0a2c66443d587aa319a1e8c3d118ed116e58d860508b32c6c3dc878885f739bc17d8e70888b369c3de8da888772c6c3db86ed0f1910b6760898f1d85109e12883f70d3e048a20bc8c7118a2a642db8b1700962c4a203c1f5000a07ca200cde504a2378a1ffcdb51b4e2ddc6d443fd9cde242c73843fb934a2cc21fccaa709b22c821f7c29908d90f060b9846a80c301842e18b1485d72c8c20e829389ae09ca146c2f5078207d2142c0dd045509ce2588b83095109ae1758b2484d3137425a425b8b5a22fa128c25104d2096c58c4269906a2c52128cb1d04a220e458a425d963a08c418c4223963a08c4111824183d2079c0f74229881612fc227421f83ee169210dcb1b0f1a2f143c440818dd61e12038c071010207ba095c6f90f6e1eaa087c92d125607c2072cb1504da2d4c09540b9939a2f844e4400b843e0fbc10d822904c63414120828d050a002c12e826904d633946698ce7192209cc05c8c93192233546698c6318ca03943368b12817331ac63f80b91926324466a8cd318e631d40878687162902e66468c7b1916328465a80b919950a161428c9b05260444658428d852604441468cb5199a002c67343ef9a4634b210fcd411a7e0fbc697821f1a610fbe1318d0105520ac4150cd231a55098e15083ef05163334131828d196d0fbe671828b198e32f465f8ce119aa2d94669428b84c632cc658827304cb095464b426384aa0a1464e425585160fbc1fc826304ca0fb412a43f987aa31a21f7c3d118f10fb61f68b15186e170c61c43ed986e018461c43e99be2001c6f943e39c56001471643df9c72))) (q (ReplayFast.packedGroup 6 0xca077c0f301de13620b4cb150c3a05a2388c86f03e106960d284e88a1f149c288850e8e1f2c7411883168e1b2c8c385c4c109551c262df8b190e0f092458a468785ea1a1a32cce8f1d4e3ae432c470585ea07d442d88c68d071a0c463470392121aa2380c4b7165d1bfe58e824504411bf679a85810c7e11de7a18f45069a3ca479741d59aae07546ac4315964205ac23b83148def369c3e28da88deb351429646e983520682371cb1b0f72181412a46e1963620543da850a85033a8475a8eca84ab2c6c27d8bc309fd063617a83b70319044612a811105011a06118868116351b7e166804b04dd1b766ab87511ab11b6e6ab81c71ab10e7e760839f1d851b6658b81f30b3e1b5e02181a08dab2c5405081208da70a8415846d19afe361a366c12f16291af66d387c91b510d8676083611d851aee0a3811d0975047e1a7811f06e91ade47c8bd511f51aae2df88f88d5316cc54e86328d4f1b9c0f846a5963a08c418b414996361edc0a446a396423cac1a6857b1e663d0c31f45979dd2165c77546a19c1a218c707469d846a08bc597469787620fac17b85bf162919662b985930aea3b842bb82c70cb119de3da86768cff19fc590468b90b2231c0e4834e8d0f07d414688590d072eac46245eb8f6e17aa340c6f1162d0eae1188b17046e0eac58d4105861a181c0824149963608dc11883ad0dda2c5a0a2ccd519a605140a481f28cff0a5c022467d82fe0eb233cc67916291386270829e8cf707d41728867130919e612481208cef1eec59846759d723b3a339cecf1dc119c658e8249044119b6123833c81130224597466b85ea07d443388fe8cb315ec78a863f0cab3c84320cf331e8518fe2a483dd041e152c1508053056118f631e8b1c890f03ac07984868c7b08c41a9463b8f7207d231cc7b9098d18de1238b148c6b361c6cd463391822f4446146319646135c0c7462f8f721eb2316c60512d518ae37684928c531ee430a87ac8bef2c4c2d888c10bee03cc5d78386871b17ec24640f78b66230407b838c82e306140b887ae8c4f2184173c8bf01de231a08ccb1f05ce0b9430281188c4b16c435783868c470b940fa88590989188659184c106ad187e26082688c1f2c7c4308ac306e9183658989eb0b6a182e58986071032137a304cb1d045e08fc11245f9958a2c7a2c8cb1f0c0a16422fbc0f301de13522fac493023a0eb22f9c1fb03fe095a2f8c8090bca20022f7c3f909ba23d2215c42b088e14122f6c1e503c616522f5c6f90f5d068658b819b16ce06820a5c14d02962cba10fc5ab043d17a61f580c5077d179e1bb847b01e61712180c3011641179638e871b03e1178e2d6821e8bc305bc25945df963e17fc561859083fb1c6c0fe4591963e21842c845dd9626180c35682ec86f71be41bd45db83ea0bd443488fe8bb30edc17a85d78dde13ea2eaca1f144207c22e9c85509e1174658f860509fe051c25d45cf897e12aa2e6c6130b971ee42e4c7b1178e1eb228fc8530a3d16ee50f85ba8b8b29cc53a81f48b87215428f45bb90ae147a207c40d081d033e01e80cf006516e60b0819e80db01b403585028b4f2c9429a85030b4b07940f181ee8b4720a440184d28b4308c411e84d2884305b4259441f8842107c0f7459f837e070c0f9459d848a08c41154045808a2c822cdc1c3033900fe01f80328b331964246459793da2c7a2cac2c9059607ba2c9ced11d6a3a5c7504591963e27641ba458f9e363cc22c6cf1b1e590b0e7888eed0585162e7638ed88b133a7475b45879d3a3ac22c2ce751d15099e1338e5e8a8f392c72f43e99c9639921efc3e907bd15166d68dc28a8736b46e445419b06365a29ecd831b390c1e1838d72852b0a546a745399a6a353a29bc2951a9114b669a8d488a5710042a38eda88030f8c2a28ec887c70acc2a18eb285670acc2a08e9e85670a9c29e8e8c854f0a1c2008e76850f099c1f18e6084cf099c14382a705663852133c2671c990a1e29282870a72376a292c5230a6e3712291c3f70a5a36ba1fbc3c70a5636621e3c3c70a4a36121e3c3070a4635d2183c2ab07ee357a155c2950556352a14ac2a3052a34da181c3071222245c18183c68433206c10c89e915362b0457a4583955a1ca22a8cadd0ef50f6e578876487b32bc42e443d795de1b4212ac2550aa10a0612a8cc305020f6c66d42a384aa0a8c1eb8cc48307060c1ec454d830615322a4c5490a99160679c8f488aff3cdc7a4457d9e723d1a2bdcf371e8d15e678b8f268aef3c5c79245759dca0f422b9cebf1da915c675e8ed48adf3afc769456d9d7a3b4a2b5ce931d5515a674a8ea88acf39ac74045659cda3a022b1ce6b1d0515867368e828abf0ad472b42619b9e09822aecdd104c1156e6d28db88ab3368c6dc45579b4a36ea2aacd7b1b1d002e0058d6a8aa7002c6b4455199860a8a12ac55104aa32622a8cc95195d0a3e7cc828e85633e5c14742a99f323e72150cf971f39045608a8d52850704546a8400b822a002c6aa4263850634e208ac55105420ac4154811504c6340a2a8c2831a79153e1418d3a851f3e6c147420f9f1a083a1eccf7d07b115367bd83d888bf3de422f454b9eee117a0c1cf55030515267a9818287db3d441f643dd9e9e0fb21eacf4d07a90f4677983d0858f3bc416340a59dde02941ee8efa814b029478345479d8a) (q (ReplayFast.packedGroup 6 0x2c5c40e8b1a8cc7031c3318b148caf165432b483590ca20d22e8c5d116351fd64268b1a8b7316e458b405b8182016a1c5c38b16351c4e40587128b47168c58e45998ee217fc2cc451f9256147a2e1ca1f0b8500fe15e803e8b9f2c8c15d85ce87832c8429983c08e5b01643964479893211e22f0c7f51639107620e85e08ec71d8c58f486d8ede1b9c38d84a68b7724ac2dd47498e92356229cc54f0a711fde3b587f690d7106c20e81ee90cf16c4462486386fa09c242ec6e70925195e44c89d913a1034e4e8835f062e195c0698b1290b72c8c1708855897e12aa428cee1058d213e37584a6909b1b943db84f88827104c20a81ee90472c6c4118492846f2c6c40e86f1104608da3fbc5ff0fed037e06a80d903dd031e06380df1625212e58a8127168e03e2424c5750aed1cb6060872c908f0aac18383350db6350a422cecb10871e2476e80a4806f355c01b8d588d6b04e435a8b14828b2c4c1768ba7070d008e011802119aa334c0a2813916261d5c58a48419062272c4ed8b1e907f20c413e89d9163d20f622e8bcf099d19ce75c8673058d20ee1a6811b164120e6737890b1ce120d62ea885109e120ce7378b891ce1162e2c582c2906324bc58f48298f8a00d64498034904b2c942478b8f0a0d201e58e8827100e134a245cb15140e122a2fcc5f916351e363c686571926044465f8cbd0eae030c65382a28f1b2c4c65480c719261e32084c1091625208e5e5839a902b364c2228d9b1b611d3e58b85b50e9d11a659084d708d22e0423540e181c21652409cb1319521e32407c3dd0cab1e1c32a48059e860f723ffca0716291f0e32b87c28d2f1a5c58f47fd9636206421d47fb96361edc12a47f9926224cc0f847f79266186c2464265826204cc13282de8e0312f438043ff9b6e0ffc6c98d9a8feb089c5ad82208def07bc1c080328d7b1bdc35e81f48eef276c4e543059e763cf41d383048de7369c3bb8da883bf2c5c118819a83bb07740ef8b2e82c7058c3798b168f9302fc06081ee88f311e424b8b2103e62a0c3e447e19d9e3d0c7708f33058e1f6e3c38f20893b203454a849c88d72c8426b846a8faf19a433381f0824704845ac81228f9b2c7433487cc80532c742f280288f9b026404987cd16391f56050837e8fa71bb40fa47d190161f3e30384de8f9b20242f284ce8007000c1cc81f288cb05bc23247c9800607d23e3c87109e11f1632987c393be272a3e0c2510f5d0c6e58985b506351b3632986610d9a2c4a3dfcb1702c606723d9c26d00ae0482018c7a10062020c0f940c7818e199458a47a587fa39e23d1c8c705ce07240fa47a1962a04b404b81268f3b2c74068870e8f372c940f082da891302841bc43898d5a0e2223dcb1508f62ed42444799911a277c4e64793826204cc597416782ce12ca043c08703e51e3608882a30e8232f232ec65d0e3a17042f147118e220c7237eca070cc2272232cc20703e918e631c81f48b2f279c4f88b30859b0b3437e43b3859a165c1d98e7f1d2239e432c426384be351458c8b171a621b6c1318d4d1ac11a8e16686a28c7f0b3431f45758b2e15d2161c3b30b2e0b0a1eac2cd07a902962cb80a48a9f097c2a743df8d420f7a156c6a105590abe35082ae8abf1a842af428384be0a0a3c5c25f04c50a56137825f0529045612f8114856709bc350825f05663ac2143c25f0d4209bc143426784de097c350826687ef097c13783f687c709bc350825f07c50a9e137825f0d420a9c745453784de097c29b452584be09bc292452384de097c2918dc2860f097c13783068557097c13782aa8547097c13782a28223097c1378110878f097c13783c71b39155600585548a930b342a44183859a060a2a6c2cd0a990fb616683ec87bb0b341ee4579876615e22bbc3b30aed0b1e2cb82c687a3165c77383d08f130ecc789478787663c523c2c64b0c9e07c23c1c863163d1e0614b83788ef7214c1ba47778faa1f440fa476d96361d9c3b2c7b904350c8659081f50b8a21a40db429b962e08c40cc410b85360c82084c10b168604223b1c4c317a212ea3b0cb15018a049a181ce6f060639c23aecb2309ba063a34bc9db0d2d0c361868b1a8eaf335435a8cd28eab2c743a9c245044d1d3e40c849e8e9b09bc12f8d45060d1d2e4ff89d485f70bec7318e471c9d1d266ab86db0eaa2c5a3a3c2cd1e6a11dc2c0854d07ba1d0e107854b00a61d1236fc7a917961e9a2a9c76d1635002e12f85530dbe350c208874300151b7e141800a88231b6c69743b396463c342088f0e84bf33dc67c83b304be2c6a1d9c163162d0b361d98b2284df09bc36f8b130b6e0b32350c6a1163d1d167cf828e8e87098c08a46238c462c7a32dc65b0c2e1232340cb1d018609243524237846e1a04249410396361ee422c81030f5916e60df85b88c7b2c74061863c8e83335409a8cd2834b0694273473f80b2281c58a47338cb6197c0f8468b8d162c7a02dc05b0e5b00f4019472b96261abc2d88625175e1352317c6130c5d18963128b128e532c7c43186978c0e0dd21c5c717175e175a027cb1503ea16fc1c540198032013c01943e787ce0ec417a86970bb51c6626b84b486b7185c1ad45d796361edc2eb471796361edc37783ac8e2b23040dc88be8e27208418b417d892605f427f462b963620643154169962a16fc0b440418082) (ReplayFast.packedGroup 6 0x14442948506922b144428a8b2e912317e4561844e8bfb191c50189d08ad317f448f85688e8b247c3a240db923e036a351c91f0a561a8a423c91f0bfa2242063c915018e211a052c5fd122a031c05242a58bfa031c48a82a484c317f448f8260859b247c1664747923e1d1a1d9c5fd123e0eca3a6c915018e1d3235cc91f0d4518fe48f863e8b0b17f42c2456b8bfa15aa053c5fd014d0a560638294856717f406389150d720aca133c0c7122a099a1fbc0c7122a0fda1f1c5fd122a031c35c83e28a6f031c29b4525818e24542924523818e24542914307818e245418342ab818e0aaa088c0c702210cd648a8334878f245406383c68aab24542aa400b922a002c6bd8d90841f247c1074053923e014a4aec5fd1d1d256e48a8d7892b324546bb49538bfa3a424a8c9eb0b6e137a4a7c9eb0c1d253643485db175a23ea4a4c0e90b621a124a1ca0d0b8223d2153c21b054d0e8e59285110a4e1412077c0ef05ca07d40dc84c485fb0e8c17e832e927b2c942828b73091d24ee32283890d0924e60de891c8c771edc31d488582ba12ca153c4ff0a1617e4442408f82c6124a044c4530112113c0478452811b2c942888505011a115a143c9150bfa031c143858510660a9a3a1c91f0a9a1d0a49bc007165d24d66d98d7f0a81107e10e80c9019a107c59249338a82150e2a1829c9263281c44f4927962e0124493441f883e14c458c850705ae146459184d7087e12ba493cb1702ba13340cc43f187e20a7a491c43508dd248643088e2906720cc72d491f923e2c847c38ad91f11247e7c3853f1f111dfe6d083fe8cfb2474171c2ed17520b8a0c2c1850cf90cc63bf847109be03b4198491d89260cc427f442182ba108248bcb1f10b223ba48acd6d0aa635ba489cb23099212aa480cb25064a14d41c7cb25071e140a44ec9eb11390ad676582b4912f1f6c7994895912a225c0f845458a8a0f7a2c5c5870b1523f643488fa848f091c11880c3045523de2cf81610339204e0638b15197e1d0415542a39646102c2e7428b818e0a8c40940c79922324c14580c7162922966c48d9b114923c63c48e6691df2c7c4f5860707410e3e5cc838e91db1dbc3b881f089872c7c1d08be1098523a659184a885470a8c0888757197d239e591840b0c41238e58f89d9069d22762d588c48953132425447d9847a1f642ad44659642107c14c84648a33107c28c489b9136227426f48db962e00f40cc4659873226a432c487780960124462484d82c6208a350ce7d036a39bc73888a71c9e24443798401853a36c46e342b590863c72137c1630331097e22c884c814b1ae4052825f0d4209bc2008ede853b1ae414e42a58d720ad2130c6b90aae36841308db50abe372c2b382a5014e1e242b68e67109239f42bd8e9110ee18fa1efc6b907bd236635c82a48abb1ae42ae48d38d720982143c6b9050d099e35c8266854f1ae415348d18c8e277c4ea46598cb207ca144cb15018604d40934271851209c206dcf29164214ac79982cd0b023c7431f8f1906ca3d0a019c0db00b200ca467c92f163d12b626084ac80c70e0c0318378919b0d642608715119716d458b48bd85ee1c242ed48b38582195626e81ea8ad3393c73481b50ac23a442b48ea50ada3ae44248ecf0af6214432a863e91632c5402f8678915f281c33089d913991d167508ebb0ae621242bd8549041e1d14029854b07ba3d0c79987db10a23b3c2c9842d1d591b466da83ff088a1b42455cb1b076e142a1a3c531068d22a658a805f01c91f0618b81790f811d5617a828d0b6618ca37fcb1d0eaa2d6c37f47599aae1d646ac48a79cde245c73848a59b6635f42a048a3964213a45f284ee913f2764446835e91231ae47948b210a7a36c46e3829d1c9e398c73c8e8f1d423ad476588430a563ccc2c085410a8a0f7c2a385850b0e162c78f8f2f1e8a0f740c1820f0da6014c22f83d50b1b3cfc7a083651e321632444cf3b1e7a2a141e147338e6607c444989d0910f13d45d584a2910b113c0b1c163163521fe4ec887e910700140fa4077845212fc03b8456910308f4249487f93fe0492253c6fb094d18de31b822090fb2c4c3c38ba70bb91b1e4128b1b0bf21a5a28dc6c30a351b0636086c7023508de1188b17158608da35fcacd0f761eaa35ccdd5047a374a08ac1151a8a35322fece871d0a24bc58f43c39e7611e479e42778c9a09da1dfc6b90d7e07d2080c10102aa07c20e2c3bf079a0f0c59741c1838a0704597448d8bfa123243dcb310f762af427f473d8e761cf424948798482104c25948779d4a3d0c75c8f331d9e21443ed48759a6214e458b8d611ac61b6c6a1852c90e32c74068823102f32c740bc83168eef043c3bb486590621ddc58f400995a60022336c66d163921360be81f487cf1ee43db83e690433b2c766842d1d5a161a3c3cb130c061ab41c345d99e7e0fb22adcb1d06322d7c11345578ab6155c6d38da91b3e2ddc6c9411789aa045c26f4579962a32f414581108aef176458d45758aea15e21e8c3d10af10ab61e88576853b0a7415642838506359208ac1151acd15e63c385788a571e1c79142c3814a3b1c76f42b585861a84137825f0a550abe15786a1056a396240ec2af1ca91e261578e52814b02943c442c79dc60b1a324c0c70c922c52332c0c70cca2c5211ec81d1636208411e8b12903b)))) (q (q (ReplayFast.packedGroup 6 0x2c5c1188926941711146d849ef962e08c410086d8938b3b042b445798af20a2c3408ca68ec7335409e8cd289cb026c4e243039d5a000c1818ecf1cf221444ae87db1d4227bc16644cb83361efc52a445788ae2d9c2284031962a02840e4806100610a7630289af0ec50a062fc8374840f159c0538d931b3e11146da8f191e522c847568d87102a373446c87891cce39f44a98ea51d7215cc4248a0b1b8e3cec79e829d150a126472780031cc63b3c73c8851050100c61bc80310216081c17a88fa8477132c28a823a879b0924115423b879a08ec2724089826204cc04482de95132c5458d8b171e763cf41d38a85092a125c24c87931456212c11e8b43012e0f0c2cf87b90f7e142a543c2df024d084601e821093a7216448188c4827f334c09f89d294ff17e449c4a7d8c761e543c881a494f317342f581f494ef3c641d94a7395b229aa536c3fd141521ee2fc85048dd321ec58d421184221ba2535cb25064a0e3a52fce631d9e39e44288a5e878b3cec79e811b0932125c1e2404b962e012c0d040cd963a178411280cd048129a62ed897511f1299e56c85ea93472c741a9855b03ce037a4b5c123162907264d18b14837321a44b381c9037225aa532c23d063101c659283251202169c0f2807094c72c940f0838e82470284129812294c30ec433c40af816a02bc059832094bf0f44140c0db12ba0a0442147439e661d1c2c08f1d1e320d943a14a5b90a21f6c3a34a578a563cca0e8cf3b1e7a2a040e88b3084ff018413f47458cee27f41d240539d72210c2b985931e3a21244288f2f0af6014a15ac7451d42164c79d8f3d1d6a214424c8a850fb6000c15a874694ab08f4411484f8ed2213a226c45317321132529cf3b1e7a2a1424c830294a33ccc16387da949f02ec26f476b96361dac326825f01db03b426f408982c20222526c579051618f46534a239a622c5c58c8d450db6288a523cb1d070209723d2c7a512b9291658e80d104b928fe7318a2c829b33540a68cd2932f265c58a4a359d823b0c1cac395073a2cba500ce5b07fa2802519cdcb11b128c63b3880b09a51e0629881ef05a21e02517cd6112b1196e2ff865a945b39e44ae46118092077a28ec6110a3928ae58a86d905be26b2512c9d90fae09f2511c52d0669012e0258049117d271632687768cb71dac32d41dd9d823b0c4c4839d072a0772146c9eb05190f564e28f3c80a71f6c79f8f3307aa3d0c1ee8052943b150c2b449f19d5a0c0c0018e7d0ada254c4248ea50af63ae44f84a1b866a362250ccb15197a1d5c1e34a1787a2210c06d4a15866a1502509cecb0cb33b04761839f135e1962507c5410a89282e7568d9f0da2372c46c87891b3636c42b28e671b8e39f414e89531c9e15ac500ce63076524d66c4893493e715ec4c489f18fc218fa4f1c7db1eea278a49acd93102a366c49a49ef9e3a0e0e75a8844810f371c14e40638706018c04349ed9d7215cc2c9884913d321442bd87db13c73ccc3a1cf4307ba1d0a4f0ceb9108615cc2c9885113af0f4406d49d382822cba048c52701220e0a292c52507bd273e06b809d024127262bd87db0c83190431f49c5892e12640f9428d85ea0a324dac5b1118119ae172866b03ea0bd45ea885909d526ce7518eb510423a5a4d8cb170a2224540e082390335213e37d884e935b025c425403f80b2030401f497189fe13ec11e89709357090c136442183c610821cbc6ed10120d7425185ad030223b428542fd872e0bf24d4cb210df22a1427749a78dda142a4d2c4f705a201ac22749a38142048a174c5f91122123c0ae82e8933f2b0455e8b308c33178c0f845998c3216623e3c5470b091aee42987c68d172c6c30286bb04a918ae3b4876b03e117460918b148b5f1a2c0fa43d396362b0c1e9458b9b4e1ef46d443939636206431585d103e904de74b858a817b04dc1c980bc8a2716bc3578512933b0c941e585e8811f115c22985f9011d266e54184ee8eeb2c7406e867085b70c9416d43a190c20e82246c7750919266612885e0932b265458d4865864a21924cbc79301c9265656189938de2208a336c6530c8e19b458a495f978e257a4c8ca0713a103b607682ec835f06bc090498f8c0e020656180808c730b9431c494f847a0a9a30dc2410a0517664ed84de891b186c246445f8af61f6c2ec40f58c0e253a078c0f501e1014e0c1845f00a526261cf81f307333b041cc8ec292bf02bc059898881e303c40cc48579cb639440da8e6312a61e94752895e8bb33ccc78e8f431e5e17643a140039d823b0c1cf800306c113c642b886f09e1262659085c509da0c0443486f903e9257e75c895d1d9e3a844af428d8c6616c41464387840a07d20a2c145070e16dc0cc494d929a07d24b1c963163925fe133858492fb281c19b497b925e19244e88a070652037c58a49779d820e5476149758b6203a426c497394f62a04598497182c6067a4b7c5bd03e125b632885ab09bd22f617a88bc92d307c442986c68c2f185c1bd496791f62eb447f496595860e2a4b1c22d047e089a10fc5c1043d0d6e3b5835a862f2c74116823f062d258649289ff13a11b4e3dc87b70cee243c0fa4053841e014c369458d96423ca4797858c92bf3ad44288ecb0fb6210c7998f1d1e863cbc48fc54d1e7e083c1f686d30a97152c02945fd93b624942fe4529964a) (q (ReplayFast.packedGroup 6 0x14d432f841505a2289c1bc404b96362b0c5728b231632137444684d71642276443083f9162e012c14d87670e3e2c5c57783f913b2135c446829b0c5a136c2688583075e03141928b1704760e8c3c98109061a183a38fcb150cc2281c41689d50b9a00245738583075e0ef425085d70e2e17ac11e8803159a1c7c0824a8f940e20b42e684a0863f198418f4a2780fa169a38fc32f10ed128617a84a10bb518b63b38ac310c2181c405838b10461db414682f5144e231405785b104bd160e26084aa894316fc17b429b963a29140f381e90b2a1c32025cb2307f22c6426e84d7163618b475684451a621e2c08a800b1b2615645728f4b1642170c44683fd1cb62c5c36d89d91dae35f46c58d9f1b6a012c44f8f75140e27dc5028b15197e1d040888539145e361c40a88d9055e159c2c18ca9018e15042a1881d1cce39f42b58adf0cbe128438f89cb15ce2bb43b38ac310c22c5c0f381e90fbe0b8438b845b05ea21dc463829b151e2a52576cdbd0a8a39447318a2d134a3ae42b9859310a20f4406d8843020216146a2826695bf137472d83fd088a364c698878b022a362c6cf8db50016156458b86db022214e45178d87102a236415785670e82031c2a08543103a399c73e856b09ae3dd41fc862d1d5a3d2c1e68dbd0a8a39447318a2d134a3ae42b9859310a20f4406d8843020216146a28266952b058c33b83ac8e3f111459087d71a8a213c29287ef1ca236f4731826715bd197e26084aa8b07227c50289f70ece2b0c4468b1713b22184242860710160e2c57384ff0eda208c17a86770982058c43b8a8f14de08340e3819c80972c842e1888d13b2218458b8b1d0d0208c458a850d140e10844e880d30e66197c12881a9109e1da42e6871f009622f42c18a950bd62bcc5698aec95a33b2c16343cd81860f321c4cb130eea0c6458a823d07120b8a471cb130c0e27643ba8b1508421c3416483bd14ca2b4418c462d9586223459089d910c227fc439862d11c52bbe15d891295d7040416348e391c623fc37c82f495cb2c4c58d80f4805f00bc2364ae3876e105a438c81d1ccd05e658e8231048e05e443887fe9413181c405817c8c5b2634316400995d2282400447b1976e1ec2554c6031551299658e81f712da090453247d58a6a1f523ffc6650ffd19be3038ac313b22184328864d03e21bac3b4808109f619bc1db88c49323191c4c84ae18cca037c3ffc7ff13a12b7e516858513c3269408089e095bb0904118822a95b71d9c31d850a95ab040449b47e98fd2142a49ac6071016208a1f4c53d141503e658a80bf01f10ac63b3863b0f1d014e6988ca7051614e458b8b190db628bc5118d93126a2b5404385451c9e151c1f4895d0b0a2694080805285430a84158495f8f7e124a057cb2112be02ba56acca70516288c6be85408f1b2c74145878d0d4a329a568c1f1047a1da40404acf9c9e2b2e40a8086877f33541df8cd2951b2c4c4f585ab0fa1263e58d876f1016263a1e6c23107992946088852c942f399c31cce7d12b505a63038b150c3a0e2431c8b15141a05a42df8251142e11ea507c325141d1d4e3a98b1c8ad33cf42b4428584820a1250ece971439052e66a814b19a528c631f8ecb14a23d0a507c5310a051bce516895d114e151c379854493db2c6c6be8445141d2796723864a939f269475c49b193fe227a07cc09d01f1254e1e28f4291c72c8456b88731145223e4d289ec90f33aec76748358142212a325c3e907fa28b2321c853050115764ec88e3098b2ecc262448d8c961232232c6ef0961004e009800f08c9146600b801310f113960f380130a31087e04984e48153223c321821e813302640548834855f157415748d391a60aba2afc55d0abd0aa6469855e841f083c15442a1841e0a822b5c9530ad526964a98ea692b7254c75242838506256a08ac11512b523666e688d892b3358c4ac453f8a7e2b64590477d8a2a26c23b5c76b162505160a28b12872706f41c9467d8cfa2c4a077c0ef163d0cc63be833086d70dac79d45018a022692345c68b163d25f64ef897c92e309544b8429d853a2c7a4d9ca31163926ae4e78b148a27144c58944f1943e13c24b6c96d162519b6332866c848f0784123495192a22c4a466c4bf119922ce4598b228ef3154c3bc465b951a2c72210c92d0cb5105620a8420909f2884427435b8bf60d6a07ac0f5163d1f662a987d885c70b8c589451b93ca146a32ec88f0cb91dce3b98a210df607f2080c9b3163d038e071810080e7010c09781c300a201ca3a5c9d90e95124658a879313562cba044c13102661e4c04489150922115a3b0cb150f261d82564c80b163527a675c89e892e725cc79e4ac7962627ac3e885ab11d92b1616f826c8a470f542b4408181022c6a1efc52307bd0f561ea8f3a957729ec79e49e990923b3c4f44ab99b7a021a55bc76710012ad66d8854295673cec79e8a8106d73cf408d86c114f60daa558ca3709251f463e88b12955f1bec3b487aa955b193432881f095571be417246418af61902554c98d09892a9e19a853c942f1924110493790a2285a026cb1505be085c12087a101ca01340f943fb92ee24dc1fd4aa1962e10bc21a8a9f833e2d0c0ce4a9d847a0682131c26312b121d643a895892bb39ec4ae4a8d8c8a20b45184a8b84a2126a52ac2df10951ae63ed86b8924f) (ReplayFast.packedGroup 6 0x1ee41db8e4f1cc6014c03f807d01220ec453440919d5a28b473e89a51d72164c4288573109234c458b8091165e04fc4bb80c7108e3a5a029cb1504920ff473e84451e52396c120805906620f941828052866339f42228f290f660f0c02943239eea036a17fcb1d162e005c0ae81e7110a268c0d3823d12a2067214ecb1909ba2c5c20584c100622c6c0268b1d1626181c4f584d70956226459083f905920b2c120877505d22c540dc83bd0c8e1dac1c4404d9632137458b804b081613040188b1b1626181c26b84ab11320fe44058767054e023c14e82ff136212342ca83b7164221cc47f83b10d6e018456b8b1313d6181c3db87b9009a260c4d582510dbe0c8c4398b130c0e2b5c4f586df0f5a18a452183b70cd625d447d43238df60ea435d896f0c750bfe58b804b00620a7458c84dd0816130458d87671626181c40582a70f761edc1fe8e5b1a621e2c08a8d7d1b161b6c653828b0a7228bc6c38da107fe002c2ab881511b20abc2b389eb09ae12ac44c8f4b1e522c8478c8ead05fe3b5c1af87c50ca60c3c5028ae708e216c47ba836b14fe0d844128e97014e15b4424857b0c7e3d0c79987db10a23b3c75c895b1cfa399c3c4881d1c8e021c15e82b90cbd0bfe1fc84dd09ae2c8444c8b1313d62c5c20584c11636181c4058767054e1edc3dc83b7009a2c5416483e70b2a11d404e884b0ca60c3c23889510b6204f435a8079080d0a7620584c116361d9c589860710160a9c4f5820302ba113c4488281037a208c42987850661013658983230b622532018cb170982102c58c84ab009a2bd401889b108162c5c260804d05fe12aa026cb1909ba135c590803110e62c5c260840b0956226458d83f915ae0a7458c84dd162e012c20584c11636135c590803115ae21cc255889907f226c40268088853b1a043528b1504a2283430e89670dbe26144848aaa82f709041e64089962a03141f58088809b1d9c30e882d12ce0edc3d640319a8a2c5c02584c108162c6426b84ab11323d2c26e8e5b006201fc1928a95144605ec44f83b1140e2c54026841501420b443e4846c809b34c43c58115162e35f46c586db1a9a28bc6c38da107fe002c2ab8b1b0a7a282c46c82af1b2611142a08543103a0c9476b8e971d5a3ca458b86db0816130458d8f190ece227c1d88a07162a1d045508dbd0462030c12483cd0b721e84280804d1eea00fc00f83991c8e148a0bdcb1709822c7435282310352077c0cf803d15ed00c658b84c108162c64255817b15ea05ec29a840b162e130458d86d716321054255889909ba0fe417f889f0762281c58a82530faa02841bc807d0f9200c414e4af782ba0b4257acb1d048a1a9217fc2c9059601c20bdcead1a621e2c08a8b170096102c2608d7d1b162c6436d8d451a9a28bc6c38da107fe13741fe84d709563d2c72d800b0aae2c6c78c8d93102a111446c82af0ace2bd458c84dd07fa396c698878b022a2c5c025840b098235f46c586db1a8a35345178d871b420ffc00585571636205446c82af0ace11146c98ead09ae12ac44c8f4b1e523c643b38af700962c6426b8b170982102c25589d916361d9c44c8b2109ba0fe41da83bd0112281c4168009063e173457384a10bd60dec56c8acd01460de408589670bde0cbc344880305fe05ec4554af79dae227c54a83b1140e288c58a85410e82150c40e8e671cfa15ac5508dbd0462030c12483cd0b7228ac3d081e903ce007c42d83d51c8e393c7318f7507652bd658e8dbf0d021a941188087197a06a42dc881d0222077c7338a23009200f40218e7d0a82391c4c4856b0a8a393c2b685470c9616144d281011d72164c15682c715e63b5c4218f7501b52bce164830c95430ff4698878b022a35f46c58d4d145e361c6d083ff0016155c58d881511b20abc2b384450a8620747338e7d0ad6227c5038cbf140a27dc76b8d931d5a15147288e63145a269475c85730b26212442884530f8a32a413385850202210c7ba80da88a73ab45168e7d134a3ae42c988510f1604546be8d8b1a9a28bc6c38da107fe002c2ab8b1b102a236415785670ad615cc42484451b263ca45908ae71eea0ecc06d8f3b1e7a210c53d8a8102022cc433b85851006099c15386071951022658b823b09b61344260840b162a0224425809d0b2a0574227845315422bc60d581a901c91a9658e86810bc21a9458a81e903ce1994503865695df0b241de824104550d3e1a78b1695db28bc6c347e18af63a8431f8ebb0fc12b964ed866d12c101e658b816108a601e40ce4adf83ca078c42d4a9582220a2c65f8ca91463276c4c84927963a2c5c11189270701289e3038b1294132c6c3db87690dca13ea3b5c0b5163a276458d84c108160b2416583bd061a090418c822116260ba4539823d04a2181c2f5896d0ed61da44b449d58aa6140a3d1ca0916351cae1568eb50af628c238fc60710160a9a36bc5f91279197e1208dbc8b072264255451b96362c4c30389eb0ece202c32284930e5611c40b18a7f089d077658b898903ba1b5a1cac9050a350d3e7608ec3073e0e641ca82390b721b62186cb1d0482291209fc13f19a90a6e46c82ae82f3047c3d1834e821327ac1fc82bb0c59012e591840b15ca2c8c58c8b1700960424192858305920b2c2d34109962e27644468179113e281c58a83b11362094c0e480590142))) (q (q (ReplayFast.packedGroup 6 0x13447a582a3057a0ae44938ed70482329c4b1848f05163a5c48a8a23014e20e44bb80910ada39f4728884912b60b4c7318a011d7201e479d8f3d150a0c0a070ce471c9e1a842b580e3144602440278ed71372027c1de82cb044607dc12082e91626043c1108607141209443b480e081e72c8c0188b2481c72c74088878d049232f2070c249117a173458a40bb94460242040ce4707fa393c73e856b1401013e7568e4708ae192c4e7857080870f9c58c8b2309ba135c5908b17125624b45f080430aa60554071810f0e46225405d80cb0e4a1c9c1ce83db0aa22c543bc8a0711f223d423d8869009e03cc58b81c703a6062c3af404f809e09441ff404f962a281c23d80f31796122c1bb85e70f3e11940fa404387ce2c6459184d7162e1b6c698878b1a8a35345178d93022a36346cf86d10016155c6df8a33055e137472d804304a21e345118091114a021c40e8e511cce06d42b0856b164a2c5c58e8b1b1eea2494756892b1646102c386804f057a0ae41208927044e0884589823d0cca181c040404f963a2c8c205870d09822c6c7a58e4705fe192c75189a51d7615cc22b8ed70f3a027c236404387ce2c647ba8b25124a3ab45f0892d125e2c5c36d8d310f1635146a68a2f1b2604546c68d9f0da2002c2ab8dbf14660abc59184dd1cb6135c5908f4b163a130420584ab163635f444c8ac31b0e366c40a8087103a399c2b080430196043c2ea8153015e013c58d8ac3164a102c58b84c109ba135c590824903521c2458a863b0b9a281c4b88407144d013e3c681031446391c0488e4f0d420bfc325856b1d46269475d8573021a115a021cdbf162e1b6c698878b1a8a35345178d93022a36346cf86d114662c744928b251646102c58d8d7d1b0e2054043881d0016155c15784dd1cb6399c2b08ac3098212ac44c8f751d5a2f8449784d71e96010c58d8b2508162c5c26084dd09ae2c8412481a9162a173450388f911ea065c2038b130716013a021c78d1446024472881b50ad6010c58e8925164a2c8c2058b1b098212ac7ba8ead09ae2c8426e8f4b037e070c0d381c7131203842b68ed702e2226438786810cca2c542e68a0711f212841db85e7081905c6589860708ae0af40b8404383422c5c2608b1d04621e740ef83fb0b723b5c02189890ada115a0d0cb130c0e06844b8802b02e22184571446d859609044714171857209041138221047a1994040c08102e1115e723864b05fe26940808eb90b2624da206c6ef0df212c2027c647009d101e58b8231033e112445e8a670a090f9e1f38b2287ff089c2f0823d1626181c0b840e19646102c2608b1d013e0b2c1208221110a0382086ced713720ef408643fb8c222c5a0d0c1a10f7e22020b8cbe1149e043a081cb2309922c7458d8b2109560af415c8241044e17841108503047a2c4c3328ad90206181c076817087cf00c459243c39cb6364c7238a6c8767218445f43a990c223221cecb1b07132c742a9855b0fb208c43e78b1286b7102c31043318816216a186c23d0462289c4b6428f8f4e0a3c3d741f783ee0c345138a6486472c740f480d504410c5e4b6810e85ff396c1fe87c6821b2c74260840b013e12ac165824114e608843d387af0bd6043445e429d88160e3c0f381e910b50a3e0868170841f243436941d1857626720dccec3073a0fea0d7cd87102905c627381a502e207d20bbc869133505a642488510fb6036c79988430b02040431f858514a63d0a04fc2c9081a12aa048cd9313d901fe06187fe80a70404421404d841e0a3a018cb17009613042058b19095622640188b1313d6013420a8053082a102c2608b1b1626181c4f584ab1132202c03f84150816130458d84d70956226459083f905920b2c2f6859505d22c4c58d880b0c0e1d9c29a809f0a360a9c58a87bd07ce094c23a81af041501fe4c8835f0cda0c3c58a83b108e216c4050802f05a21b5c3b3893880a72c740bb80e10c9225ec572899113a22b8458a83b100fa14d4244404d962e012c20584c1163600c458986071632135c2558899164213741fc804d00a621cc03f8b2115ae21cc58e840b09822c6c30389eb11320b2416582410eea0ba458a835b0372250c0b489a91412115c32181f080ff21fc2fe89ff0cca2c5447f867106a60edc2a9894e80a72c6426e83fd1cb634c43c58115162e012c20584c11afa362c36d8031194e0a2c29c8a2f1b0e36841ff800b0aae2c6c40a88d9055e159c0268dbf010e20747338e7d0ad62c742228d931626181c4f584d7095622647a58b2109b613441fc8f191d5a0a7476b8991162a32fc12480531632013458e829d00622c4c58b804b0982102c26b84ab113227ac26e8991162a32fc76b8ead07fa396c698878b022a35f46c586db194e0a2c29c8a2f1b0e36841ff800b0aae2c6c40a88d9055e159c6df8087103a399c73e856b1b26181c7a58f291e32199406a89d113ee281417f80df10b600047238e4f1cc601fc40f8817012202b4058883b1eea0eca048cead145a39f44d28eb90b26214478c85731092391c58b8b1b088a35f4698809101660f3c06385410a8a151c2c2810110860c8a048cead1e522c8478c828d03a23dd41d9407f96362c4c30389eb12da137c2d8862b16363c6415387b910763dd41d94053862e19c417883530e26154c0f4885b04660a9c0478e470f6e) (ReplayFast.packedGroup 6 0x2b9c25085eb06f62b3456c80a30d2a14142f788f902160cbc1bc800707ca2452016cb1909ba0ff472d8b1b088a364c698878b022a35f46c58d9f1b6a002c2ac8e470abe159c5928031124a3ab45f08f190816160c7ba815500861d9c26b8f2916422c5c36d8cbf022214e45178d87102a23643c48e671cfa15ac0168945129625044488ec31d2e058c2b6895b10923ae4767885103421f6c6548f331592160415388ab0c7e1ee44628f430b62046a016cb1909ba0ff472d8b1b088a364c698878b022a35f46c58d9f1b6a002c2ac8e470abe2c5c36d8cbf022214e45178b25006224947ba84d7038e2c6426e83fd1cb6391c58d84451b2634c43c581151afa362c6cf8db5162e1b6c65f81110a7228bc6c3881511b21e247338e7d001615642af8567164a00c44928ead17c2102c2c18f7502aa010c3b3892f09ae2c8411883cd043a16e400e802d048201f40d08ca90ca62b24303845b1046023c0cb81630762113c2798062838f36f41038e968317102c2c18f4b07fa3dd458d84451b2634c43c581151afa362c6cf8db5001615643b38e5b162e1b6c58a8cbd105a17345038111094214e405685eb145e046c56c83bb1b0e14143d188151d2e145465488d9069e052c15780c70ace150405385430ada20744248e670af6020442b829d031506d658989eb062d06ce4468767151d066e58d8b130c0e1d9c40582a7076e27ac590892b125a0c3c4b681b30b62043c047863b0df621a442c8a83036e13ac0ca89411045013e58d8ac310c2137420585830ece35f426b8b21162e1b6c6c98d3102aa3b5c492892b125a2f840d98ca9051614e45178d87102a013c4168009115e17345038ae709420e9453a86f90dde1c5c2f584b1047a200c56681c7065e21dc0cd404f89ba0ff472d8b1b088a34c43c581151afa362c6cf8db50016156446c82af0ace3ab426b8b170db62c5465f8741018e013c2a082b9057a150c0bd881d1a8a36f473383df04ce39f472885850ad6398c51689e0809f13741fe8e5b16361114698878b022a35f46c58d9f1b6a002c2ac88d9055e159c26b8b170db60554723862d0f1232a473380c71cfa15042b585431c9e013c6a2852483672c6c56188610ece263c405860703e2116c41185770b5628dc4644089859605540218767164a00c44978b1909ba135c5908925138226e44e183b5011220b400485cd094217ac1bd8acd15b229cc051824106f2134c2d1810b101a0cbc4b341a18ad613747238d31197e1d0426b8b170db6031c2a085431c9e013c6a28524832f2c6c3d1860705ea176c4a488f8805b2c5c11885b9003a26241248d310f1604546c58d9f1b6a23643c48cbf0222002c2ac855f1e32135c794802d01ca04b451183d50a822872079cb1b088a364c698878b022a35f46c58d9f1b6a28cc58b8b190db632fc0888539145e361c40a8087103a13741fe8e5b001615641578567006224947568ed71e320554021876709ae3ca459084db0ca62b243cc860710460ec45118163012208a407880f30a2a2a220c5cdbd012105c60d4826c82d3361c1e1415587f22c8a021cb190086135c59140e1962632a4409401d803a05a2054cbdf11dd010e58b8b23164a102c38688991eea00c44978b191e962c6c5908043124a24ac5f0815502e22c4c30380e11586213c430866f021e06cc44e80a90b5628dc1db8b15071213ea070cb1b16322c945918f4b00623dd458e8b1708161c34497892502aa05c4589860709ba0ff472d8dbf0db634c45268539145e35f46c38815010e391c7278e63145a3ab46c98d9b0f1604546c68d9f0da228cc40e8e670d42269475c85930016155c15785610ad615cc5f084c1088a3ca45908f19055a062c76b809f0596270c1de82410ce23514070418b96362c645928b231e9600c47ba8b17125e24940aa8dbf0db634c45268539145e364c3c581151b1a367c3688a331afa361c40a8087103a002c2ab82af09ba396c73385611b36391c350856b1c9e013c511809082e336fc58b86db1a62293429c8a2f1b261e2c08a8d8d1b3e1b445198b1b1afa361c40a8087103a002c2ab82af09ba396c73385611b36391c350856b1c9e24940b88ed7009e288c048417185962bca0b4c01b003e1b620aacb2308163ab458e8b170e1a3dd46df86db1a62293429c8a2f1b261e2c08a8d8d1b3e1b445198b1b1afa361c40a8087103a002c2ab82af09ba396c733856109b613447a582a3057a0ae476b824112c6123c74b8915014e20e44bb8e7d0ada256c75c8ecf10a20f4406d88431d963ad47508a2d1cc639445118090821b39f42b541038a8a111458d40f39ca206d4731856b111e0ff451640e382220a2c65f833b195103866538b13162e36fc36d8d31162a32f43128757050e040416387db1e66160431f8f4302360f143c385dd038616dc54e40799e323ca4590895d134a3ae42b9859302d1010e58b8b230086130458c86db1a621e2c6a28d4d145e364c08a8d8d1b3e1b4400585571b7e28cc15784dd1cb6135c5908f4b163a03cc492892f17c22c947ba840b0e1a2c6c6be88991b0e366c40a8087103a399c2b080e11b7e2c5c58c86db1a621e2c6a28d4d145e364c08a8d8d1b3e1b445198b25164613042058b1b1afa361c40a8087103a002c2ab82af09ba396c7338561163a1c347ba8ead1e32135c7948b2109b6)) (q (ReplayFast.packedGroup 6 0x65c6c98d9f1b6a28cc3c48cbf0222066c6c38815010e2c5402f85550aae0aa425784bd096e3d2c7ba8ed700ea01ac03784f704ae1144121825902f211cc24a8a351e5215a2173c8250a2210bc21f81791e7610742e88f2906aa27120b2c9d9163627d4174816481332c6c2ef809884b70f6c5738ae907fe226415b80f7039e080c38e810f07be04a458a805f16360b4c0cb83b10fc613741d181790ba2095c051817500de1b7c29f850282f30ffc15b80f716360f6c5738ae91132073c101871d021e0f7c0948b1509ba12bc4ec876710122f0412182590e0208240b2851d0bfe10ec3aa412993b22c6c21089f902c903de26e8b25039e004c10183ff056e276415f82c51132188458d876710122f045748ae7073a03dc09489d916361d9c4048b25105a096c240892f171e090416e86e30b5d04a658a805f07f220942fc86e3025205e20e7c3db07fe0adc4ec889915d22b9c23f81f905ce1c7438d85e502ca043c42983df039e231a173cb1b07fe0b1423f836f164a0b4415b82d313b20afc44c86210ece20245e08ae915ce0e7407b825b162a017c1f987c9013a0b9a1b7cb2505a21374590836f0a62141421784ae84b7169c4ec876710122c9441685cd090207d4120848f10b2140c2fc88c70a7e05e448d8919068e072633b87ae8133276458d88090de22184313877315b6096c0e4809903e10ffe26e818e82f307240bc43f983ce01bc240825104ad0b9e33c83f882cb2c6c3b388090bca214c17388bf02ca231a1fcc48104a217421f8c03904190fa66a68aec87cf09643c943df913227641af43db964a102c16084dd031d0e5e1cb8b1a875f058c0ac439d96361bb425181810a150e2e3768ada87131bec43643778c0e0f4a03ac07516490d3e4f585b506850c5e590817308d507360e681f284b7224c12d426d9516048203ac783062e226415b82c113b21a0c03a871b0e3a043c46b835e82cb1cbc2858adb123619da03ac31700ea0b1403d826c80eb137418b8b1b05a60b1403d8809069e2c5402f8075162a0fcc3b3840b058a01ec4048bc106ae10f44128241090209442e88257013a0dda03acb1b10120c5c03d82c1056e0b4c3b382c509ba22641a78b1500be0fcc205878313b21a0c10c80750186092445488b10146027423f816505be02141b783b711ae17243f280b880eb2c541f987671012133c24d866504a2209c41780750ba2095c04280a302ea0dbc35f832e84db102c2d3835705a2110c136416582b6059428c437780de11fa1a7c76708161984416848104820d5c21e8824862f13740f5430384a60c2a174c6670fed0b4e589860706350ace3b7885c853b046417284c484db078c0ac426786fa12d2114c19b044f10445174197962a017c129819684473d2c1ee420782d611aa0fbc77303e1077e3d48bcf0f55074e54c81c997c224b4087803504b5071e29783f0836f202447684ce83431324134419b8a721bd44ac4075962a01d45624013964214c40094197962a0fcc0e4418b95763cea084cd7d1b0e0fa458d41059016194c26740f3926a2c6a063ce5b0ace158c7378e71114e399c48887890d7a02ee6d888d8812324fc7618e970ada256c4f4408d89da2f1c0db402d805a2c8a044c789142d0206733807880fb02b437782b080f33ab404040639626193c546404f81461722016cb17098200b2021c71f163500b658c81550086135c59280310816160c0cd8b19164a102c2558f4b1eea05540218031005a013c151809f1636135c26e840b0b063dd402781091952391c58b823b05962b0c4308767125e2c8426d84d102aa24945f089c1077a26e44e183af1d5a0e8c1a78063105a00242e685a10942175c38b85eb020a200c4068acd065e105a031c4dd07fa396c58d84451b2634c43c581151afa362c6cf8db5001615642af8567162e1b6c1458539145e361c40a88d90f12399c73e856b0ada134426d814b09ae2c5465f817b018e36f404880871a8a394417f864b056626940808eb90586164c16389d6805b2c942058583095600b404f8089163500b6592840b006224bc0468f19163213742c184ab1e9605540218b1b0ece135c7948b2109b6134476b89251d5a062c0168b250062249458c84dd0816160c0aa804316361d9c49784d71642136c2688b1700920ae415e8063105a173450384a10bd60dec56c80a30d2a14142f7877d02160f941bc4063963213741fe8e5b163611146c98d310f1604546be8d8b1b3e36d40058559162e2c940bd8dbd14660abc2b38741006224947568ed71e323dd426b86db197e044429c8a2f1b0e2054043881d1cce39f42b5806312823b0c74b856d12b6212475c8ecf10a2036c4218ecb1d6a3a845168e6301763942031cb1909ba0ff472d8b1b088a364c698878b022a35f46c58d9f1b6a002c2ac8dbd14660abc2b38b170db632fc0888539145e361c40a8087103a399c73e856b164a00c44928ead1dae3dd426b80631632137472d8b1b088a364c698878b022a35f46c58d9f1b6a002c2ac8a33055e159c58b86db022214e45178d87102a021c40e8e671cfa15ac0248b25006224947568f1908163dd40aa80430ece136c26884d715d2351451180911ca2398c03c845304ce0824654877d1592181c426822880c703cc65480c70122394473180791a8a099a016c02d105a002445785cd140e) (ReplayFast.packedGroup 6 0x18a417a44a786b20d5a103cd93088a24ca008c0111642130417442019642100c26b8315162a080410382df08cf0144072440f85961cb21c4c5f90a090cc644c832684d3103c592426787ea119a0f7c4c105d100463318b25002207842ce866d1625068e26884db165d016e58d86010ed90046592801115ae1fac3f28b1b0bd618a4439805a818f11fc134409192120bda02dc40b098212ac47384af1132055417a89ff11fd00f62c084af02aa13a2008c4c11d2e2c7c7ba8ead1b262c9433086670cd2194c58a8cbf162609240888231079a153c58d8d7d03ce07a408a84450aaa362c1148559080e361c40a8d9b11b20abc02d8e5b0122004401f803d0662105c7238ed70d9a04b41fe8789018e399c0538e7d12b63ae42b981ef0baa3d2c2c08f191e52068c1ea884913e507be3298b130a3e07bc3eb4091964a13043308b150ca62c4c1e681e703d2016c72d8d7d197e04442a781151b1608a42038d930aaa2c6c22285591b0e205446c82af1b363a5c58f8f751d5a1fac3ee87ef0fe605ec1be8001111a1f5c4278f1909560b84164807b1c8e0ff43c480c71cce029c73e84af13b23b5c58d815509ae00b47948f4b07121b9c10c88ab0a161b8434187b90f761edc1338a930076227c47f809114823cf2133c4ab11321d5202dc4dd00b611fc133440f88320b2416582410a3507be11887eb0fde129c1c481630982236a0dfc1ef081e22120d1c1bf02c2068a2f1c9090d55042e085831c834301ac0d08b168bbf28b437989111cdd177638e85e28baf27ac2da8a990751174e1708450860314fc2988347060116e601684ae8b5f263c08745a384e61686167802c8b33194c5748a050f31161658b85e5093d0b1659182c50eb9160659184d7083212ba2bbc06b162d123658f8b130ca6276c4058607091a11c22b5c2bb095111ce23988c68ad32c5c0b081bf06a9158e0f181e508fd0efe05980b10e820efc58a455d8c8a180c4f586ad0aa316d440886848a8f0bd417b42838506355c08a878b1a6234bc5b78d58839f073c5924397872e2c5a14ec29d163d0e161658aee860f0c1c1c243df87be2c8a1cec39d162d0c364ec830c80fb02d403e453395b62c6a181c3031631071e50f81c684b3249412c4105820a2c72254c4a91645068615b81a08a472aa458f451b941e2c9203fc0d100fd14664908b1e89cb003c28c44c58f621eba090c2510241016e162805a804b24a42cc401f801e139200dc01f003604a2010c025004204a2176c4c516450516176823d028913de33f81ee89db3c6435c44d5906a2c52262c2cb059201c2258c29105bd12b619782f68947157458f4495865e00ec17b448d81da24e21ddc53f0775122e58e88090ece133a0dbcb1d0bca06da244c783068511ee205861e88db11b458d4475962e1b9c3a744739752230a236c60108b111963308a070171106e40584d505da16c430085c487f72c5c26483fa85d72c8c175841b03dd115e58e824101be19c2229cb23084a09ca228cb23097e102c255444f90c607ba004c82d154a0022221cb25064a298a21fc899132110f633b87670b9101be0378b1a88770d6425543c787620fac4e6435188fe0d42099cb1502660f940934385878e021a103cb2103e60e14103441d9d9a210a20bcb150f9207bc02c80e484fb194c4ef827c881b05cc129820a80eb11fc03a43ff905a1b7a1efc4dd07bd0e06446875480cf08f411884de80cb2c741c083fe80ab019402a837e80af019c02b837e8453153c58c8d451a9a08a2203cd871b421b421ffcb1d046208921fccb1b1032264a1f9cb130c0e276c17643e7847a154c10984ce87bf01ac2568b16878f0a2c2a78d4d145e36241e38a0b163507567a183dd03a9027e59184c1013d06e60dc8ec08103396c40e808087b7242443343d3821223621e0cb15025a26b21d9c9731e750dbe0b185f486ab2a7c58b4171835605c207dc0fb01fa0662198c1ef0b2a00ca17fcb15197e1d0429b42e99646100c26b84ae84db391c17f41d58a9a152c15041cd963e24b42ef41c790de174a0bccb1b0bfe2652094cd571ab22c640ea81cc8243028c34c812081170cc4591406b80d6102c592406b964a05e415b8b1b058201ac44c89d90116272c40483df0ece04a442988d70d0504c6398872f117d022e0bc892d12561794497806b16360b4c40482bf058a13743b38129107a02644008241091e2c5412885030116030c45481c7026204cc38084ae825319841748661162a017c33386630bca1f5c094820304d90ba61f98b1485cf198404c428595320eca136c09d08fd096e58989eb0b6a136212cc88d0e95090e01a88d081f32c544d583e701f1073e59083c10a6610bc283417989ba07aa0b2c925136104a633c826c81ef09241424099905a2ada03ac05b03dd01ae592840b00d501be2ff83d280d713740358359095d01ae58d83db07fe0adc1698e47113235f42aa86211a5e1e2c08a8d8b0aae11147a58f75164a2ba45738ed709ba073c1018013095e03dc38e87f1021e36f41ef82a9076204a458a8cbf032e017c0888d930336367c6c38db5102a28cc043878904b63a5c04c8f1902ca3ab417383db15ce2ba41ff8899056e03dc0e782030e3a043c1ef81651d5a1374592801304b6026478c8e971c8e1fc46de8b1b088a35f43108d2f0f1604546c582d30252))))) (q (q (q (ReplayFast.packedGroup 6 0x38e33182ae806b194c6de8b25006a196c65f81110a9e04543918d8d11a628cc6be8406806b0f2c131880b0452044465e824301fe0e34071876f0d3e00d40e88b2281c711742f28b2303260ccc071438d81fe202c26784d30e361a7c59183330069090e1148111197a202c12187710ede20a459186431339090e26982430d320e32121c80b099e134c398871b0d3e090a1e5ccbf022208a2199c3cb06660aec2f440ff90161dc407f84d30d22277c2a8464f962e2024327412387d6048a2b2c5570ac915e62bc8dbf0e4636344698a331afa101a3a5ca3311a515962b288d28e6332f408882288e5f04442a7472d9b1a36243bf47278842276c0878895132116be6c984450b5d1c8e0058d8d0aad1b466c68d9f0da11c7e58a8cbf0e820a52377cd93001615642ab84451afe362a1fbcb230a1e1bba081c3f7020519ce72d8e630f4913b678c856f109219cc276471393be194c0e5470f920a1b0c25c4709910e2c5a37ac39f07a911561978b31154623fa042c08508a9187e0aa86cc89eb187c2bb418196362c5c40486ed0a16060427a42df8ad20b7a379c3590982232c1a146ef83461c04257429f89b60a7a362c6cb0d8a1a1a36fc58910411b6636e87590d0d1b4e44c82bb13a10e8656183a086bf280c1af449b89362f0424046cd8982118235ec359097e231a30dc61b1649087610e88f48d772c6c30289948d731d9c41685cc8d5b2c9419285048c7f135c31f4057962a025c02b884a8ccb1994329822087b727ac1ed46a594b2297447f4125940e04922bcc11505061e2c2a78d430af234ba350c2b708f919be58986530fa119b6199848e83ab1f6c0ea4375963e0dd4018462f8b8a175418043758f060dd22c7c5f9097515962038a328ac335f420342399626194c11c448389062c82234c2ed13390bce03082f3063909ae2d2826a887f3c641a684770b1e247a204c2bb087d0a5e1d88a070ba1085626b886b052e11ba103c5610aca20cc73341fb83f632fc08888751446081a0ffcd7d080d07ee0fd8ca9051621d4511820683f719bc58b86ad113219b41318087105a11a43178b210cde2c5c2a98b1b1afa361c2048b230b2a277c352883103f602b405a81ff0a7e2dcc53c41ff87121e8c58f41fb90622c6c4058a070aa61a845b981fb03fe0e24236821509411ab659184c109551a8659181b30982037a336c263163219bc23482c50d42005433646ab940e21bc44a88f48d4b22344c846a196461374308467f851614b2317cb1716322c8c260858089632c8c264858080fb202c3038ac300f911a600780170cd909963db83b70cfd05ae1dd862e808b0994234804502d612c2340c65313fe1e6233fc9b50e0919be2058b228c2f2c7c08780f48bdf185c0d94087963a36fc2f780868cdb090455c85a5035d19ae6a68a2e8ccf043c44f4663946623642f78dbc881307a40f288151571081e58d8d7d0212021c10381e11b79056e204815a8a1b24bc192850c8bb307843a942398bb22c4a0eecb17146a08e40ee42db964a169416d40139642138c009465f93b625822d7cd9f1b69162e72d83fd147d0dfe332892510fd01a65898b1f0e521834018405d80ba01a41bf43878eb20e1a2a3c9db0a87181c34244a99646137415b84a889071714046434b86962c9220fcb1f16362c4c2d7848c872f058c0cc43118a062c7c497889e842b08542a340918b7e024212bc5f9091d087607588fe842b01840aa8256839727345f189ca806b277c01a40c981922c8c2058b2482cf27ac18840c981920ef41cb40c981922c7a06fc155095d032606483971132087433189d908ca272c5928825162a233c4968b1b0bf2030c28187671626018c3e884710c0e03cc3bb880b0b6224740ca83010396245a064c397113208743f68825163617e458f89d9083e2c8c1cb8167042a1fb43f3821d16362c7c06f89d91132087416980c3019201fc58a88cf065a197428185cd021e14fc10185eb0c4a0b8428f875481bf2c5c26084af02aa233c1968503005a14fc03d862501be2c5220fc07f091908565918621162e2c7c0358b1882cf2c8c5908b25072e226410e851b083e20941a581670bf22c6c41887ed0919067e2fe8b1e82cf2c9410e8663083e14c458988410a05056e0ad8166800f001c0d140df962e130406a80d9043a085406f81bf02ba067c0d38b1888fb12fc26e84b488eb2c5c38d8474872f0e5c58f4339911a0ce21cbc3970e1a2c5c1698b1a88771d346be85410516066c0848b1b0b16150a159c2b3163509c613a827087bf21545914397843a03440618b1512621c3458b81eb02aa10ec58a892f125624b41c78b250bca14d42988b1b072e2c840d983df163101be58d880900dd0996132847d09061e4a32ac16103e5193e37885848c97092406182350455038e14580e313be32a22efce63145a177c7384645856e1952321c89905761bf231fc40308c10756799857d03a90c0e58c8059060500d601a89cc8c5b043c512434b8a620d2a020c2bd00811776589860d1032181c5dc825a850b16b41424093812600d42ee43ff87fe266436f44c78c0a131a314c615131a26120c6c5cd0bd606344a64625836620b42f54611964611fc0c7460396422b5c43984ee870f1b741c38128811b023459045ef83c206be58d8d7d035d179e30384fe8a3f0d640aa84ae89d3) (q (ReplayFast.packedGroup 6 0x165407281210406057434c8277021e07c42db85b510a61c840cc83e70d8d009e20584c10ca62c7c4ed89cd0c0e00f447289f7004d00f640580cb0b560c3c0824027895e05542c08b210ca6276c4e681db162a0f1c2e88607101601843bb88270df6009c2c08b210df612bc0aa8157029e0fbc01e83bb0f1d009e082879b019204840ef87950c7629f4277802702a22b04249469b906227441928b248d33276c329880b0d3219ba2e8c0e901ce150a213cb1504a2025c2e884270d6a0fca017c3b10d362c54050802e8da32a6426a46cd964a14c420c85048d570b84489469f8f7e13e2342c7910d3e2c82187c9df0ca60944030830f0d0a1a3458a81350186039234fc7950c7621a445141fd944207f227dc82f104e267a1cbc5ff02f9095658d87670f7a142a10dcb1b1586086c12a839709f5012e02582728d3304d42a3448d8d8220ec36483b285f718e417d848c83ab3ae42b78ecf109221440ea469186b2223425f832f09a9196e78c862f0b12210c7688f1d14b515a658b84c10ad1179e1d8896a83bf2c940ef83bb0bce2c6a2a1c80b0a850cd6205833480bf2c54128805f1631193e5618b1e8c8b2c541f58a5482b30d64174400f801e16940ac4643963611b411e880b134518fe49785028c5f1b7c58f44679646102c23341af8a7606ba2f7c741052a0d0c51980bb0cc636f46cd83cd1a5e0dda2eccead0201174e31c848d0b5b20cc731459d847a202418c4443964a14d4221456b8c9219c22b2c831069515865918595064d119e59185950e1904be58a812f08cd0a2e14589591a8a19fa06ecb1d01ba092411045418a822c6a2a7ca151a8a29422a0c44508010e5e11e839689872c5465e87570a6d0d0e517841102210b56295874284cf2854208838c82d32c6c6be844502d1044e302811313b2099a13dcb17153209ea0a3c78305aa16b41a1411d823a051c261427b8b5a193a02fc05f04f5083e107863a8a7b16041398359076e14e643089d9118d074e43081d287f32c6c3038ac307f114b644c82b713fe087226ac5b513be2302267cd9b017512c651b8a3b06851296591840b07be2b7c1968408806b00d459182b7164a1142088c11112b23514528449f8aaa159224ec3af0796155c2d7874a8137026c31742658f72099214ac72f0529123673f895a88fb39fc4d244699cfa2692103c81d040d117640e8e6888371e2410343d39b662362141c2831b19002e141800a822b04546c543cb822a36321d7c11500150e863a6853c871b1d342a043778e9a3622145c28b0a710d6e145854e8223044429c435186b20554252424388362c4a10aca990485005600a821484d709ac5924335856e11f2199c5d316450c7e2468b1a86230d4459142f386ee2c6a173c9e70e1d0a6e25f86f284cf0e8458f424f8d9a2c8a123c63f164508a61ad8b22838f176458e41af849e099a0cdcabf093904961928b24812b15ac5914093812a024a084c15505e5038e44581c6806b00d46a28282806b00d40718dbd021235f46c341098e463634469877f146500d61318b19006a049459180e3164a066c01a8125164a038c2588b21021232fc0888228833734bc0cd8111197e0424590841909ae09ca084cb2517822c8c11481af0212102c56f832c821320241238b2308160422123ccbd022208a2092c125048e08a2092cb25024a044465e81d1164504960718124848f2c940888469197904962a781151b7a364c37788d3146608a436841098ece20b4240882d0ece1ae4503888d04c61c6c1398155094217bc1bd85e50d2a1aaa071c0c9163200d459187ed164a038c58a8451054612fc2058645057a0ae42c0827304822c840aa8a07062214fc29a862481c700d4591803f164a114415c8241081609cc0aa84bf0b022c8432281091a5e1e2c08a800b1afa362c2ab87ed0fce038c01a8b23007e2c9422882b90482102c15181091a5e1e2c08a800b1afa362c2ab87df0fe21fcc41881af0336361c203829b102a0494384816302b20b42071c38f0a7e169c2f580e2824b00d45928d7d021234bc3f982a3106206bc0cd878b022a002c6c58557080e0abc1e98247006a1fcc59282a3164619144188249007e114415c82410c96102c13984db09a2055425f858116420424697878b022a002c6be8d8b0aae2c5c3ef87f10ea206ac0718529024a265a123cd57066a35142964125824a0b441d782e6835f04441458cbf1952277c09240e3836616bc65f829b0222038a084cb19164a2c8c22882bd0572090411883cd045632f4088854f022a002c6be8d8b0aae09142d7829b01c708a40d740359632038c0848b25048e00d4654828b0a9e04546c986ef04521b440d7829a848f0784064859c821300d4654828b0a9e0454697819b0e46091c58a8cbf0e821d34396810905350b9e45c88b7093d091e58b880905ce1c6c38e8b1f01ff22344ec810f063d038e01a8ca9051608a46de803519520a2c2a781150e4636344698a331afa101a01ac0ff0ca6277c19c80e31a5e1e2c08a80ff006a2c9465f811103361c8c6c68b150186194c58c82490ac20abc14d8663035e08ac07e879907621352071c035164a038c07f89df0ca60ce2071cb15197e091c088854f022a2c6411486ef079a36342b080e281ff03fc59184bf057612aa121c6f10b8a21840c9cac3147903fe592840b1645) (ReplayFast.packedGroup 6 0x2c84405811b049a1b6c0a884c1095e037c0388b23049a1304013876702a2102c4468b15163e27ac2e88607101601842da85510d3205f424080cb0e361cdc13f86670b8e23544fb83d709aa1b3c3da81de80e334c40168111059e0f2c72385af0abe0b0459184c1163e009c00680d7111a2c544f585d10c0e2c844058061049203240be8699016e16dc038876706f61fd40518a610ccd01c60fa85db000a0ec416f87b308e2167c03842c19b7a12040658d4504fe29441ec8a1b0e4a0f0c3908f191442054c03e8320849b2c8458f89eb0ba2046c013800d0ece2c8c06b840b1eea22340b28ed7197e1cbc58a8f4b088a181c794880b00c22c5c69785b50aa2044434c83cb02fa36f4240849d1a8a032c38d8a5104fe199c2e388d513ee0f5c2eb86cf1e321d243da8a1b078612fc22882cf008505f658a82490192039206bcb23084e15da038c19d027a1952006cb2516462c7c4f585d1049a035c19286071016102c15186d70ece05f41418b1706da054404f800d00e10a0e4f585b50aba24ec34388590536160a06bc24d16462c7c0308b1505f6048c06b860d06da2c5a126cb23163e181c013880b049a17045d6897d0cce1dbc29a840b0f360e24249814f0901093658a824d16462c7c4f5806112d60ec440580270c0e094c446869b0a6a018420582c107121d9c24084930196053c333424d963e22344f585d10c0e3ca4590880b194e018c306895108e20d6c58b8d31075e1b6c14583cb0aae11cc3ab8bad0d1e199c6a28cbd0ede0ddc3bf8a1905060abc1264473963e27ac238860d00c6329c0b28535111a166476b8b2307fa17443038f291642009c405840b08e6154c56382dd0c7e1dea239cb1504a60d6c1d78d3105160f2c2ab8b170db63dd47a580610452102c20a8e5b1afa0a4c6c384071c8e157c2b382c11b7a134c2408a3315ce2acc6a2827f0cfe0f6455387250a821c84040898f1e310b06064879b05821a6a091c1231629109e1148b2487df1d9c1de80b3119a037c2ed43e7954e150217dcb1507d60bea1dec63b03ea172430081070aa100ce165840f006616dc4ef84de872b35341a1436d882a16540a8436b95ae17aa0ddc06102ea06ea187c15509ba23fa17dcb1504a61b52179c3770822286a160c3b1140e1b52149c40b08a20ccc15c82bd0656169a141c4450175009e3b3802684870b0423d40a9963e27ac3c180a90e510306060824285030b64429829c830f251448e40c1830e030213bc2c109e9076e43882fa811b393c046417789f6097a060ca6f14e20db42cb819a817f14c42028504811b11742e9404b93d6150a013c88d004e2c7a01ecb2308320a4a013c9db0c0e009c58b8653007a1a342a8403d964a2c5432989db0ba2009c58b825100c218342da869901ca031401e8ae70fc6202c128860713b62c5c5918b150b6a194c2a8860d0d32039405f80c1018a0df42cc818700962c8c4ed86070b021a44466808c8097076c5908b230c0e202c25f83df059e037c1798043011e1e5431d879102ed00f640586070b6a0c3c329803d009604120edcb17068a060437486c30d0d023655e825e80971c6c3bb402f9eea13b474b85d2804f2234416802716462c943f38dbd15ce2ba458f89db0c0e1b6c3298d450016202c0308cbf0e5e353451782830aae076c418869b064a0ca430783b1084e3b5c20584c102a20ba4257815513fe235447289f704ee391c154804b005e105404641db804e076c4dd8ed700c2202c3298b1f0762109c4db8d450db632fc3978d4d145e0a0c5918b250fce36f45738ae908161304257815513fe235447289f705022c8c592840b12d61b5c18f4281893a012a126cb250a6a194c4ed869b16463dd47a586071016102c25284c102a208a41c786d71c8e0bb472d81fb07fa257c478841b1dae17f43338e4f03860434756898f1cc60f1453b408d8b4a1482025cb2309820ba45908b25045205442058f4b104e0ecc14088610bae0934025808d145211ca140cf2909822c942058f751e3205a413bc60710160b3c0ef808f0f2a1ee43c887b708f213ba0edcb15004e2c8c5928b1f13b6181c1288061081613040a882e9095e2c840ed83eb135627041de859501ca04843d9820302ba1a6413b80b70b6e16d40f88031033a170c429859f050202120edc027164a2c8c11484c1081612bc0aa82e91e522c840a88d4500161b6c65f872f1a9a28bc14185570fce36f45738ae90ca62c7c4ed85d104a201840ed8b25164608a4329865f1dae13041748f2916422c547a589db0c0e202c2d580630a8e1a6407280bf06d62c8c2608b25081612bc0aa82e9164208a40a8860706660b3c15c815d112205f432185da86d7391c4e982a906d62b0c25882b086d71114592840b1eea181c78c8d7d04be361c36b8abd06d60f0a0edc65313b6197c76b83fd16461304592840b1a8a32fc3978d4d145e0a0c3f38dbd1e961f8c5738ae90ba2002c3338445104e213c78c81db01621ee41b081df07ce34c45288a1b07de0e541d943ef9c8e3ab472d8f7504c23a5a1f3c0b30c0e202c2da85510dce0d1436184fb0561077e167804283b7181c40587f50bb5009e329802710ca2c92013c82d164a009c59141519646102c38540278ca62c7c4ed85d10c0e00f413f83d90e4a2c541e38061004e09444d58b150ca6102c26084ab077a))) (q (ReplayFast.packedGroup 6 0x7f403841e58d562c8a038cb1f19520d6c6be811503c236f46a681c1093e101c3318e5b03c607945918b1307fa159c1998e4711e2102c72d8e470aa62c8403783fd162e04341fe8ac3164207947a58b230aa613041b684af1dae0594333889f09a2136c75686eb144224bc7ba893d0a2a3a5c31c8eb90ae607fc40485f5042901be56188090de201bc2fa807083ff07ec2b481dd1c9e297a0fecb2309ae026c02f80610be507de56186b9105a2c8c2a981510816187c44c824f031a128429f87170856202401641c1844e0a2a04dc19b0b820704590809b162e1dcc0e98b1e83bf220c09441d3884216ec0f841c18136017c58b86f110122c7c19388991646135c20c8553158614f41d641bb888a364c50d8d9b156a35f450a409b963e066c5d685c10b7e2c8c330842101362c8c260858081372c8435c85bb0baa07c43b9809b0376276434d840b098210ac2dc41bb91be2384241419b963e06ec590805f03be154c0f0819b162e1bc4404806f0a1616ec2f28797093506ee0ef8b23162a094c030830a83372c7c0cd8b211626017c0ef8b1503ca078c0fb8b2304a6154c030812312d60ec41f283f5113e24bc20584c1074624f4224851503820d540dd81fd03a507de591803f03fd077e05b81df045202da0efcb23162e01ac58f40b7963e077c378880900be154c1168b13162a07dc0ef8b2300be154c0e8803d164216ec05b422d911a276443088ab0d0502de3b987d715861bc4404845b0dc201bc285889503e21eec05b85bd0b0a14cc2e28a91152e217c434803b01722ba433b820f134213aa0fbc1df1626017c58a8b2303ee0744446822d163d07de0ef8b1300be2c540fb8b1e845b1bc4404855313b22184455868283ef223437888090aa6276443081f710c200f4455868283ef2c843b981f70d06074c46a889e83ef2c8c01f81f683ff0df435541f7964600f459085bb0ee6132437888090aa601bc28581f10bca16f4205891301be0ae434282410935077e0ef8b1e82430dac090812a83bf077c030816516262c5c0fb8b2283bf2c7c5918b1303be2c5c03081f789820c9458a80c516462c5c205823b0746093c01684d109b6112c4cb81a906a9077e58f8ed71cb6017c65f8ca916260d6c38f8343079616bc33181fb10e20ebc2ab82af040e0ff40868ead162e1b6c69884451b262c543a08f4b1eea066c0ef8b23162e054420585a283bf391c7278e63145a11f475c85730b2621441e88d4501b60494421826d0bb1066e59184c10b01061e2ec8842828327740cd41259afa149208ec3cb03fe198a089c0a7011a15bc42487e081f321447ba89c881d717fc3c740e7888e00b2067ca1b1a8a14da03ac8730a59017e5918061163e017c03a80eb01ce16f42df8b1310c2276444688c5024625ac1d8866704060a4a03ac05f163e2b0c0678b210b76073403a8b1f1626017c030840b02a20cb4176889f1262179a03acb1704f617542058215065a164202fcb1f00be03ac07389d910c2223446283a91532102c2d1845080e3175410a405f963e033c59085bb039a044c0678b21163e16ec0e68b130ece047458f80cf16422c4c02f8061024a01c407c8075028103e658a80c507d6102c11d83a314d6093c04f852f09a203e44cb81ad037d047608e85bb12621ae42e0892f0b8a07c42ea8301071d047658a83cd0816130441284af01be111c01688090de2179424d86850a15044e58b827b03ed01d6205861e80bf223459089d910c201ac47988dd11d62c5c0e684a9118a231c05b84a70baa108c21284830ece218456181130d72047458a85c900ea1f2404e805e82a7364c50a8d450a6d05063b38a730c49033e5918b1f019e2764430888d01ee159444f88d5007a231a09ac92506bd03de1ac8580819f2c8c20c851a819732a458987411b2610ea038c2cb019d016e0068767007a0c9c2c0889900b62c7a036c653004f01b458f8607001a009c4058b2309ae10644f585d10a620c944ea83270b020cc403885ed1646093c4668b170ffa0ef2038c53113d6106430382dd119a097a036c767001a2c7c01e83270b02226402dc65306b2202c59189db0ba2181c26088cd162e0f2426a855111aa061c4e8403380da007a006c653164a01c40198b1f13d62eb419b8b21001a1ae4013876716461744303880b054622cc20580cb0ece27ac2e886071016154402d828281972c5c0a8861f1132176c0c680b50776097a038c88d001a00cc2e08b1f0e4e27ac5d6833716421ae4013876716461744303880b0816035c0388bad0ece154402d83ee80e32c5c26080df0bb6063405a86e507760ac202dc68906f500ce58a805b07d600343b38b1f13d617443038b21004e0a8c019855100e2041c2e54071962a1d9c4f586070c1a15440628135111a212c038868680672c8c205805b064a2c54013800d0ece2c7c4f585d10c0e202c0308b17049e00cc04f861f0196102c1928b1502fa05ec07b824108e208b4119850f0282068a065c481019609fc1ec87250e42055c0a7815309260eec147407181460dea02dc027001a1d9c5918b1f13d617443038b211016102c03880b1040a02cc3dc83bd0b922c5c08384c1009612bc2db802d0d3e116c02d85330b3e17e40b1808480e32c7c013800d0ece2c8c06b840b1eea059476b84451b2632fc39783af0ab23d2c4f585d11e52) (q (ReplayFast.packedGroup 6 0x11146c983af0ab20aa40138b150e823ca47ba8ead1afa05a46c38f3b1e7a062c5658a811c9e162c16f885101b6210c080826d0a8a054c085cca9001a16d402586c10929033e5918b250012102c26084af09b613440a88bc115ce2ba406f8583162a276403587671012009c192823b018a0fac4dd83a30f26212c051809d0a2e1654101807300c2039424882510412126c21e8735068901ce049871080532c8458a8f4b07fa36f472384451b2632fc39783af0ab20aa40048b2300d6396c2b386db1a8a353451783cb0b5e28cc478810d004e1d043b38f291eea1f3474b863900523ab41fe8dbd1c8e11146c98cbf0e5e0ebc2ac82a900122c8c0358e5b0ace1b6c6a28d4d145e0f2c2d78a3311e2043474b86391d7215c43b387cd164a2c8420584c1162a12bc26d84d102a23d2c2c189d91e523dd40138325047603141f583a307821e4c6be827b1096361c051809d1596145c2ca8e4f0406162c08781f109e2214c78c86831212242c1b0807307aa04f2014ced7005203c46548f19019e09fc56580fb9c9e162a078c7730b7618b2014c88d0ca6087c13e892b0051030659285ed120100260048b23162e07ba03ec32b10620ac202fcae7028100c6036805e80132c7c591803116462c5c013856909822c94205807d1e522c84698878b075e3dd46de8ead1c8e030476b866113b23d2c0048b17164a08a2004ce5b07fa24c419c883115ce12bc06f84d109b6002449e832d1afa3a5c28a81fb022a07742ab82a90ace029c2b681ff1d72066c131811c801322340048e47105a1d9c2228d310f160ebc7ba8b251b261ae401681b30c4a07242ac853f07760aa421587a31afa3c646548115051605a2060cb23162e2c9406089010bda0542060cd310f16030465e8111079601f459086b916462c5c592824307fa102c30f8e5b004e08ec1928e470ece11142b484c11e520ebc7ba8dbd0366281c3128e97015a29cc7a58461095620ec0fb84d109b635f478c81dd1b0e0982060cb23162e2c941218b210816187c192807d07d620b43b381b3140e18941bd853f01461a54085837880fb2c7c03e8b2300632c942058b1708a209cc01885a080fb064c5918b17164a102c2608f4b095e35145928b2308162c5c26080df1cb636f4698878b075e32fc08883cb0aae391c15483fd0ace055c44684451dae009c58a87410db63dd47568a5114361dfc51988f1021a06dc060886115861d9c590880b001a01f41ed828306de0d5407d80f115e1030665483070382393c18089e5018107066be8102836f396c72388f107fa2c847ba8ead1e3235f455384011c9e0c042c5884908d23ae40018e9683272c5c21341719afa0f9a0abcb23004e2c541f580c5164a0c9458b840b098208ec0a8824f0746134426d8793109605c404e835502ba16520a7cb211092000c1fe8a2c820b14ec14f40c185be09b456a4027804e0b4c58f402796462c5c0138b2103dd009e59280270181038e04980e303e103061698b1e815f24ac0db4031882a0a4a013cca71a8a34c433f8b23162e0d6c6a681c106422c4c3298dbd13be223458f866f081613040608151095e009c06f80af1c8e22b416782f7136e00c2057cb23162e13041748f4b1eea396c653835b07961b6c50d8767015d03061908b1313be202c3298b1f0c0e03b433780631d2e223458b86db194e0d6c6a681c11a6219fc50d83cb1b7a3dd41b688bb116a0a8c2cc87770ede04142698157029e09340608192849b09343fa8360849b2c4c329888d00c60a8c3bb876f069232fc58a880b088a0d7c1518ed71cb6329c1ad8d4d03820f2c58b86db1a6219fc50d877f075e155c51982af07fa159c0538ead0ada3c644248f4b1626364c565819b1d7235f4126436d9eea2c8c58b84c108160c8472d8dbd1c8e1d9c06f8f4b05d202bc0a8435f8f2e142a057cf2916462c5c2608b130ca62c7c405860712a2277c07680631d2e0ff4653835b075e111419b835f163e202c30b86eb144202bc299435f9e3209841cf839906c2167c3db869e84c33ab43bf855714660abc2b380a711e218e475c8571027a09845168ed71cc60bb456740c181822c4a19bc83b0f722c5c58983c51076070c30081170b6e1a7a190c321164601ac58f4321964a2c5c11441df8dba1d640ef42df9d5a0b7a185c4410852141216fc59305be3ae2180cead0ae23ae474b808c85f70aac13342df88d216b423e42879d5a164c156828702020b1c16a83fd01490756103819b014e0752160c3e708220e8215ac0b90cd2199a158c89f051f0ec414b80590f010a0e17a88fd03e9000e7948ead1d42164c75a88510fb6036c32088431e763cf47658a850932000a09ecead1d42164c3954051962a014409e817c84ff3ab475c857110923a5c15a8b1e849b294478c8e5b1d5a28542a281fd1d42164c75a865b10a21f6c3a383fd1e3a09344bf41c99e7a062c08d89090bc6259c4fe8a491496072213dc809015a02d41c5424d99aa334c3b188430d96284a019cb21164a0c942988033162e08c420280bf14d61104224843703d2236c27b419b9cb621c40cd4233962a0314322422d942a089e2a281fd9ca2398c3d241259b261114092419b87fa18e202fc05f1649026e55a808080e32c8c26b8403049d017e591809b00be01c426e80610be501c602f819b013616fc2e08bad1a8a) (ReplayFast.packedGroup 6 0x2f040048d931a8a35f46de8445197e1cbc6a683431b0e2b2c20581a11cb63ab41e585af14663a5c0cd8eb91dae00d41fe8567014e15c47ba8f4b1e32053c7318e510a8a02bc654800d012614142fc80f3001220243b3802700062c8c58a8b2503a2008422882b9081614142fc845b0a2a36f42228cbf0e5e35146a683431afa361c56581a11cb63ab41e585af14663a5c0cd8eb91dae00d41fe8567014e15c47ba8f4b1e32053c7318e510a8a0e8c13d82cf15ce2ba43a084bf1e522c840b186e7089a199c08783b113ee020c17a840b0342396c4388f4b07fa159c05384bf1d5a114c06f84d109b600e444483b3012e017402a80bd000d00e64f881d509320e441b081b90072014a041c3330f9207e404e83c103e2020c42981290d2e32a40a9408f829e209473185f91ca2116c2a282f5015e32a400686070b6a012c02182f7011e06243dd89f7136e00ec1c98a93154629ec1f840c18cba20b4503849b05461c6c33340b790120fe40bc80b70ee6024c08780e2815f2c543a08cbf05fe099a029ca93041900861fe8027000600d45928b230816068472d85671d2e029c6de8cbf0e5e002458a81d11a8a35341a183cb0b5e28cc4468ed70e821d9c2228d931e522c847ba87cd01e202bc78c8ca91e960bfc1798acb1afa066c133822704fd000e0018021164200a60048b23164a2c7c32e840b1012223433089d9140e1a6c3b386d700522ba4573805315ce2ba45918b25163e2764446840b101203044e084ab0d160d6426083810dda0e741cb850b0bca07ac17e886f061d014e49886670dce0acc285894705fa1a0a014c6610cba122c38d80fe800732fc397876700060d0c6a28d4c80073ab459180211d2e009c0cb83fd1cb636f47238cbf0e5e0ebc6be81150aae0aa42b380a7080e28cc47886391d7215c46c38b1f13b2223459080091eea014c78c80cf17823d2c0148ed71092000c2c58e4f004e2c94591840b0a6a2c7c4ec888d162a02841298009101236f413d8d4501b60ca434d82970e7e04c206dccbf0dae116c36c875502e2294417f8d2f1952181c39e40cf80122c84010802716462c7c4ec8197111a014c78c8ead1d2e0ff472d8dbd1c8e32fc39783af1afa04542ab82a90ace029c2038a3311e218e475c85711b0e3dd47a580291dae2124001858b1c9e27644468d7d162a1d0465f8dbd088a033c6a28ca905fe036a098c5a505a2042e0b6800f041604160b1825481b70b042004029964a102c58a80a104a614d419280c10d5a0fac1d184ab0a2a041425b876080432c7c0048029004101be756858b05be2b52027ca990baa0bbc10a40298cba20b43b3880909362764210888d0e3607c4429813111561a0a010cb1f16460024590806b162a27646de8e47088a364c0148d2f0f160ebc2ac82a9197e04441e580270e823ca47ba888d1a8a00845748ae717823d2c0758f1900de2c8c0048b2100d60084573888d162a276457480eb1e323d2c65f80291a5e351452883fd1b7a391c2228d930f160ebc2ac82a902220f2c2d78a330836396c478810d004e1d043b38f2910123dd475689bb1afa361c5658e4f0602162c16f82ad009e19043ed82c7020209b42a28a1504ce355c6ac87490db232a43ad84630c0a0b9c374406f9dae01bc00d8759078a05a2037ca5116422c8c035888d07fa391c2228d930f160ebc2ac82a902220f2c2d78a330836396c478810d1e523dd47568a1b15960f0c72783011e763cf40c5858b10922a0416f885101b6210c080826d02160702029ca990c4e0a14037404f962a0fac06283c11e763cf41ea8889092e126409787b9046609440274021801235145908b2300d622341fe8dbd1c8e11146c980291a5e1e2c1d78559055232fc08883cb0b5e28cc20d8e5b11e204340138b150e821d9c7948f751d5a1f347a5805300122c843b38b2300d61f347a58cbf005234bc6a28a51111a0ff46de8e47088a364c3c583af0ab20aa408883cb0b5e28cc20d8e5b11e2043458a89d9004e1d047948f751d5a03141f583c11d2e18e475c85711afa033c0a08d871952006c01087591596099c4c483d500de393c2ef8f19027905060048b2300d6391c6de8b21197e00a46978d4514a2044450d81711c9e162c75683fd088a364c3c583af0ab20aa41e585af1466106c72d88f1021a3a5c31c8eb90ae22c5401387670f9a3d2c44689d90e823ca47ba8d7d019e32a41438f191532189c03740539dae03c40578f1919520ddc56583c31c9e0c0479d8f3d0b162124541849705be0e1c42881c105aa09b402940cf84321d9c5908809001a181c32989b3100e16d441783450dd207b424a40af8ca6087c057848480532c840148b1f0d722c8c0048b2500d6102c260858301be1d9c404827b05ea12844a68a110b6618cc54d8a930e761d142854029963e00a4591800916421304592840b0b0636f472384451b2632fc39783af0ab20aa41fe806b1cb6159c4ec86db1d5a2ba45738d451a9a28bc1e585af146623c408680cf1dae03ac78c8e970c723ae42b888490281055e13d876710121d5405580b30c0a1ee429982a70e721222075c76710121bc454c8ac30ee616ec31382850a7207c410780ea82832c8401480cf1dae391c0048b2300d6396c6de8cbf0e5e1b6c6a28d4d145e0f2c2d78a3311e23d2c5e08ae715d21304592840b0b06)))) (q (q (ReplayFast.packedGroup 6 0x3b5c0648b15049204bc65f872f10121d9c2228d7d164a3dd478c89cb01720f1c6a2892b125a28144fb83c11a9a17c41ea8343104e361c08e8d9b01022ad40578ca90c0e16d41a286e8805320941e6822b0bf21444697869d0dc6044401083e50db2361c1e08a15154e0f5405d809a804f001c0028015164601ac72d800304f635f465f872f022a16bc0648b15049204bc4048b25111a15542228d930ab21d9c25f835909821c0c72380171a5e0d8410c83fd0abe081405986e30f7204442b383d50a6617e455e86e7104a0ad40f381e9023a28144fb8037004206ec7a58e471c9e0ff472d88f1021a3b5c1248b251eea3c647568081005e3ca4366828f107e028c3f285c8804332fc6a28a50802b0004255800f80022c8c5928b1503a227640018325074601ac13d8249111a1d9c0648269070a0b241658b21042608bc11a861b091e14bc2fc86e305ea1a0c25783f710a6134409989970146027403085170b2a0bdc2f28203137a1862000cb23164a2c540e889d900060c941d183eb04f60924404888d0ece03241ac84bd096e1c0c1c080b30dc614cc2fc86e7104a1ab410981e703d214bc1c287610f26265c2f480a306e6105c02c8517089e00040a381f0800b2c7c0018b231afa34c43c581150b5e2c5c260800704622c944468555088a364c2ac876701923c6400287df15d22b9c2c0870d0c4212bc5908f2902aa00b403d800f140e0e94285816306aa236c010400f964a2c5c386807b0c42396c7a58d310f1613041188f75162a32fc00a83cd02f6044476b81fb023a00fc46d83fd10e20abc21c85671e7601e2002c007111a00142328b17000608c45918b25048613040a887671646000c5928269070a2c8410b80df14e61892002cb230006001c2b48b1704620324592888d0022005405c83b114562c541e681e903ce003c5928003162e001c5918b15098200441188569111a03244ed83c7145600142d88b23000615a458b8231019228ac58a83cd03d213040f382490d32105c13a802d095d003e654883f004e00fc170800e804f2c940018b23162e00440038b15079a07a426081e7018e3b5c78c8569046200744c48ead088a34c43c58cbf022204740fd8e5b10e235f408a85af0aaa364c2ac82af040e032405c83b107820ff4086856d10920f543a086db1c8e393c2c582df10a2009c1368d450249009e78c87db0afa3dd408088431e3a117c79a8f29026e10fa010c1a915b9005658a8b17046215a419283eb14560f341248231081e0e14007c2710481001e00382d3163d001e58f8b2300062c9458b888d1afa329c1ad81150b5e15542228d930ab234c41458d871b3602ec157801109822c4c40587671d5a0fcc30389db047203b42db8005000e1f9c5748ae70b023d2c310870d095e2c84794800d02aa134426d802d066e1e0c03d800f164a0b2c4e082410d8d003e76b8e97001e264435886b3140e0e9441886e9002a0bda007cd7d194e34c41458d871b362c5c2608b13164a3dd478c8b15197e014432c800f0a4e2e3c0ea81fb156a123c1c68515027d003e7ba8b251e32003c74b83b9125e3b5c36381fb03a9005627f890f077629e2003cb131016181c11c85b700062c8c58b801113b60fcc592888d09821d9c432800f0a7e14c45908015000e12ba00acb1701922c540288249078e005447b81f2800b181c4058767000a14cc12f863b02c617e40428042802b2c5404b8139024d003e28485030bf2084c13780f28013391c72d83fd0111001e0aa84dd0c49000e58f8003164a00f45918b250006002400586cd000e2c8c5928003083214c426b8029062e10bc257400b864a24bc4984009962a001c591800300120c0c0508b25083214c4404800b000e2c8c592800308322c5418181730a62135c366826b002a10bc257400b86520b442d2800f020a1032003cb25000600f47568b25000e3a5c0048b23163e01ac1fe8e5b1b7a391c2228d93064a351400585590552159c05380031062227c5038cbf0e5e35341a183cb0b5e28cc47886391d7215c40138b150e8228145ee89d91dae3dd40ac8f4b03de34bc010889f17ba27643b3865300b616d40b38475012607c428e827b0701008665480cb1c9e162c16f8ea110a23ad401081011d9609b41cf839902520702010c3d1108614ac35182cd1e3a3c6402f80ea800f001c58f401793b20e02003c00300122c8c13d86cd0bf220243b3845b0012000c4ec81590701000e0018b1f000e2c9400488090ece0302003c02700062c8c58a803f000e02841298b250a6a2c7c20580091012005c0018b23000e2c940f18292802f148400b810a800f000c592800910121d9c00380c1163d001e58f8dbd197e1cbc0048b2300062c940138b1503a235146a68343079616bc519888d1dae0ff43b384451b2612fc2058035164220247ba8ead0342276472d85671d2e029c0108ae915ce2f047a58451059e35f413d8d871596066c75c8571016e3c640478ead07fa009c0018035164a2c8c20581a11cb6159c74b80a71b7a32fc3978009162a07446a28d4d06860f2c2d78a33007e00842288d7d1b0e2b2c0cd8eb90ae221c413d82cf1e962f045738ae91dae1d9c2228d93097e3ca45908f751e3214040a78e631ca215140578ca90b6a012c0218007027613cc246807713e1001e5918003164a009c58a81d10042) (q (ReplayFast.packedGroup 6 0x4240f5407d8bca01f201fcb230816000401d887313fe2c5458f89250ece2b5c31480a5162e22340b280c51166187c127815111fe04241da803f05e90296591800113fe2c7c2058925014a01ac01d887315ae18a4028888d13b221cc4ff8082814b2c7c00082a302c900ee0008b1f02ca2c940528b21064e0ee458f8b2100e22c5c44682a306b200ea052cb231642100c26b84ae80e73c645908f2b069a01ca050cae701be0e9204ecf1900c2161c424841d00dd026e208866a8133014c4448804812f014c15040398222104401c406f9e3a01ba049c56d0cea212407c408f80ae3d0c04782a08113015c4288089054101ce03989e2809b3d0c026808f87ba014a044c80f00a5020e3aa86870a3e0872037cf1900de11dc1ee80530542060c2bf8073069a3ca2040c08116462c8404182e8810b396c1fe856681072c8426b8403164a17b40e7408196422c94193407d962e0e745d5818080f30f8c76680a480ef3b2c16140738fb615f2037c7db1e6901b675d8ed080c33ae42b8405f875e156202ec5550ab1016e1d7855680af3dd42a440559eea1532029cf750a95014613d8b1a809701041d0404383b6066a020c28b06ed00fe56b812080771d9c13d800593b2001405f402f941a02443b38ad7005d00e614a8a2e806f391c07d403389ae00fc175827280632b5c1b584e88053276409a401182ca2c7a007cf191eea3a8c75d8ecf10a21f6c1668f1d108618bc74b400b9e560d3478c8f751c9e162c58f842d02263a5a000cb230002102c592400380b20102000cb23000600040058b21164a1d9c58f8ac310c20cc44ec800f0fbe160422d871705ea1af2007cb23000600040148b1f00162c8459287671586003c371827b01ee2c7c4ec803d0701003e5908b25066214c426b831501922c5c01989ef0022119441f80b90762015a005c00b163e000c00787ed0fbe00045618b2308b61c5c01480d705ea2c9401887f1109e1fcc44681cd05ee00dc4db80e2801f00e4005c003163e2c943cd800b001d00e60018b2300022c7c5928029039a00dc404806b0b761dcc2f287d7013202da01bcb17098208c40a884af005a111c225807b104a236c1204035896e1344257402f905a0632014c0010ece2c7c5618063083d009e3c2860c804312fc00ac359002d00060018b2500021e6c58f800b001f000c59281e1164603243cd832d163e14d416e888d001e0914115822f104a14542948b15014204cc0d181af0e0212ba007cb13063e194c3f68864800b1d542fc86e280032c7c002800116462c94035827b000e0ba42578b2102aa06ca003c27b105a1d9c25f8359002e002c0b586e280032c7c0018b231afa32fc39781150b5e001c0648b15049204bc00284451b262c947ba8f191d5a01ac7a580011dae003c01a803f08a209cc01e82b909a2136c794824102f6192c412822b1a5e3a5c288822f0d3a04444cb8a3507ca361c0d583c11b3635146ab83d50176009a007c007000a005400080030fce2c8c13d8b1504921d9c59280c9001e14c40ac8017040a1b8c3dc82010bf20b742e486cd03ce028c03e400f800e001400a80011dae3d2c5738ae900061fcc3f38b231afa32fc39781150b5e2c541248b25111a11146c980c9001e12bc26884db00522c8c0018b25164200140358007111a00543f387f31e96000476b800f01be3ca46be8555088a364c2ac8cbf0e5e04542d78e470abe396c1fe856713b22b9c57480c9162a092409787411eea3c64109802113b220243b3815717562a4c39d89d30dc2142c45585330f7619dc3418495007603a4069893f0971008669781111b0e04746cd80210762034c496802f00c201b40be8ca901c204b413383d5013500be404876705ee01cc37388aa805320941e6822b0a2234bc34e811107ca361c2678020804f294401740219b26000c5918d7d197e04446c38d9b1e522c842aa84450ab21cbc08a85af1c8e157c0358e5b07fa159c4ec827b01922c54124812f0e8220243b38f751e320f041ea8081156a0e3465485b50a8e274c1a28289077a028c364843c801f3ca45908003164635f42aa84451b26156465f872f022a16bc723855f00d6396c1fe856713b209ec0648b15049204bc3a08767164a3dd478c835909821c0c00b8d2f078a02cc08883bd1b0e32a40708d9b0bde099c04d40018002003c255401580062c54124800716462c940648027005200fc00a84d70a621c6415c82410c36209416b815b02de007c21a846f05220da41b18a86802b001c58a8b23005200fc01a8027000a005476b806b000635f465f872f022a16bc0648249025e11146c98b251eea3c647568f291e9612ac25782b909a2136c120817b0c9620941158d2f1d2e1444117869d022200844cb8a3507ca361c0d583c11b36355c1ea80bb005f285455a81d48053009c1748003164635f42aa84451b26156465f872f022a16bc723855f000a01ac72d83fd0ace27640138007002a3b5c0648b15049204bc592888d0ece3dd478c8f291e9612bc26884db0052000c591806b16423d2c7948d7d0aaa11146c98559197e1cbc08a85af1c8e157c72d83fd0ace3b5c0648b15049204bc3a08b251eea3c6401780110ca634bc65480e1022217bc17d82f311e2366c0868ab51c9e0204180806f078a09b43ac8d45024900be0018b2300d63d2c79489d90432) (ReplayFast.packedGroup 6 0x43403a840b095607ac26d806f13b2108476b83271e52281c0488e970012012449782d1009e017403f80191e32046c3438659005101be2058b1d01a20c9430483a300dd01d6503840b163a22642ca809113b23a5c004805d0d0e1bb437c87b700661b8411e881b009224bc32b80d300fe09443e0837b15a62b3434984ac80932764048805d0d0e00cc40d80711d5a1bb437080b5023610840278f191dae012453c8ad3159a0eec19787fb0d4a1a0c4ab8f291d86024a024c033103608f437686e10df227641288837176a034c02486bf07760cbc3fd89470d0501763dc86e30b9a2b0455e882b106e0cbc17b805d0d05013e5618861050a1b8c0274029812601c4756401796460cd42288b1f002a001c58e8b23140e396c03e85e1047e092c01e8f2900463d2c00280651b7e226415e82bb17063b5c00b892f06560b44518837d1d2e114c654882501be13440d68d4500aa12cc1e5849d0b5e35f45198d87010a2b2c053804308923c6448a843512ee3cec0498ead0c3a2b5c03a40179646102c59182bb1dae2e0c15c8b1f1cb6001c58e807d0bc2092465e823f049600f47948023088a364c7a5800500ca00546df88250a0609cc06f853f09a206a40d68d451aae19ac1e5849d0b5e28cc04280811d5a02241b28b1d104a0aec76b82b9088a364c6df8915089235f41fc83fd12ee053474b84e51b0e32a40538a47159614dc6978043002e25fc01440899e3224546be89771d2e361c0538acb0ada010c42480930cea3cec4288435004a13944228a471d6a34bc7508a510459020650389250c3a01d6022807100ea19ea014c56f1d42162443c802880fb001c58e81e903ce022a00dcf191d423ad45688025112e01dc2bf858700ae1f1c150854500a628541ee801b12a501c630e8ad70091017630985cd0dc61a34040404595ae011200fc53109c60a6420282d7003e05bc4918506802704542d78a3311e23c642988f29107218e433a8851112e00942bf884500ae3ad41508ea100a628b41ee8e631e86393c1ea8acb00360fa2002c00516422c8c20c863106960cac02e801308fd01765908b2309ae10640038b1d04e6391c6df80650046364c222805f055200142f08249197a2c7c4ec851b1dae18c444c85810a62141c2b28f4b1cb60ff403f856704ba34bc6be8111022a101c6c38a33159611040054005800e2c740f481e716422c8c2b08ed7062216041ac81e11afa019408a85af088a364c02e8dbf14660abc01e8e47083622347a58553002a2c7c0028553000e2c745908b230832193c01e8b1f111a16041ac8539076e0eac37888ab120a241c4ec8531002a0c2c218892f0a1a11ac03f851902ea1f040eb81d905f1001600581ef010e34bc1458ca90c0e25f43fe80048017396c47883fd021a2c841a68f191e56002a037c4b70e020f840e2400b801601aa032c78b0e5e34bc31e8cbc80ab026c14540498df204ac2a983fe80430fb4010403f93823b5a01dcb1d03d2079c59181e505c223a402484230dee06c40324023963a078437f402180aa025a00bcd9303fa00ec2a28023077e077c50a4015802a001c58a8b1d0492030c59182f10ce213740f4840b0c21005672d8b1f197e1cbc0038b150c7a34bc08883cb162e2c7412480c30e8236fc2bc8d7d080e361c5198085002a089419e85e1047a364c565855303ce07a4222887100de00cc03e8e47006e276472780711646102c446809f01063ab416f8017064a0ca476b84171d2e214407e8ea119523ad41c6854504da3d2c04e40179646001c58a863d162e005458f807d08163d2c58e824901860cf4112823d0bc2154c01989d903d2079c44680831b7e32fc69781111afa361c56582350c120e8c00b8595011e136c0c740179dae391c0038dbf197e044439783cb1afa101c5198b150af2021472d887100de0c0458e82490bc2154c019888d013e3c6401b8e4f05be0ab475683fd018604bc4288025002e02ac32c80890705005e00b802102b2136c794803e810721cc56b892513fe0114041409f8d762a643138704811f030c1f58595038a12dc26884b481133a8474b408192aa131a03ecb15000e2c7412485e103d2079c045403f807e01ae4388e4f0602398c4248a2d0af60b7c044403f807e2c52022c87313fe18a2019c7b7134d00565908007163a2c5412480c316460bc43388419044a07a411a801509fa01ac1948045082d00560038b1d162a09240618b23044a08f433881e90aa62c8458f863d162e1b342fc845b02920052010c021095d005601980150b0101c61fe846880df0ff4086406b87ea138201fc30507aa0f941e0403b8222361c6c98acb088a0e34113402f89aa11b417a402990a221142ba8a570af6023a012cf1900dd001e5928b23000e2c5c260840b0076000458f888d005222cc1278071013e12ac0aa8b2105960b6c0174007963e2c8c01d800700d6102c000802514061984492888d0052276432e8259010221cc048832505da1b5c255811909822ba45738809124a00fc37688091316261c22a83090f961fa4384403f8946214c476807c800f01ac2058001140624943b3882d111a00fc4ec800710e61ae41b58082800f102c5908007048d00fe205888d000218744168767140612fc151803d0dfa2c8457480a10b9100ee592800113fe2c7c492889f007e00ec439812305da))) (q (q (ReplayFast.packedGroup 6 0x245918b1313be223458a8015033e270458d8b1f0c0e1774260840b02a212bc1dc825706e9005659184c108162c4c58a864713be2c6c41285f9002a0cb403484ae802b0024591840b1d2e36fc7238ca706b635f401182a9022a01043bf8a330836029c65e8b13162a1d5c58d8b1f0bba34c40258607104a17e475684c113be364c222838d002a00a47a588e7095e006c01f837480532c7c22385b8802b102c41285f909822c4c32389df0aca01a425740099626002400a86811636000458c401b9e522c841e98ab50035008658f876f050223b200ec5f9122d00565898b23163e27ac58d86070816002440580151132222c25583590982013200ac00900422c8400e8b23081600a4480801480530074027802116262c6c58c8009001a2c8c2058767163e181c405802908b217e4412404d853611d43c2889a802b2c4c58d8b1f13d6181c3b38ad7002a04aa014c2f5051a147c35b40219646102c28d401d963600240008b188013002458b8b1b16262c7c30685dd0c922c543388b18802b20944c089790b1d00260048b23081613042c18b13163200740048b1316362c8c58c840b163a037458f8b150bba005200ec34913be2c542b581ca802b2c7c41284430bf202a4016824e80132c4c591840b163a2c7c4f58b1b0c0e20942fc84c10b062c6402680df00121dd42ad82490052087c11e830d0cca24ac087863f01da0fcc1a3853f104618ac0ca81a5123900265898b23163a013c20584c10b062c640268f291d2e396c1fe8dbf1c8e329c1ad8d7d00460aa42b380a71d5a04546a28055080e28cc004806111e2361c4b186db163e27ac41285151636017478c8b15197a00743ab85dd067634c42218a6b02e2040c6c9852f1c9e00dc136844505be3a841568aeb1d6a225c03c857f1e3a11dc79780211e7e16341d38014809b102c58f89eb0696146c497850d0099010e7508eb51e322bac2c38025112e01dc2bf8ec11d860e7c02b89af0085006e72d801a80bb2c8c260840b095e2c7c07a8013125e0cb4073848e809f2c7c58d804f0c1a239c58b404f96362c8c0278b1e80b7206430388250d8e17e442986a71045013e589864d0ca2102c30388250bf2239c58b881910461b9c0da8968809b00a458a4049962617ec1a0404391120132020cb13162a1d5c65e8ca71b0e00e458c401b806e006a00fcb2309ba007a01dc40b0d4100d659182b708a100a6338888d0f85008e08a805a803f11fc0f5401d994e130c589401b9e322c7c74b80431d42018475a884900da21440128897108a15fc7608ec3073e015c4d7809905410066329865e802f07f47504015946a0a92009c86115320d3a007c3610ce90016002840b1645001e4928044800b22340028b1711ce001c6df8065000a34c458b863d197a044458e8231038e12741e585af1466004c723841b163e396c1fe88f1021a27640078007000a005458f400f948a0c644128ed706fe01fc31f8007000a004c7238f4b164636fc0328d31162e18f465e811107962c7411881c70b5e28cc58f801d098235f425780e7001d00565918b17163a08c40e38151098212bc016807b019a0844120401396462c740098b16801f3c646df81111b0e2b2c7278e631d2e0c0422e86db0a623ca441c8a2d05be3a84428800f07a2009403586f51089004e01d83fb0bc206a4139400f888a364c2c487c70a9e1512002c00700ca2c8c0118d93088a017c6df80171c8e0aa458e800f000a2c7c1148d2f08160b1426e81eb057e09042f08249197a04441e585af1466106c125803506ae12f411f8a3504a222344598ed713b23d2c00a8825003e3a5c6be85f9088210bc79480a71b0e3c6479d8acb011a024c7568a03124a18740388119090e1aa2007c88d000e2c7459180190bc2092465e823f049609440028017163e102c01a83fd00ca008c6c9844500be36fc72382a91cb6159c7a58015104a35f474b85f90a2a144408a80a7146a052c2d78a33001215bc503842113b20244014876900923c64009892f064a25f403f87331dae09746548853109234bc1c68041023e35142a28acb0db225fc7288673001d004e00a8005000e2c8c0118017163e2c7400c85e1049608fc2058035104a0944503809100521da40248f19179627641fe80651b26111402f8dbf1c8e0aa472d85671d2e029c28a8a351afa04542d78a33001215bc288814b0bf2092465e8f4b06963ca40278019000e2c74591834b1e5200540028023002e2c7c20585e104a2092c11f8035104a281c0488029071e1da40248f1913b20ff40328d93088a017c6df8e470552396c2b38e97014e145451a8d7d022a16bc51980090ade3d2c05882050c0a020c6a28ead0cea004c00b8005163e0064591840b000e2c7474b8dbf004601946be81150b5e28cc00485e1049600d411f88250a2a28d433a83fd1b26111402f8e470552396c2b380a70ade092465e83951b0e2b2c01b8ea11d6a2b441e88f4b01a2291418c8d2f046e294400d4013855a3b5c009404f82361a1c37680711d5a19d404982ad1dae0344522859d1a5e0e6c08886071b0e32a456582ab006e006a024c9d9050a074a014c9d90b9a1a1c01985eb0b3a14fc31f807e8033223458f8017000e2c8c00280151e962c74011855303ce07a46df80651afa04542d78a3307fa364c222805f1c8e0aa472d856711e2) (ReplayFast.packedGroup 6 0x36fc653835b1afa0454698828b093e101c51980370a6a11146c986350802081c74b800916462c7401d819b004a2c4c58f860713b62c5c20585311e52132458a803f0c8e151400b8eb500da010415d82bd0572102476b824100622114428882514ae0f442bf84af004e00b4150843300a63cec014404180122c8c20583de80732c8c2128423163a00240018456806f2c6c58c8b17164600242648001163a2c4c2058039057a0ae41208b1f13b6181c16e80368073054458b40139626276c4958013021d00de58f84af0c7e0dd2019cb1d03d203541104015964a036406a8413104a17e40de8823002a12ea018cb170012133476180311282011c0e184ca802f396c00b4031962619644c486af02c20512017c10f146100ae42883d10af6009c150889700a600a67a18222804f3d2c02b4025814e0182011c653005100860198b1a803f127c042401b96462c6459084d700122c9420c8272802300445894013955a00462d4860a801700e458c400381b2000a004cb231626002458d800b0026006c592840b002217b458f84ab13d60d64260829b162e11d442980268037004c5898b1b0016202c00d80090aa62c9458f801f1632008c0108033162d008e58d800b16322c4c5918b1f0c0e2c840f7831b162d00864398b230816181c405855303de130430f800d0b060c7435b89fb1212240c48381770061007e591801316262c6c592800b0ca60082009cb1b0016000458c400b9636002400585531626007c58d8009163a2c940f08b191646002c00981e703d2154c589802310e61be456b836b02560944051861d08ce277c44689ff081613040f784af01be0424301898113a2034c324823d0cf206141b3837110f5008e5918b1903de2c8200fcb17103200cc58f400b8026006c1fe8e5b1b7e391c653835b163a00245928d7d00460aa42b38b1b03c204542d78a3316262c8c7a5840b004a0bd4005801b004a0bd45928b230816004c58e800903ce07a458984670b2a2c5c01b88730055002e76b888d13fe00bc58b8d2f09aa007c14580870016147c19f402b93fe00aa01bcb210c622c62017c9ff111a0bd459184c1095e055447f8b1910e607bc590402b911a13541a888fe804b3d2c009801b07fa396c6df8e47194e0d6c58e8009164a35f401182a90ace2c6c0f081150b5e28cc2a98b130c021ee430a802b162e34bc2da88190516009427c80870dce00bc58e8009164a2c6c0158b170aa62c4c30087b9103213e437385b51646102c0f381e90b2a2c7c4f5860d09560d641898aac805f3b5c4ef89ff12da002c26c87f910e62b5c0a1898480572c8c0098b1f124a011459081ef1631009630087648027002458d85531626004c58b8819004a00cc58f40259c8e006c72d8dbf1636002458e8b2503c2329c1ad8d7d022a16bc51988f1002634bc1458087006e393c16f83fd00460aa42b3810d06022c4c58b85b51d5a11146c981e703d200ac78c82ad163e27ac2ee860d197e2c8c7a5888d13a60f3c1c6854504da2bac01281871dae16544e38073005e2c8c2058631163100be79480431d2d00ae58d800900262c4c58b88190aa62a6444683c9147200ba009c01b07fa396c6df8e47194e0d6c58e8009164a35f401182a90ace2c6c0f081150b5e28cc478810d03ce07a42a98b1316463d2c58f8607002602b405887fd03f6259478c846710763b5c0358f2903de2c62009cb19163a002459281e703d2119c76b8b2308161304257870d11322c7c7a5801b07fa396c6df8e47194e0d6c6be80230552159c58d81e1022a16bc51988f1021a2c4c0f78b211e52010444c84c10c0e27ac0f085531586004c016807b048200ac024821b047a2ac413240419e32013444c8b1b1626181c4f58009163a2c942a988190bba183412d804b162a192402086c504920644072889100b201ec120404d83f600b4035878300f63cec1ed824108720f14015859a8097206439e802e809313042258198803f2234368401b96462c9400f8049003622cc58c401b96362c4c58e865313be102c0048b1909ba00040f588990ac61c4c2578b13162e16d458d880b0012154c1ac88cd003617dc31d815f06ba1f8c262404984522c92020c6490ca60d4a00fcb250012079c0f4801f163100fe6538b13162a32f43ab838c801300245924029963a19243238636803b191c383866480132c6c004801d1646102c58988250bf22c7c3b387a2803b007458c402188162c4c4ef880b163e181c031860d08e224940768b170c46008414e84c102761e0c153401d8012007458d800102ca2c7a00dc71500350076480800916362c8c58f8063162627ac30380290816202c58c8277003a00243298b12803b18343e880ed05c62c5c00e84c10276041c2c1803f164607ba01fcb21001a2b5c439861f155e23ec16c88a10a4500a60008b18803b2c7c17289eb0c0e188c0fa801d0cd9006e08b85f703e900560a187d280132c8c00a8b1b1626277c58b85b5103201242058009163e181c306896d137e016a00acb1d1646005458d84c108160024257855b047a2c7c1868b13163e181c0aa840b13be20942fc8823005226fc2b2863f036a24b40ca80ed164214fc37d801a8053102c41285f916262c7c30389df00d20dd4326805a80372c4c58f86071046277c0d284e70cfa05fc3b4862b03ea06d4429811e802b)) (q (ReplayFast.packedGroup 4 0x32003cb25006a0022002cb19000a2c92001cb251646002458c833500162c641248b2316262c6c58f86070002006c00488730006206425f840b01be276c49289ff000e223447f80ef00a200842a987750cca2742001c00f16462c640058b1f000200245898b170006276c49289ff002200b422882790da6090400e4011964600242648001162623a404a84af1132006401c400f83c22c8c5898b1f000200244ed8925004627fc369845080172c9458980011646002458f8925162a276c204845080032c940048b1b1632000458e800b049200cc00781e70665003e58c8b1b00022c7400582490066005c3388b13003a2c6c40c8009163e276c30383f301da0ccc10180130029002e58d8b1900022c74004800b03d2079c199400b96362c64000801700122c8c01d840b111a006c0138f191b7e329c1ad8d7d022a2c4c58a8757197a002c2038a33003e281c32388191d5a2c7c74b89db0c0e144c43e80110236003c5898b1f13b62c8c2058009065a1b4c1ef400f9b26111431a8401033600942e7803d1dae00bc79487690fea003c015402796260fe458f401796462c6c58c8001163a002458b84c916262c7c4ed8607002e09240018323004e0ae41708241037e057400e855b00ce16dc0ce81a708a5009e58b8150802f3ab458d8b190002) (ReplayFast.packedGroup 1 0x58d800500062c9458c8b1d0016001c0048b23081600044ff888d097e006c43980df11e9002e0048b13007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000008040000000000004000020009000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000008040000000000004000020009000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000008040000000000004000020009000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 84, 87, 101, 122, 174, 183, 205, 207, 219, 234, 242] 0x404000800a000008040000000000004000020009000000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j10.mp hpred)

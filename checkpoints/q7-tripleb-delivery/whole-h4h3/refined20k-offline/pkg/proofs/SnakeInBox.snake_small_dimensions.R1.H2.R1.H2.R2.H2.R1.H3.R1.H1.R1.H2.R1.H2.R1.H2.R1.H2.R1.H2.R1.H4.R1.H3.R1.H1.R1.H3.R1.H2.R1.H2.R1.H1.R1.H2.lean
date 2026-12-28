import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1121ef)) (.fork (leaf 0xda1a432825) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1288a0)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17a2ec5a8b3)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11762726c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x12620c09803)) (.fork (leaf 0xde1ac3384f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xffdf83ee)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xca58d240)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x134e624c2)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21a433829) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x12c828)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xba56d236)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x126645274)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xde1ac1782b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10c611266)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd9dac248)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x14167b284)) (leaf 0x1d638c658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 22 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xeb5cf252)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xb255d2b8)) (leaf 0x10d18f)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11ee36270)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xbe15c0f817)) (.fork (leaf 0x105175) (leaf 0x1508f0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x105e04262)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd259d338)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13ae6e280)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x4f01e)) (.fork (leaf 0x1d61ac3182b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xfadee25c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xc357f23c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13d84a)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xd219c32863)) (.fork (leaf 0x12622c41803) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11161b434)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdfdb836e)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x146685286)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 5 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 13 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe7dc8250)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be36c6b8d3)) (leaf 0x3183304e09011a2284200c)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xba1340e80d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x102dfe3fa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xce595242)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d61b435863) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12d8aa)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xbf57723a)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12a64d276)) (leaf 0x1e639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xea1942a845)) (.fork (leaf 0x1021f43d875) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x134838)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xdcdb2362)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1438d6)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 70 [69, 72, 66, 78, 102, 6] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xeedd63aa)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb6565234)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xc214427849) (leaf 0x122e3e272)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10960b414)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xd5da4346)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13d673282)) (leaf 0x1de3b4758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x79072)) (.fork (leaf 0xda1ac2682d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12f82e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc6d8623e)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x132e5e27c)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3345688d)) (.fork (leaf 0x1922a444809) (leaf 0x2bd))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x114621440)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xe2dbe24e)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x14968b288)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 17 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 1 6 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 6 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 14 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023c4778b1)) (.fork (leaf 0xea1b432825) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x720dc19827) (leaf 0xe6dc6250)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c668cb)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x118e2a26c)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1322240c809)) (.fork (leaf 0xde19c2782f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc611421803) (leaf 0x101dfc260)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x121812)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x136e664ca)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10ea1b)) (.fork (leaf 0x1d21a432849) (leaf 0x14a864))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xf4de2258)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xbd5732e4)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x128649276)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10d613424)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdbdb035e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x14267d284)) (leaf 0x3e8770eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 15 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 3 6 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xed5d3254)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xb4561234)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1398c2)) (leaf 0x1141df)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xfe1dc33857) (leaf 0x151872))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x107607262)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xd45a1246)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13be70280)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x5d03a)) (.fork (leaf 0xe21b43582d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xfbdf03de)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc4d82302)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2023f44087d)) (.fork (leaf 0x18624c41803) (leaf 0x2b5))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11361f26a)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe0dba372)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x147e88288)) (leaf 0x1da3ac5686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 32 1 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 5 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x15069928c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe95cb252)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc738e3)) (leaf 0x31c3385709e11e2284300e)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x138840)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xde13c1780f)) (.fork (leaf 0xf21d432855) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x103e003fe)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x122894)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1408d0)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x85)) (.fork (leaf 0x1d61ec3786b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf8dea25a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc157b2f4)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c651278)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0xa213c2684b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xb613425843) (leaf 0x110619430)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xdedb624c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd619431843) (leaf 0x145683286)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 23 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 13 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23dc798e7)) (.fork (leaf 0xd219c32849) (leaf 0x149862))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xf0dda256)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb8569236)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x124e42274)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xde19c17827)) (.fork (leaf 0x1021e43b859) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x10a60d418)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xd7da8248)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13ee76282)) (leaf 0x1da3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x640a813024043084)) (.fork (leaf 0xda1942682d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xfedf63ea)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc8589310)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x133e604be)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da394568a5)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x115623444)) (leaf 0x1be36c6585b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xe3dc037e)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xea19431825) (leaf 0x14585a)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 18 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 2 3 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 11 3 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 14 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023c4778ed)) (.fork (leaf 0xd219422825) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xe65c5250)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da394668c5)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18620c21803)) (.fork (leaf 0xde1ac2782f) (leaf 0x168eca592))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x130830)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xcb58f240)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13666527e)) (leaf 0x1ee39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x112a23)) (.fork (leaf 0x1d21a433849) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf3de0258)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xbc5712e0)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb615429813) (leaf 0x13b846)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1622b41882d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10ce12422)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdb5af24a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x141e7c284)) (leaf 0x1d638c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(inc h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 7 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce19c31827) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x12a8a4)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xb355f2bc)) (leaf 0x11318f)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11fe38270)) (leaf 0x1be36c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xee15c1b817)) (.fork (leaf 0xf21dc33837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x106605262)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x123816)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13b66f280)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x5702e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xfb5ef3dc)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc3d802fe)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12f65727a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x2023c440871)) (.fork (leaf 0x18622c41803) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13583a)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xe05b9370)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x144858)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x390360680ca18822024) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x129822)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac728e3)) (leaf 0x10f18d)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11be3026e)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xda1341680d)) (.fork (leaf 0x1021c437869) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1035ff3fc)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xcf597242)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1386694d0)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xde1ac3184b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf7de825a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xc05792f0)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xea15422815) (leaf 0x13c8c8)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xde19c27847)) (.fork (leaf 0x1021f43a86d) (leaf 0x15687c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10fe18268)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x12681c)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xce19431823) (leaf 0x144e82286)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(prev h 4 5 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xe21a433865) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x12b8a6)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11b806)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a844)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x15a29416825)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1528f4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x109e0c416)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x124818)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13de744e6)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x610a212422843084)) (.fork (leaf 0xe21b43284d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xfe5f525e)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc758730c)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13365f4bc)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3544e895)) (.fork (leaf 0x15623c45883) (leaf 0x63e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x114e22442)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe35bf24e)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xda19431845) (leaf 0x149e8c288)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 6 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(finish h)⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 14 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca1d432825) (leaf 0x14685c))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0xe75c7250)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ba36c6a8d3)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0xde14427847) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x19222424809)) (.fork (leaf 0x1de1bc3382f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1025fd3f8)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xcd593242)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1376674cc)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xde1b435863) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xf5de4258)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x11d80a)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12964b276)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xba15426845)) (.fork (leaf 0x102a03) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10de14426)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdc5b1360)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x142e7e284)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 23 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee5d5254)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xb5563234)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x121e3c272)) (leaf 0x2023846e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xf616c1d81b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xae12423843) (leaf 0x108e0a264)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xd55a3246)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x141852)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x72064)) (.fork (leaf 0xda1ac3282d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xfcdf225c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11f88e)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15224444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x113e2043e)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12789e)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xd219431845) (leaf 0x148689510)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 1 4 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce1a433863) (leaf 0x14785e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea5cd252)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xb155b2b4)) (leaf 0x31c3385709011e2284300e)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11de34270)) (leaf 0x10e1dd)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea1d432855) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1318b2)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd159b244)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13a66d280)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x87)) (.fork (leaf 0x1d61ec35863) (leaf 0x14b866))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x12e82c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x11e88c)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12d653278)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb215c2a853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15787e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x110e1a432)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xdf5b736c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x145e84286)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 0 3 (by decide))⟩,(low h 71 [72, 69, 67, 87, 103, 7] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 31 3 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 13 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d21a433865) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf1ddc256)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb956b236)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xae15429843) (leaf 0x125643484)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x620bc1682b)) (.fork (leaf 0x1021e434839) (leaf 0x1538f6))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x10ae0e41a)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xd8daa248)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1428d4)) (leaf 0x1de3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da1b42682d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xff5f73ec)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x120890)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1346614c0)) (leaf 0x1ee3bc738c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17a2ec568ab)) (leaf 0x15a2444688b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1368bc)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe45c1380)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x14be9028a)) (leaf 0x3dc3f8780ef1cc3385706e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 2 5 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 22 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 70 [69, 72, 86] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 14 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 44 4 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x114a27)) (.fork (leaf 0xea1a432825) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe5dc4250)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc5a8b3)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11762744c)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14620c11803)) (.fork (leaf 0xde1ac3382f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1005f93f0)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xcad8e240)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13f8ce)) (leaf 0x1ee39c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xf21a433849) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12c8a8)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xbbd702de)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xb615429843) (leaf 0x126e46274)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xf61ac1d82b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x154878))) (.fork (.fork (leaf 0xb212423809) (leaf 0x10ce12266)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12589a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x14167b4f4)) (leaf 0x1d638c6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 15 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 22 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 7 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce19c31847) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x12a824)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb2d5e2ba)) (leaf 0x11018f)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11f637270)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x13e25c0f817)) (.fork (leaf 0xf21dc33857) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x105e04406)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xd2d9e33a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x13ae6e4da)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x5602c)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xfb5ef25c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xc357f2fc)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13d8ca)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xda1ac32863)) (.fork (leaf 0x14622c41803) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x111e1c436)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xe05b924c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x146685508)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 13 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe7dc838e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee3cc6b8d3)) (leaf 0x10e18d)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x13a2340e80d)) (.fork (leaf 0x108a0f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1035ff260)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xced96242)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13866927e)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d61ec3686b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xbfd782ee)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x13c848)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xbe15c27847)) (.fork (leaf 0x1021f43d86d) (leaf 0x185703604))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1348b8)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xdd5b324a)) (leaf 0x34c3985b0ae15029c43026)) (.fork (.fork (leaf 0xce19431843) (leaf 0x144681286)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(bitC h 5 1 0 (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 12 7 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 42 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x12b826)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xb6d66234)) (leaf 0x16625449883)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12363f272)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xda19416825)) (.fork (leaf 0x1ee1dc33837) (leaf 0x152874))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x109e0c264)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xd65a5348)) (leaf 0x1141a1)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13de74282)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2102202402803004)) (.fork (leaf 0x1da1b43584d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12f8ae)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc758723e)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13365f27c)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17a2d44e895)) (.fork (leaf 0x11e23445883) (leaf 0x2bf))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x114e2226a)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xe2dbe37a)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x14968b514)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 1 7 (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 6 5 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 14 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023c4768e9)) (.fork (leaf 0xda19422825) (leaf 0x14d693524))) (.fork (.fork (leaf 0x720dc19817) (leaf 0xe6dc638a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1da3ac668cb)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13783e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x15222414809)) (.fork (leaf 0x1de1bc3384f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1025fd260)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x121892)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13766727e)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x110a1f)) (.fork (leaf 0x1d21a432829) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xf55e3258)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbdd742e6)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x128e4a276)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x20230440841)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x15587a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10de14266)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdc5b124a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x14267d4f8)) (leaf 0x3e8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 15 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 23 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 19 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 3 7 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x148860))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xeddd4254)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xb4d62234)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12163b272)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0xfe1dc33837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x132834)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xd4da2246)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13be704de)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x6704e)) (.fork (leaf 0xda1ac3284d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xfc5f13e0)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11f80e)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023fc4087f)) (.fork (leaf 0x18628c41803) (leaf 0x2b7))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x113e2026a)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12781e)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x148689288)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 1 3 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe9dcc252)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb0d5a2b2)) (leaf 0x31c3385709e12023c4300e)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1388c0)) (leaf 0x3b83f0700dd1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xba1540e815)) (.fork (leaf 0xfa1d432855) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x131832)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd0d9a244)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x139e6c280)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf95eb25a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x11e80c)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12ce52278)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd613425843) (leaf 0x110e1a268)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xdf5b724c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xd619431823) (leaf 0x145683504)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 0 2 (by decide))⟩,(low h 71 [72, 67, 79, 87, 103, 7] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 13 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23dc798d7)) (.fork (leaf 0xd219c32829) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xf15db256)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xb8d6a236)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x125643274)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xee19c1b827)) (.fork (leaf 0x1021e43a869) (leaf 0x153876))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x10ae0e264)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xd85a9248)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13f677282)) (leaf 0x1de3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da1b43284d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xff5f725e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x120810)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13466127c)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3945a8a5)) (leaf 0x13a2444688b)) (.fork (.fork (leaf 0xba1342280d) (leaf 0x13683c)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xe45c124e)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x14b68f28a)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 2 4 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 11 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 70 [69, 72, 78] (by decide))⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 14 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 44 3 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ca1a432825) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x108133) (leaf 0xe65c5388)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3946a8c5)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11862926c)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x12222408809)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1308b0)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xcbd9031e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x136e6627e)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d21a433829) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xf45e1258)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xbcd722e2)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13b8c6)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x7e0ec1b833)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10d613266)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdbdb024a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x141e7c4f6)) (leaf 0x1d632c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(prev h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 7 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xecdd2254)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x11a804)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x139842)) (leaf 0x3bc3f8700df1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x4207c0e81b)) (.fork (leaf 0xf21dc2b837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x106e06262)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x123896)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13b66f4dc)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x5a034)) (.fork (leaf 0xe21b43584d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xfbdf025c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xc4581300)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12fe5827a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023e440879)) (.fork (leaf 0x14624c41803) (leaf 0x2b3))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1358ba)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe0dba24c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x101163) (leaf 0x1448d8)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 5 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1298a2)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3ac738e3)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x11c63126e)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1021c434831) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x103e00260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x122814)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x140850)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x5)) (.fork (leaf 0x1d61bc35863) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf85e925a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xc0d7a2f2)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12be50278)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0xee19c2b847)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x110619268)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x12689c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x144e82502)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1ea3945a875)) (.fork (leaf 0xf21a433865) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xf05d9256)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb7d68236)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13a8c4)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7e0dc17827)) (.fork (leaf 0x106a0b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10a60d264)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x124898)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13e675282)) (leaf 0x1da3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2402803004003004)) (.fork (leaf 0xfa1b43284d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xfedf625e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc7d8830e)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x133e6027c)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17a2d4568a5)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x11562326a)) (leaf 0x1be36c6985b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xe35bf37c)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x149e8c516)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 18 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 2 2 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1468dc))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xe75c738c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3cc6a8d3)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x102dfe260)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xcdd94242)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d61bc3686b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12d82a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11d88a)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xea15429815) (leaf 0x129e4c276)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xda19426845)) (.fork (leaf 0x10617b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10e615428)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xdcdb224a)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x142e7e4fa)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xee5d53a8)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xb5d64234)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12263d272)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1422741081d)) (.fork (leaf 0xee19c2b837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x10960b264)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xd5da4246)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1418d2)) (leaf 0x1de3b4758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x73066)) (.fork (leaf 0xfa1b43582d) (leaf 0x14c868))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xfcdf23e2)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc658523e)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13e8cc)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15226444809) (leaf 0x2bb))) (.fork (.fork (leaf 0x10714b) (leaf 0x11462126a)) (leaf 0x1be3746d8cb))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe25bd24e)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xd219431825) (leaf 0x148e8a288)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 17 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 1 5 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 32 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 10 6 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 6 3 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 14 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1478de))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xeadce252)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xb1d5c2b6)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11e635270)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x150870))) (.fork (.fork (leaf 0xca15422843) (leaf 0x105603262)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd1d9c244)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x13a66d4d8)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x4e01c)) (.fork (leaf 0x1d61ac3184b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12e8ac)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xc2d7e23c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12de54278)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x20238440861)) (.fork (leaf 0x20220438841) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11161b268)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xdfdb824c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x145e84506)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 0 4 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 24 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xe21a433849) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xf25dd256)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb9d6c236)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xae15429813) (leaf 0x125e44274)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1021e42c839) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1338b6)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xd95ab248)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x140e7a284)) (leaf 0x1de3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x11620c05803)) (.fork (leaf 0xe21bc2782f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xffdf825e)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc9d8c240)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x134e6227c)) (leaf 0x1ee3bc738a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3ac568ab)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x116e2626c)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x128820)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x14be9051e)) (leaf 0x1101ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 22 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 44 4 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160642f87150abd15ee43185090fce18022b5c2d705a20b322b4c86502e6120c21b452b85c214aa2b3c34f0c4217042dd4563905a20522aec167043d15661a785c10bc216ea2a8c38306fe0bba2a7c381094e0dca2a6c1dd10c9151e41387f5109914fe4388823107214d229bc6670cda21f229ac81910e114ce3a6874f05d914c6438862112060bb43a6881a8a5f158c42f452d8ace217a295c2db059914a610f88bb0435149e04180fe8a3f0c9c19682ee8a3b339467a445b88b62cca28dc45b1661146622d8b2e8a27116c596451188b62caa1ddc3bb1499143e1dd8a4a89ef0eec52444f58776291a279c3bb14890fbe1f78a3e89e30fbc51e44ef87de28ea276c3ef147113ae1f78a368813102451044e98812287a273c409143913962048a1a89c7102450c44e180162842207c40f137d137e20789bc89b7103c4dd44d9881e26e21f5c3eb133d100e201898e89ab100c4c64405880a26021eec40512fd0f0e4b883c307ba258a269c3c312bd134642e869c897f217428f44bd90ba147225dc85d0a3512e642c8510893b2164287415f90ae057a0aec85702b9022642b8088892f21840508495879204521a4c3490599121e435848108f70aec18c44758b32166c43e411982322182230cb45168e0af615e886a88b72c9c0008b28886f0764432443590ca015443544198ea61d54176441785fe016c183441590c6181c47686048827265c4cc84118a8e219a204ca15069e285a1f7ca33146a05d60ba886487db288c45a8a2487d3293c52883d7834e21921ddca4106ce290a1caca0113fe275445789d68017270c005840b081e27ec1ca89af137e273c005840f07d627ec1ca89fd13c627944ea89d7139626f420889ac872b27b44f589a51146269a005c413082a103c4e0840b136610244d18403132a0fbc1dd83d707d20fb41ca800b19e633c4492400b801624ca1cac39512810fb61f6894a87d30fa44ac43d787ae25a21ddc3bb12f10fbe1f78986882b270c4e94413881e102c1f589e713d227544eb89c3139e26fc4d88411933e265c44e899887870f0c4a682f7129d0f0e1e18950881f26d41a989b688170fac20489a087d7102c20783eb07ba0f0c4b9897512da25844b1895d12a207444a7440f880a260a205c40313211026204840507de2612204c403132510164bd800312f9100e4c4833113150fbe1dd83eb12ed0eee1eb83bb12cd0f5e1f483d712ad0fa61f683e912910fb61f683ef19e233bc49143ef801624c21f6c395127d0fae1dd83dd12c90eee1eb83bb12a90f5e1f483d7128d0fa61f483eb19de33b449043eb801624ba1f4c39512790f761dd83c312a50eee1eb83bb12890f5e1eb83dd19da33ac48f43dd801624b21ebc39512750f0e1dd894307860f5c6748ce712350f5e005892887870e5449b43bb87760f0c6758ce912390f0e005892a877724e41cac85b1269002e42b892680130024475800a871b0024474800a87170024473800a86db0024472800a86d3002446f800a800f0024465800a800b0014446800686cf0014445800686a700144448006800700144438006800300044428002869f0004441800286630004440800285ef000443f800285e7217442c887885df216c42b887685db216442e8874859b215c42d88728597214c00542c9909e002a163c80900150b16403800a85871cb400542c18e56002a15fc6a5000d0aae350800685271a2400142918d0e000a147c68500050a36341800a85171a0400542898bba001a143c5db000d0a162ec80068503175c003427f8b72000a13ec5b7000509ae2da800284cb154400342638a9e001a130c54d000d097629b800284ab14cc001424b8a62000a123c52f000d08fe2968006846b14ac003420f8a52001a0fcc527000d075e27b800283ab13d400141d189e6000a0e0c00709e200120dfc00709de00120dbc00709da00120d8c00309d600020c4c00309d200020c3c00309ce00020c2c00309ca00020c1c00309c600020c0c00309c200020bfc4db001105f626c800882f71354004417989a600220bbc4d1001105ae25f800882b712f40044155897200220a6c2cd0009052e165800482930b240024147858e00120a2c2c50009050e161800482830b04002413f857e001209dc293000104e61488000826b0a3c000412d851a0002094c28b0001049e1448000824b0a1c000411b850a000207dc281001103de13f800881eb09f400440f183120012076c187000902e60c28004816f060c00240b583020012059c17f000902c60be8004815f05ec00240ad82f20012055c177000902a60a68000814f052400040a5828a000204dc1430001024e0a08000811f04fc000408d816e001203ec0b5000901ee059800480f302c40024077815e001203ac0ad000901ce055800480e302a4002406f814e0012035c0a5000901a603d800080cf01e4000406580ea0002031c06f00010186035800480bf01a4002405d80ce001202dc06500090166031800480970184002404980be0012022c05d000900ae02c8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x21ba3c7c78f10dd135e1c684d69193157c42f48c18ac2217a328c65110d1193632688688e5f000414a436986d21cba45fc34f029d22ee198807e81fb03f442f40ff81fe217a080c10110bd0416082885e90bb0bdc01641df83be2192167c005059d174e214886e886310c4437442f885e21ba216c42d10dd076e0ed8864839b073443141c7838e218a036c00300d9070e0e188628393072443141cb8396218a2ddc17510ba174a141c34f0b75001e003828286370c6c43545ff8bfe218a303c60710c51806300886291730e344264323864621aa18cc31910d5206640c88709027204c43846318c62219a449c81b10e1205e40b88708c9f20544384117822e218208ac11510c1095e12b88688b131624430458b866214e22c2c58510c1161e2c5886089cf161c43044dd8c9e21a226dc64b10d1110e00484dc887f10fc221887a880b139c26d8a09141628044ff83951126136c504839513fe2804505859513da27c44ed89c30809224e42f812b13d627c44ed89c30809136e26d88b91176136c4e1840513ba271426c8805082613541ee884709a6256c449895c9177136c4eb89db1386101245cc9d513b6270c20241c5838a218a45ac2e505d60b32458c86f095e21bc0b9840a8bf317e443148af90ca06840b6843691471bf44848702913b21940b381e703c5225e1ed82cc9123002426284dc911b1f4448587c8908f211c4b745ef8bde32e2445c5ef196d136e26d89f68827104c4cd4805900a26a2444c7f70fa1221e01e806106012216050827704291fee64a87fb192d220e5cb832f17310f3e13883cf0b06045a0a2c2ff028a0c02440c00505dd21fe5868271161521e65708abf158d21de000833d0fd121d632d864c90e70c1c44883028127024c047843690db0a9c1ac485b895e215e04c821490a7087410a842f00e21cb2428c55106760ea41b041e183c22192427c16f10c9041e413882310f9040e42f81071122040a3c4c0a10cf712bc10a44f9890a0644232427b8bc217a4176427184e213e413d886489f319ec430427184e221a218fc31f10d513862f585ed05d9102e244878888130bdc27c43ef90ce18e447d863487db219c415811f8b8a18c208cc8610232228408f43eb87020df443d4339972e0ce45cc43bb8e02243437e400b87da213c1dd83ef080628c4204800b13860fac4e584e1072a277a005c4e1072a102c4f189f90016284a427c3e914b50fb65378a6d109e29741f68a5e909f100c51684f10a1e13a61f48a58880713a442784db13f2100c20589e4909f283c26d89f513d627b45068a01116227fa26dc40313c2270c202c3c3138d100e1e183eb13990f0e26d884f10a2100c202884707852146209899c909f20144d5484790d621944b6805712d5210e58c8007163520de5a9800516a920be5b086b516c5203e60e83cb183d202e4058c8b0fe63232405c863191611f464645ef996a1d5465944df99aa0e3466b440f99ba002466f440b87d627442078805081626ba1f5c4df0bde104c1f545ef900a26b2209c9971332104c043885e87d3293c1f488690bde2942404c8671056172c318480782d2079c0f04805934a028c4d341dd867a0a6c1b041d990ca076405681dc8feb0d4c17747e9856a0b9414a474b90e21b3c3a547bb80020b643dd47c18fca1f2a3ddc29d052918de31b88668f7313fc27c47a982ea028c10a47a78ece241c3b447a5843a085404c82ef0452088c43d47a381320bba3cfc8711026243c40c4349868e0d223c6c87110821d14409414386de050c1ba449590c210d424a886a8f130aec213473b90c6066c23881c68c071cec39e82ec8bcf180c43143d787ae179c4344755906e219a3a8c8610b0e09843a6c58f05e51d2e4148733103515962b2885e8e7f05c410a472d887210ec177472b81820314166472588d211bc43d416b90d60f2c191415b800a05ac0ad82ce84c321842c382610b0916ae28f83008b5307bc43245a58b5216ac43e45a38f361e5c3ca879905e6168c2d2887c8e0f31bc3ce8c708deb1f2439f442b886222e421546178dc21bf2118cad104622b4a308c6110c2e21f2372c86510d618bc24285db063207640a086d1815a0bba2cdc6e10b351b1e35382ec8d471b7c35146a5997612d465e46a38d4e1bfa350c6e10dfd1a7645b81de8d1f1e7c3d1887c8d171d243a382ec863b0c74435468995162a82343c5910b26181208ec11d10c11a1643281e311721532341c5df0d03170c2dd467f993e0db46504251918e094233ecbe5070a2f9a333cc6f18e21e9c3d482f28c832eec5e6463398560da46164613997e184a317c86b090a0c721c5c38b1991184e1c58cc68c1f1e5c3ca887c87970f2c4354605907a20e443e45fb8dbe17322fcc85f0cc215822fbc83d0cf221522fac86f0f1224643c645f38bca1f422f8c86b090a0c7a2dac86503c615342ed8491117221bc3f386ab0b6917761ae88d106bd176e43284850a9910f6637843d18e10e2e661838b198917662c288608baf1c5439285c68b9b189c31282ec8b8f1aac38045ad8dba16b22dcc55f10bd16de2f287d08b6b1d143e945ad8db60bb20f1c1e310c90a1e132828705e5089e568822715a5168642f86610b01094e1298868849f093c434459f885a235c217459b8dbe0bb2190c32110d5096612c88688b33218c33085e50af5) (ReplayFast.packedGroup 6 0x26062808408832f065c166497f814602842c240bf878202fc1d3497d8bc6177c176497b8a0610224bcc3d507a60b323abc75710e125de0b788be919f0c04467830492eb217c32e858d0a821c5429746818bbe1a024b9c85f0a86163429749718ed61da434a896f8b920bca15fc769057e1d8a4b6c7090e26183a4b5c6910d1925a632d85e50ca5041606488e680bb016402e810492cf12d440941f783e207dc2a8496583fe053a4b1c7990f360bca1f1c3e312c320ac327495f8822217a4aec27104da19424adc21d114a087a34ec8650d3a15324acc7550c9d255e2f287e10fa9225e1ec889692ab09a413c887a92a7241c47a80850bb9254614d872e929f00c4063818f10b925360ac81ca929700d44744923853e1cba486c27104da136a484c6770caa1942483c1e703d6154247ec25f04ce194247bc16d117d070e0e188bd038923d60f381eb05dd23ae06883c1074d23a6153847905fd239e136825f031a096a215c42b10dd2396431803d03d6072246fc87110521ce432748d7806606a442e47438e821d0c176487f8d661bf22a3c67d17e10e36389838d0cda151a43acc4d18c9212e6268c608a2730fc609851290932fac5fe484797822f6a422cbc117a9210e5ce8bb2906f11845c3482f96e62e1a407cb731719202e421882e90072b5c57547ff95ae2bc2393caaf15851c765578ac889e713cc55043e987d229f236eca6314f91a7e1f48a768a23298c53b44ed8a2213b44868c408a23203c62744ed89da144c4848c1489db13544838bfe89ab135447e8bec89ab135447b8bd689ab135447a8bc289ab13544758bb489ab135443f8b9e89ab118441b8b8888c3118426a84ed0a222cf2230c46116e9135634f84d511d22c0a34fc68311ce2bb2341c68311ca2b62341c68311be2b12341c68311ae2ac2341c4f3108e2a8a279c4eb09e62a32275c3e909d629e21f4c4e307d2299233fc1a510d206440d5887510c500b6007800d05ee01442b5802c81070f2c393407f86620304041820100fd14e636e853d0662188c2a585388bab0d3c3a186250d05149640185248b6321142ea452390961ffa28ec84b0d3d13364258522896f21242d8449390921c720b1c49302c5128625b84a082c313340b0408b899a022a1e1c3c31245104e1e189f10826202c50344e38786138c28e89f28bdf19fc2f7491f8cfe247a48dc91b123d25266368c7c928f31ac63e494598da31ea4a1cc6b18f525066238c5a927f311c62c493d9812146a49dcbe317ed24e65f08bf6926f2f8c5fa493597c22fd2499cbbb179d24c65c98ba8925f2e545d5492d89ee2dfa22dcaf708b524ae57c845a92532b3c571492795522aea005c00b153124960058a96924727c427143c392460f0c4e44923938a2772207cccd081d143e665840e89e3333466844e999963342201c4031501134e2018a7e8017100c0058a82880b134c5334403924613a428784f1080a100c517492389a629aa490c4d314d1103e667840e871733041c545ef996217ba48fccaf0bdd222e656888a923b32ac445467f991219fa48dcc870cfd20166428804921f320c402473799021cda407c90d1879146e60d851a8a33306428c4633982e18cc4078c248c6718cc619490d92122434608880f184124363198c2e92132fec483cbe911fb2f4c47bcbbf11eb2ec4475cb9b10ff2e1441bc46116e113de5a184f689eb2d0427a44ef967e13ba417cb3b09d91186288882f106e2ce42308b48906f20dc5ab482f905e2d9222dcb0908b5139658384e489b32c1426c484396021352288c8e90a22210c57f887f161d210e4218b1c91d32ba4473cad511cb2b0446fcaad11af2a7c423ca8909e729d4275c3e914c1138e502841287d3202c1f484f309d6289c50184e287d30fa4529480b93de14764e289d887bb25741ee44df92b60f72207c51d081e137c66d440f881e338a28ec51d1016137c66c480b881e338233fc67f193a202c649467f8cfe329a402c8051936202c64848058cfe329239bc7371932202c64747378cfe328a28dc51b101e30a228dc633186d146628c880f184d14663198c348a27144c4078c228a2718cc61844f789ee144c2308b508a2720dc5af44f7905e2db227ac4f509ee11845a744f7906e2d7227ac82f16d513be27784f508c22d3227ac83716b513be4178b6889db13b42778461169513be41b8b5889db20bc5b3445b88b613b443f8b1689db210c59244e58a36139443f8b1489cb210c59144d98a32136443f8b1289b3210c59044d58a26135443f8b1089ab210c58f44d389a613dc2028a2b09dd134e1f48a568827104c27a84ed09ca28a2209c3e914a90f7626c8805082613541ee84d3108d173e2e788668a17142c020885e87c70f8c43787368bf31d0c2e28621050500de0198035006e17e20a7c34f034205b40a7484d871a2132245c7d1091621aa3f4c0010fd123561a783d502a6053a325c64b10d11ee617b87b88d030d3c34045a58662027c03f45a38f2a1e5c2d285a2852b000414e83d3052923461988083067e01fa42ac34f033e05bc0a74009801221522fbc0090bed1f3e3ed87f70f9d232e438882b0e822052450c37911420dca406c85f0ac223d42964427884e21ba31ac63510cd18e631c88668c131824431468d80021a321b6c36d10191e463c8886e8f171e2c43747878f0e))) (q (ReplayFast.packedGroup 6 0x1c0a56aca5118a9228615d88a0959f028455847ed890a10da32fc65f0fda22e2564c8cd06b92b164378483084d2b0e3a68586958311143ce886e914f0a9444d4115822a229c08b4977834225da0abc86702a6055c431865b0c611d862e787609577028c2c54ab186ea234c1b9489b86c2226c1ad4aaf82da085254cc18503022a644344aad879221aa317c0550c5d2a8e1db86fe954321840508374931b21944c6895f90d621940268485063a01842ed4087810e257a54fc86308e2227a54cc65b12fa193254bc16b0e0523e63b288f90ed52a36375896300060e1c1774a8b8c3a219a544c51f060d227e01f81c48b570b542d5474190562072353c7410d4d086610e889f04312a0e38a86fe931b0154372496b876a2632353c6a712d52a061da8a6694ff1bf443f86b10b9927be176874313dd29be537886694fb09dc21b45a190be14242d04a77908229da53cc73310822072328c65104e2078a53bca4d10dd29d62e781c894df18744044a6d896a2062080c0ff00ea04024f8c33b01920efc4f84a6b879202841b7474d8b1a1d32534c8650aa205a40f081f703e60faa533c2a708d60bfa532c1c50166071a531c7150e012986150830694b70cf415c895094b3053417747f390c6172c3f986009413218c2e587e10c01234604f88d080af015c43549a3872a138c09589ea81ef0d5c46e835881eb03dc07a854c93430d9c17944058ff629cc432886314be27142028a7b151d137e26f89a0927b282449e451393462824289473789be1cda276c7fb134628241ee89b309da3192319ca090c6524863fd8920901726cc40544618ff626cc1ee8461171913be4d984ee8d071fec1ee868315e113d64d984f4925b26cc49644d38ff6134a52bc7fb08090fa61ee87fb07d1100e3fd8402906f0f743fd89b3106d1a7e1ee87fb0d3d29561ee87fb0d062baa279c7fb07ba13ca275c7fb07ba13aa271c7fb07ba138a1cac7fb07ba0e52493c00b124d246e26f891a8bdf137c2f7491f89be247a402c4df1009243e26f890e9283268c4a0493f934624fa28cca090a31146e5048c0b0a35294e4d18c4294a3268c6224a4f8e3222e2526c171117d292e166834905720dba524c19f03460b32523c86f02e60872456c86904ae22b412c41ad835a06bc1664a458c3a21a41368a1f115a095a521c87915562aca376c7d70fba21f231fc6ed112518f631f863d05e51b56431825f03360712369c6d30daa0bb2520c8630c1223e42f34a3f867628f62a885dc94770cb401d830486c70d8c1b28214947328042ca89fe88272ef433e8412946f1ccc4b18768946b21a40d28a3384da095a518cc7718f21c1c62f8c62945f218c27f8a2d8cd61802515c3dd0ff629cc2794a298e72224a513c329065621ea512c51f05620c8a28bc70d0dfd13f628b84fd0811288e432826d144305cc0f04a1f8c3a080c50ec26d04b1286e4358883174928664418ba0942f0e2c48e8613140d28563f389a6888f1e74223886e94270efc19d836e94230f2c18c4a0f890a12443558a0d8fbe1f4a502c65b10cd249641486930ec5002e3fd8925141a29c45058a0500152836269800a9417271452e49a398721d5c61d47fb9446173c51244df8ff621bc4d1886487bb282c1ee850b09bd282e43184df00860f72504cc0f076e3032503ccd3081d281620284029407066c4fec48108c927ee42f80c504be00c407f47ad90de0aec12ec481084d011e12e8584805f011c017885c8817102c43747ab8f5a1eac17949f9834a069c3e5494d83ce25324fbc3b707561bfa4fac9c7130a0bba4f9c3cb0e420de2246c48d09061f4a3c7c2b306fe2282095ca01025627fa155c2ab0f1d27c61d583a693df1a443b149e981921bfa4f3c2bb077e0de24f2c589041e1612208c4110a8a0d7a4cdc85f0b1e141c4cd88f391e623024f1c5910b2621f24cdc99b10bd2786241846493bf217c33585090b7127763f1884c93b70a7c4e949d990ca014c432848902e6068c21b49d3856e1cba3c3c03510b90aae1558786885f109c21782b301da0bba199c33305dd26be434826d135d27466318c728b3f2a140fe8a86887721bc0b4843b0b3d135e539851088ef11dc24d84d688272f141e1cbd917dd0e561e183950825273e4158866939b021447a49cb974227265bb8b8a8c1b2a143068a868f8b1f1432749c7810a0e0c2ee49c5950a07bc543438997ca0e245f349c190c60bbc47a8039116526fe43080a1022926f60ff8201059912ce42084b310dd16f6568863d15a504f62de8282826f28044ff8137027a0bba4ddc28305d926e64308273022926de5e489b597ba2fc24d9cb3505522cda4d8c86904e626be0d2824e935b014c4a749ab8b8a0bb2123c601048e181a4d4c7db0fca21f24d3c27b0f9526966338c76934732542468c969343246c487838b123a13a4309850e933f2acc563499d8a7a162a4cdc5070b1e15924ccc7df0e6225c24cbc46d09f1152e2a5858a932b217c2a2866b1191221625781731109098e31882630c6d264e42f858d0a8214ba4b8c96312e1031e23888630b961fcc3b440c38186031c16649918cb625f4329498f8e161c5c307498d88e2262e01f82fe916f086445b821a931325540f047538ea610642708408930f1f643e948b390c6071c45981cc930b0a941bf83609307218c0a288f5038d) (q (ReplayFast.packedGroup 6 0x1c54356870081e302c4078895a976b0a9c18342ab82ea0aaa475c8eb10c12126422884897670ddc452837897632b441158ad2975f187443480c9031a097c50f4b0190d2132430a461f938621844f58a3909d5138e4e184e316010ce655a8ac70671080e101861f10d12d960508b64975b19cc5c74bab8d521abc1764ba98fbe1daa5cfc6190c360bb2271c4e3072a28e44f64b9d8cde0efc56046b78d6e1ae446449a18bd60a0a374c3870dd226825cdc0a117112e6626c8adb15dd2e5e19e82cc972b02e41774b93814e08525c6cb1718a12e261b788dd06e12dfe5bf8812970f104c58b478f8aa21e3c1ba809705dd2e162e781c497030d6403c836091ab05c446a44d995f61362405cafb1015139657d84e492572bec495445b95f6116a41bcafb106d2dfe481889296fb207c4f14b7b85de1544150835e8e7f07fc39f49a193420bba156c33d055a1cba5bac89708d61192056c0ad0156072a5b9cc5d10de18cc633894909be1c1c63b424f90d209b412740cf819e013c42e49cd86c20d7415089cc96e30f2c4f98b6716092db60b9843296d70194034836e96d3015c21b4b6786f201cc1b744b189622062560c3a906760e9a51ac59b069e2c2a2b1c8710d9e158a4dcc86100aa26e2478c8710dae204a454c65d0ca51cf639e8b248cc720ac43344479582111c177463d8c7a219a30ac869146a22a44d74607950a185454345bd8b7a219a19ccadd15561c9a144c2470512181a199cb9717320ce419946098c1223c430346578cae198c43e40af84de086c0578214886302c42184481890210ca5b2c26f0429097612e886e8be321ac28f85f0958b21bc0b98ac496c71acc5a04b618c42188c1764b5f90d6122402a83188a3b147434d4b5d8d56145a072c0e501c60c12227c491089e1f425adc48910d52bf61a0881292e71d5440c447d88fa1f8443148ed90ca09b40d285688a87217c2a188ed12e52bee57e826715f5100e2018a7314f52d665d7834117591246248886a96af219c415863093771d0c4dd459d90d60abc1bc81490641165e2cb859d05e52d563aa8818954700ac0e6452787562a8a061c85f059a030c2934b53810a03f403e835e96a3218c32d8a08969f1d9448287688c3f187c4334b4d83da07a443d48ff8fa623fc3e448e190de102c24482bb11c2174a5a5c3a9054e105a129ca5f0dba218c5478a91138a29c4288425190d2032412f886904a2094a5a4c59b0df92d1e0218408968b10d421b4b3d830a2cf22a1c85f0a8616342b24b4387be0f8433741fb98e620120f9c1f303f615425a0c6d70e421bf259ec27b0f71269e3f089a6925324a455f8aca965b20ac3b14a9586820cec4514a938d661f2a528c8671056098a50ec011002e0d2415a83bf06dd262643481a514392506064864c927f21941c0837d120e2622429c85310dd24f649e89408a37146c4a044ef8a3624fa26cc4d909dd134e2698a928807100c54a494194a22502319ca5118ad13de3198beb180513d627a89b309ee2e02529c4f516f919ce27a8b7a8c6718cc5294519980e1462337c0d316591246248886484cf19bc433867304ce217a337c8630cde219a217c42f10dd1b964af86e4965306dc5944b0b916a0b3444b8af093b70efc1e58b3c86870b8c1a189da948f03540628b0a8fe711c43f944b3908212cc523494d929a218a514ca2910e12cfe1e989da818f11ac06349238c3a21c2484c90910d1205643888290e66205246bc61d10cd0b8617088d68db30f4c15c8922893f1d5424f42db85b60f7c52d454b8db2152a353c6df0d4d25de1ec833d053e1fa212bc25710d11eee1f0897688ef0ecc23b442987a60d1c15c87ba828321bc0a0814b0851216630c85c10bbe0a0a044c08701111a6615488590d311b7649086dc967b1c443814b3b8676279a455c6b30d620bb208ec8411125045e430811d1156045a59cc82d102d2cde1ef83e105992cd630e864e901319ac4044b33980a1462598c05310b92cbe39c882911252cb606a82cc9657142428582fe9653258c2e48764964f218c27f8a08964b1714141421f84da05b410f4833906622e227dc4fb081122ee06988ba9647032c06682cc964324f449f4b1f8e0e21ba58ec471144e221a02bc05710c92c6e388870296332fbc58bca53180218ca097c12f0b2a218258ac3b70e220a9c1ab428985120bca518c021003e28044ff8137025e217c51c8860940f31246288c691292246c1c58a070c262474518890e866f2e5c19b8b98866b2e645cb833510d50cde19b886a909321242894b138d621382363c6ad0d8d2c4643281a50fd92c3e2f587490f912c3643181cd112a072a585ca8310bd268e4d189c3072a27b44f58a39017a275427149a390be275c4e189a2961306540cc82cc960f172c3f08762960b05241774b03958e2b6a516c8630a1228b2580c85f13ae268a403c80710c908c6118822710f5274e14d82d113a52bfe4158a3695d306bc00682e100662ba212bc2571152093a57cc6d70e42228a57bc86b063e234c18e4af1856a0cf44914aed90be19ac57145178d9e145a575c29b06112ba6166872b10b92b8e42f87150a122302570c6cf0e221bfa39fc4af0e7d0276065809c95b32b4431e8ad2919b218c12f81c6910f0c0c466830090db0edc388886c813b027445d4145828a221c1774ad7876e) (ReplayFast.packedGroup 6 0x45608a886098f700f45664c6d95a22b4c55ec22b157925be18688948f4f25bc3d3408385820b2c2ba808298d700d41814c6595a22b4c56c822f0456220260acb170c66252663389490e0e3052630cad115a608bc115851e98b718cc6334c598086232225fc057097d315e5b7886b1706220c604423f847e232261eca5f10c6219453989c518793156018885e989f2e2c5d0465184ce1942626cb4d11652fae431803f17d50fae19d83eb06f12bce57984e4989731bc2238c7096b72d6c432460389c2180c3e84c4796ce2c160308b04951f2a3c534430b86160bfa48ac7cd122a1f22622c47d0e721f42621c19511a92e865d08aa6988321c441686230c9d233601f88cc987f09dc24b430b86160bf223ac47512c530f62888688987701c40468ab098730c9c1674c3788fa1e9a61ac689156930ce344872698630cec617c5510f451ba65f28be707121ba2616c88b0c251bae5bc8b8a8dd31bac3744c2b962e2ddc5f78b8b17b230a65d08aa71789309e50e866e943328645534c258c0a2072611c86b055e0c9c1904c21856a2c8a60fca27169a0ebc44a47a386f20dd415787a295df2bbc26c4c1d85de147c1674a5986f22d9c52c4c1b807a0cb41814c19814202ba60bcb3312862b546338c1598ee243c3b04c1190e22d842b1472f856a1cba4e5c731141926964e58aa6912b0c1c44a830489bf250c56a89a509bd05ee637817b18e10b8639c895681772f1c5ec867d17dd013e02780bb05c116fe2df85d11341210e2668514822b028408a4837906e220c4214c09905e210a5ffc6ab0fa92ff6568822f15a52fee41c8892901b173c30045058a0a163c4064bdb81d60bfa5b9c64116e52f5e43485e50c992ee63988956976f2194242886a96e724d4590423f847e14ba08fc545106a047a4e5cb8310d62dbc44189ca96b31c4446441fb92862b540fd4afb900a1d8255ec22f05dd2aa61c482ef070f2f941c38be694332e0c4358b791716286254dc35311e907ee6338c5118ee318c0fd87608d2f06dc0df85c9146d067634b819c938712d444944fb89c213ec17649b386a60bca4c5c8ef131614ba48ec50d03891b560a986d48ff7247430946a5895e144e0fb886e89ab1a945b943dd96b2270c54d8afb0a2626cc1ee87fb09aa2ff2503c6a5140d28ae54d89c31455137e35284de89db2d6454d89c315f613b2421cb591085118654d89c315f61182341c9c315361a0a499cb59126519065ac864087d3270c1f4483793862a6c41b469f93861a7a52ac9c315362952279c9c3153613ca275c9c309d50e564e183948d132a6c34449279536249a005ca9b00162aa455e438b8d4a0e2a309c6a50c252a9e5ac8bb6954b2a6c5534a6995362a9252dcb591771285e27087d4805b00d4016498b876e0bfa3d5c153117d033e01a80ce8ef7059445f47618d4a247c50b448b8eae1d144f0886e820b26f4082417b888e0d4c3d5408f82f6023c43886b50d661ce452d872b069e166c59a8866886700fc07e440b8b9e1d9448a8760811f21c4435808f02f60934124873918320b544fe847110c6255c43380c70eea301a047c24302f6092411d80c9018221ac047872b0ad6296a14bc7e10bca1f2a0d9c47d038d023e15d834f0916173c047829710ca12240f08437016601143bd85ed0bca218c0a981b310ce12bc205843310e21e74415859b169e1bfc1db8bfa8ef7023c4328867095e102c438882b0c3a3022245c85510c90a5e39c887082f708dc124875717b621c45ff88710eae05ec3708b3510cd05ee09381390276000406280c110e22f6c4bc875710d60aec11d824d049213844c586ab0d6622ac2e688df076a28ec257817b01c600fc1af835910c60e0c3aa87e10baa170c3b4877b091630520bdc6ab0272049c43880010d66173446f83b5147604ec3ab82ff052e11f422785c300021734093813b0eae12bc221817b010e28145ab417b86b205ec4ac8a6917d10a5e4388c170d9e1b5c3558a3b095e2f5c2a8829718222ac260bcb3510cd262e4d38be30f96218c23e83b513152ffe395834f014a305c331889f17fe1f2a44fc47d0fc2227c4314c199056219a60bc8710d66166c59a8866982b05d4609c4470ba5237e43886cf11bd3046035835e958b12bc5624c0f9536270c34f8689141613ca254c08d17e9128e25184a91699303623e82fc9817010420447ff8ffe1362604c74503ee1e043e44c0791622192602c863007e2fb2601c85b0e59300623e87ca966b21c44158b3497ff19242f6859b0c9d2fee3a2885b0a3e0bbc3968147088a0bf423e876897ef236417e4bf587961c841b8429785de147c14b830497db218c0a98beb88f207125f4c3410d9e0d7a5f1c7df0e721f2a02fc07d00be2c12221c3c708852f860b9895a97b70f841ef872a97af218c4328807091221aa59cc739141902de07680b703992b3623c82fc90f321c43678b388f0b2b3443c477b8f0a1dec29a462f8c5e21aa0fbc8710e8a20620f9c1f703e60faa5eac8710eaa256448c881691df14bc477852c97a721c440c88b90c092f3e0c98864979b18c41438634953b054c47b4a9b9536080c54e4a43957e2b2c5214bc382ea256a5c6cbef17192f0601e832d110d2efe56a8c66900702e42a8419d8f321daa0cbc19d032d142e401880a8087142c021886280ff027c19f807e9777)))) (q (q (ReplayFast.packedGroup 6 0x34b62e5882b0ed12ed62358bb49a570adc14a449590c2028424a4d298cfa2fc2693c33d05360d7a0b5c86b079605ac44c83209a4b20ac43840af815e0bba218c431084d31ee1968c7a9a47217c38a899a8e9f080c29a45df8bbe1d3a217c56903c201142174d2199e22bba68fc16703c202e44ad4d1d810e28143184d1b85420c223a0c61d0e81346638f887c9a2f1b3c1528cd68da301843684d15864e0abc0b58701076e2982689c37f055e27ca688c5cb1659327e03b8c9e9a1f341c24281911a1a30bc2a88317156222bc04f88b49a1b079c0b381e0927f219424281911a0e219449f85509a17173c2e581ca9a1309c447e4a79905629e249fc167127d29e636b8a789a0f21940c8848514b534164358491086a0c64681c8d90635245e48b87ca8dab218c23686d4950301042818a809a03099c12f88c88203217c1da8100982b2a445ee8bf1126a2ccc28d8bc517b22fbc60a407980f201ac1ba4cff859a15ac67eca4916612b26564835a993f02345648cf894c724844328a7314f6327a219c6ab14c5045e42f825f086501f600f8019012e15441ba407380e6045c03e807506b501ce035807306b533ee42f85450e2214ba67cc08d00ee0d6a119c267040608cc3264cf792f60bb267ac3bf05762d9a679c86310be00fc080898299e3138c4908a7b151e1a0a677c86f05720f7c5624ced98ee1d86487876099d721c4367864e99d314243f8860a8c37186c2c54ce78fc21f2a1e2c861078a03444dc4ce598ba1de462f4ce3957e29520e4c1c910c5338643089ed02561a7a66fcab110d5167e438859b0c9d07d65428a8710ca167c0fa4a678752299a0a1c4b50142050a1c9c35b06820d6c1ab8b1507261bfa66ec34106761bfa66dc8710dae1e325d1c7150dae2e8a66cc6e109c123c6438884111e1335e1a0837f1135335613d87d4849f080c1274cd39682218252dc1eb009a1a724eec665104a27720d4c8050352296c63a4cd190ce33443ab8cb699a321c443388b10d9e11d2667c97d192d33362e6896699971fdc343467b82e619ea3d2c16d0f491d3e3a78282994309c46504cc98fee1f52663c73310dd3316438864f1126080c2594cc38b9a193a660c34705c532f61938cbc88cf190449a432b88ce0cac4394cbf82ce0bba65ec2af064532ee13b88ae99730a243b44cb790e218742b14bb991562ee2221c4ad088511d6438861d105a205a130c4e704c211d265ac4af05762db2659c6610ca532be0d28cae9963068416680530ad132be264846483eb07d4177413f828e04fa656c04d063932ae3f087390ec504fe09f85d2965f2cbc4384ca78f1a21ba652c223144d328e177851f009a0c924e8c721114506a64378c5f087a27420d0c1a9034132860ba8436993f135c64eca0b151d0456430805504ee045227ec4fd05d92d4e5798b5288eb1e543cb84749937015c02a8584911f027c55844df89be19cc44746138cb62e7c32645d188e213e226bc6dd09ae29a209ec5d10279045643083c9022902ee5e880bb0a8e2c5c28c8612993301341968af68343068416643a7877e0e9a64bc61d0cb6193250bc7df0e62285a40bc8171232193a64ac65d0c99324e56d84e4992311f439887d296a719cc5a9488f971e223a647c843097d323632187c89917006c00c801d138132265d2893298d7079c58646cb8d961f4a466c8cd10c50b8e171872e989f0b5c635440f90d62e0c4418c4e87170e2c2074c878d561f32642c65d0ca5136655f84d89907139427a4c818cba0fba63ec0bb0a313016434819b04a12f2e5298b8e911f2e94447450f952230fa274c4e90a1d165e500859713fd2f262e789a0823f219c30c865d023d2e761ca851096a72e3c57acba5152128ce434818d14652ba601f83ad01fd296e624884a939b0ed44e6474996a6217a2dfc7490c3216fa495c011001e2ba227ac92b09e9116e22d84f4925b24ac49644f188b624b21c5c38b09e113a61c584e89267296c4994aa594b62f2a548ca5b1791134e2698aa48807100c55244e595ea1392534ca9114d12dc61698b9c967b1c845b84a4785ee166c52345058a0a217a562cac510dd2ca60c08b3c948b06fc594437b870612bc19d83bf01320aec1bd48ef8406291236cc75712b10f963ab83e4840b080c10246ad91de217a156c6ad13010a6614c82ac889f11f4227434387a60d0a268c33d0db1057e2e7815e82bb173c0ae44bd80ae12f225dc0570975066615e84d0805b06640164a9d91aa2a74526480b980a202a5d5c4e117561f3209bca0113fe31f409b44fb841e13ea067c2df019d31c60c7818b0599295652a880a819f063c0674c1796422fc460b4c6f842a01c410e4683957e0ce226cc68309b1311e0ea82ec987f24d45ee8b2117e22ccc26fcc5d10de312438384de8e3b1a2438e4c05955629525d1c6ab0e421c12309cad518a2319c6318c7718e6243c30949b788fa113c398488f94b626dc59943c3878614620e4c1cb111e0722202c40514d1094e1298a68954f2e8c553419590c6097c0ca8c04949708045254a4f988e0de2506c7e30ce2293a098ca01026227fa445c6ab0e722832309c5ef0e6e0e2c44584f10c26103a54ec5cf0ed100b6066802c8feb062c54e46678c9e20b4438444b987e2182224cc6f18e2199c22584490fe931f60028596839b22cc0e685cf0ec5) (q (ReplayFast.packedGroup 6 0x141e283850d05e62a6c0e6496b89222bda3e2c47105aa2f023b2c0851a85122e1538c7a872f1aac5f142058dbe1b84434897d1531026e15482a712c61ccc3b2406780ce118c433886910ca081437086df199e138404d423388e221942428bc113ba30ba102c86710d208142f28c96840b2194433820301360812103c397076e1bfa102c82b0f89019e432806705aa21aa033c86b10ce080c434867f1b6a218c238848b090a17440548db704663254486885f13ba0ed44b58a9f19e60a9c033409b90c611c443382030cfe21a41198c9510be0ed44b5803f153e33cc1538a650136019e0af806702c6081c1024db7840617b42f5859f105536d643485e5192d33be37086df12f9333e667886899db319c4a28cec902b0a84182404f872a138c4f5804f13a910be3678814834321944378173090633bc04c81a1085d36ce36387009b63219448388989b5f1cb42238ba8853b0a743974dad813e19ea6c8c8710e662cd24c6c731160d06060c086c71b210d664c6886a81bf1aac3a340dd81be03741ac4033818a00cc67e489990ca078444c81e28e8f17943e6468b8e8e09ec34586b30f991d1e3a386b10fa51a2e13d868b0fa126ce17b82cd10ca067c47b421780de01ec10b460d8c1a26cc0fa4dab8dbe1b842cd827b152536a636b811c98231ac43598c109a231ce468848cd90c606344664da785c605a41774da590c6172c3f082bf04f632e26d1c3ab147d1d0e3a1887093fb11c416a89fc9b4314cc47844df89ca137a3a1c7431a2320ac489489185ba32ba1e6c7f11a21050e1e68890815f021c1f7407d896a050c03e80ae9b3f0b3444b87aa82b3079c0ac81ce9b3b25cc25a8b6496bf21ac1e482bb16bd366e5e7849114b50afe2e587e1057d289651282ee94a329442e582891a592b5e1d48ad69b332afc19c45e78c22179a6cbc06f116d0476420811d1206204a468c8d11615365658b867d17dd364e10182569b23178c4bd4d8f90c62f3c459890710c9363607180e906b1362e30e865d12b9362643582af064205245d94d8784ee01540f24a2190ca120c5104d31808614b2690c9670b3621c267bcb3510cd2a1e3aa859e8b5b218c0ac81e70391152643885ad0f1914ee29d85490b152a1600f80190682154455848c587822b02269c4d3150a100c52b8a5f14ba2314543471b90be0ed438d449d8086127225cc85f008212e24c0c98110c525be168896e920324044324cf18d8e33da658ccb110c9262e4c5885e89e713cc6784cfd802233f266bc6cf19ad34362798d20954706c455146af83021aba502ca051a61050e42081428bbf18942ef4a5b94b621924eecd0d10c91c6638c89dc996b122465a4cbd997a21aa64bcc9710d10cae16a832a997732ec4324c95992a21a22e8c2d50ba132462388c90993332644354ae995d2217a622c47118891ff624887fc922721c440c89130c9d136e26d88689037206c4384d2b85a234aa4d6c2e9135928364138a0c9b0b0ea44a5411d823a21c26c1c01d003207d26c0c2d310d535fe432818d144535f613882149af71b844ce499992ea348c4cc4d798e3e30922fbc7230ff217da6bbc47d0f99261e3fb89869aeb03e40e24d7388fa2532605c7c90f96124423e8b69181607126b8c71f0b36167c3828709020d35be458886a9adb23d40e44d6b9056219a666c59b199935a625684a71699359e2a88bb2984b041c6124d658ade1ab26b1c993133135863a2886e80930c8c02483189abf21940f98c169abb35744334d55807a35526aecd5f10e2061c0c086231ab9357e43886fb0d661ac45b084190c9e20aa6aec8711a4a1ce42cf4d5b8e722cd24b7c29b12de25420e1c1c310c53566399882b12e11fbe3f788250ce92e4e2c580a304da12d410a4a7781522e4a309c0a30cf5095612a86b30d6221c43098d5710bd059625a88bf14ee05946174613819221a42f2861310cd355e43385cb16c219ac5ab4d55865a233a5bec82516f9354e37d86b30d6221c43ab8d531056219a6a9c64f16c2219a6a8c319086e04b4053866e84ab095443486b30d6217943098866998704b41904b958a3e0c82557ccc310e10b8e0f084dd17290956171866f069e032442f86fb1156092c12a899d10cd25661368aae864321ac190889906450b8e1d0839905c6032442f854510cd0b8e1718001010e1bec3ab812706b21acc4ac8d5110e10b8e435829b05c535465b08866902f205c43846758cea22e26a7c86b0d6a17426a6c86308e200fc1da85ab05aa29944b5829b032d2bee6398ca915f5301643484c91809311e44b89969547218c13d87e7154509fe13f8c469a97187441588189a93218c3308b2b0c012d0e0d284c9168627826a3c04d0a992826431866b14112a8e2e08a2c930323d41778aa30a9907f617788f503fa1052357c6af09c2260265fc471110d305e43281a5090a09b44804917887205346248be5182d240634e81e1009a32fa26ec1e1008a10da26dc4dd1202136a3e6c9170f99351645e81da9a870e0c1ae4d4182ea10da15cc7e1007e218a14ac2b9052934fe435848900aa340c5af4d3d90c611c44664d3b87960efc4514d398e720a5a69bcb81160a0d8269ac5cb10560afa54cc8690c3a2a64309480986be021c40488669a6720a46754a5190ce187443385cb0cb62942698c08714dd34be1da803b16f5) (ReplayFast.packedGroup 6 0x218c2f287e7071a25a43ea86770fee08bc29f829c853f1fd4432429d9ae221f2117c5ed10c61f9c32d89b30a062032037c34111ba149c5ea835680bf002442f81dd10c6179402f804310ce2d4202fc8670012217c6dc83b5119e0a9c1248243047608dc30e805f03ba218c502405f81fa017c4328167113202e44ad405f8a3e017c3a4807b00de0d5c1a0852917aa21ba0eec3b5007e23a2004c86700120934124824304761974432822f071e0a9c252829d01920ea415585e5061e0ea4124824d10ca1294153865d048608ec29e81dd0fea23dc0b685cf0c0228bc6a480430832113c20088cf0126370c14f430f9a620dc452688ce855736e41c7829d0752032415388650cba0024124823710c611e460d894d06e2021c51f429f861e10b214ec38f054e19740048555053a179458988630a7a11e414f8370853b08dc11d8243049236e4117824d10ca12942aa86b30c7217dc3a2865d0c3a002445488890fa219dc24885530aea1c7c38183410b360a741a7872b0a5e021c64c86b30c3a1d142fb8865094a222445486770aa619742ba871f0e06166c1a087d10922110c23b82ab0efe1cf2155c97305562b2400f80230b3118e64328c0310dd16660f989008aeb041c5e945538e16154a2b7c539115515561c7822f10ca197430e8009049a092411b88b1094a0a9c3a287cd1b8e17b42f58863150e166c23c8c1b0dfe253414f855106e2144e0438b14894b11ac2428464871f08bc4328a0d094a0774432824304921fd41c744a58e2a1aac35186a1068613844588dbb19910e3e2cc85cf11ed08be32e800908fa08bc3f387d90fc6242c1a180c910c6092411b83490e2a19bc460815312390d0e432861d08662a0c391871f0dc21b7c27088a9116236ec33b8605020e2062117c47d0cba0024124823b054e0a7c1b880870a7a04f4196822f0156147c20685cf1b720a9c30e8243047615441c987b311560aac4d084b502ea215a155cafd0aa22b22055c0b301562262117c47d10ca092411b822f129a1f82117c47d1056002432e8db9054e04f414f8371010e187428f822f09320e3c3ac835b06822cd2117c2ab045e1d7c31b42ab8012197423e8db9054e04f414f83710a7a092411b84a508fa20ac11b824d08ee219430e8249048608ec1a18dbd083225cc25a82aa868720ac11b824d08ee219430e8249048608ec1a144a58eb21f8459a81c503960d0417a8d36827b0c1c1db813c86e334c44c540ed81da02c444c4343855612d45aa81f70f6621bc3a9848902e62da2155c21d06e205cc2598512853f0ed45ed413d8606010c43988c0801304f400488630fc10a0e38087030dc21ecc4558bc30505002643383430e8a15bc1218865001212ac3fa866f053e187457e872e801321942b78db906861d1430e8973027a11f4124823b054e002415582a70c3a0edc1d48555115215d4397834115ad0aae183832715fa25445c0896f061e1292004c243049204f42b78db906861d1430e897310ca002415387f508fa2f0411d866f055618742f685eb0b36204a155c8a90aea0aac432806900c62b242a881671b610aae16682f700a6252c627889d076e2b5c28f87010682166c64f87af0b7e256c155874c8957187421987150aea155445444a591ea1532004c8650ade36e41a187450c3a25cc09e847d048600245e084a5095608ec12488650912201c31c806900c61544564463993b20b32255c15310a9129657e8b3e868704f423e824d0492090c11d823710de00245e082a708ee21942448853144612ac25281e9183d00262b7813d0b2616443ec88670c3a0d0c32387b10c72041c39180088687092412188a90aea10cc46a83430cdd18e63da88188bbf21940f58d468adf219409e85930b2222c441e88390dd907761a4866e827b21940ee813d04860d243fa866e86930a7c66041fd867626120eec13d1b7209341248243047608dc0fe886f069211e42b786490bca21944a688670bda17ac3a28a8710ca0a9c23c8c1b0aaa0edc183894b0a3e2e0403487f50aa20774166456f849a04f411d824303fa21bc2fb87450b2616442b785d110c915be3e6888915261ac42e688670cba041c2a98bd28aab17b42f5859b0e061bfc2b7899d1625154e38b86f118490d2638a86ab0d461a842708865132e1f320fecc0310c904f609e861d10cd04f66e082a710c617941248243047621941a48557008613fc2a9813d0752299c5958a4d060904f643186610bca194c2ba856d10ca1c0c370859b083222c409e874d000a15542ef81751132256c05c81fd045e18e21a4c8630cc2179432985750ae215b44328249048618042e788f70692333c2aa4dc78bca1d143a387d508d637162488464949b370c4378343091205cc3378437149a0c3c200842c9b8735743e64c03891205cc65a8c99180515562aa859b0b82219a2aac7030dfa1554358858b05da17044334dc190c619842f28249048616642e78dc10c3a219a6e0c65310ca15d447b84330cde0a7c660454b8a7a152a6dfc5090c0136f627f804303890d2606a8349053a19ba6ddc745116221926dcc86b19a221926dbc6770ca5214e0b9885286e3147c04c821b044a02345138443078e0c341b8477b82a21dea6a1c8650ba21794431464b84e209b43254cf385520a9c3b54ccf8d66102254cca7310ca217c4ea8a39181d))) (q (q (ReplayFast.packedGroup 6 0x22ac2cd853d1726204a00ac01518fe2fe43ab88ff157e256c248886b113202e45e8888317062194555843709ba01544f58a990d061c9c2728673171e2e9460a840f16ee1ffc5fe82e3055e30741f8401590c6297c5f68c3d138a010c34184e50ce62e3c5d28c15081e2ddc26c89eb0222367421b83930922021c3e4852d0bda15dc5a44011846e093423b88650012090c11d80110222043c0898b23027204ec096837717120c8418c886b02aa0e0c0bf851f144e088c2ae401193462484201800b15562adc494886710be298c5218b6f125a19f44328bf917a200243ab8249048608ec11b89eb15321a0c272867302520054008813902760f641e9812d01ae31fc6548cb718ba03644358b83177a022c4418b8f126219045d28c15081e2ddc6c883fb0dc22afc39387ff17fa3184044816b06422b24436870106c60b941a188aa8253219c0048757196e0a7417b82cd059600241bf8383046e093423b8249047621ac09484570886357a094c5ed0d661d5c4328a9308fa34e4094429d80121d5c433885f10ca19741248237083608dc126800910ce11dc42f88650cba092411d88e3055a115c3ab8867196e217c32e886b088636441fd8a6f0682021c14e8ac8855b04a4156441b905636441fb82ad1032167c37081290bd62c943f0877f0d1510263fb8790871f11dc0f9848f08850d0e0ba885885cb218c23c8128859701a40328063159225cc43584b515610b06210841f0846109421b802712f201a40328372855b1d5c4338cb7105636441fd859f06820fb40438ac8853b0e0c1bf8d5e851b2ec44408ad882530a34431406f8aa22b2202cc85f0cba1b8429e861b1aca228a004c24300b22184004886f110a2192004c05910c2032c00486b50492090c11d886b05aa15ac438874510ca0154037849102da10da037c8ff0fea218a02cc05900120924121823b10e221ac168829d025201bc004886b05aa21c414e87450d6a04a42f287c10f9e0b4c2fb88670c3a25a429f867710fa1c2c156406f90be1cac43382d505a61d1435a88ff10ca12443a3847d0bca1f043e785f71682236430e89690cee23dc0b6877b0126137418b831500de0eec3678d7880df0ed4153855105fa2ecc071806e855b1c7c38041298486218c09487f510c904a6431847910e20024435829d0e8a1ad41698b4105a2092411b856b0e5601a4032806310be2b8415388670c3a21944a6812907262ac425a8972853b301c435428d929a04a64838551007a22ca02cc009074a016443541258a821ab2058c86312fa020e3f885cb1459016617280830796002435a887100b21c5435086a309c1016642f80090d6a17ac12180b110e217b42f282370c9201643a28a8710c6145c1a1872b025204d40928bb31b1a363a041c2e5016201640048029049208dc041800905aa0a72041c861017a032c35a885f1506219c438874510be1c54430861d0cba3214506828d0c3a217c642865d0e2a28d428082ad1182083c04187290a4a12ea146c7cd01be1f244c3847d092210d4650828d0a1a14040e28bc90b350a3616588c105820a3429f887c86871fd4432429d80b2002435a87cd0fc61f64438834300121ad4121887100b21d1406f88630f9a1f8c3ec82e50e3e1c8c01480c110ce187414e86550a7e21f21a1c85f0686219a172c059001200a435a82430476228c38083bb06820edc38a87090e26217c05e80c110c20b9445180df10e228d42f186b5114621c446d8b0b146a05944bd42e590c6219c49188710c2e1b7c17284e1061e195414e42e590c603040148249048608dc1728b0b08da367c36a80ad01c600e451e430f8e8a261c2fb87450a7e21f214ec6530cee19e443288710fea1d14585853f130e21f20b8c65b10cd037e3f380de82cb015c45740b182ca002435a80bd0162217a0b2c86115f221c2058c7150556244438040738b362a0a02ccc0710d5002602c887110ce1874004886101960334121807300122184121823b0f1213440b88b2280e721bc3a28d9d00e605b44324073859a2bc443540598012218406580cd10d6016457882cc80b3002443080d10476090c1248db9017a21c40b282a7053a0164433807310e2187440b882a80e721bc427878880b30d3c2f2886b10be218437083410b3622ac27f84090792015c0398c23071e0edc43385e510d602c402c830e871f0d3c37088ab10be166c27f85e508121b5c36f866111821c0427d88670c3a25a404187290a4a12ea187c86f16be219214ec00910c203444388165054e02f442f866110d610cc38a86ab05562b8c35186a112220d043978867164618744b4834f0106166c27d87290d5e149425d4165854e218c43588710012218406880bd10be0934124830f16460d3c1e481650e2a1aac15586a30d42166c27086af00ae0a7423e846d190e1f34248847b10dd0a7635587df072e1ce46e287d482cb21ac0048861048609241878b230792218c0a9887108f20a7460d886f071e219c6c8882b068205940fb438f8c3a219a187caf110d50aae3558a82853f11ac4f0429d90c61eac0b78864845f0a9c1838bb51aed02c615383070a3e28240a887ab0162106a02cc745089e10d40ec854d0a3e0bbc02c8304801321c4004886a80bf1d5448940098486002442f80c50182017c047886f10ce2bc4166834f053e18742fb87450d56) (ReplayFast.packedGroup 6 0x17ac62281cb0636256c04c8077011a085408f80d91591137e6548d9909bd06d60f081b5117d10b60b688f7036a0782092cd590b1a049204ac867012a21bc2168731166910b636b887087e70ae423e842c812b0254047885e812b025443841e5809a07ac0f2431b85de086601e81eb038d072e05a80b9039504360b98057044615a448a4095812a218439088650a1a05cc1f98249048608ec43584af0912085410e841b014601c41718057000a2b0a04ac8650a1a05cc1248243047621ac24480551b0e12bc10a8219012a043405c851f06360e4c15886b505aa23d469c88628a1b21c4286886f0e6221043a088668a1b1b5c43844fb89c21cc43f085cb052e1f44549876911561dcc5cf873c823b047443840119706294c5c7892f143619045488bdd12762c844a18bf116662b546338c77121e17bc2748c2d0e6e31cc6318c51162e2fbc0088bd88817102c47c876b08fa070a092c65d0249106e20d886489a336fc43144bb82ea07bc44c448f80aa11de432816f0837122421b43f387e6217c06480bd10c221c420d808f10dd10b65fb82c088371c8436b8a7f14f2219a1f9c3f30cba219a1f9c3f30b92219a1f9c3f3083605cc432441b90e2106c415886688371b5c39c81c1036e090c11d89c3043a18f4204c8670c3a18da1f9c86f0e6221c442086d70e82219a1eac05702ea2c421e9c9eb153221821cec75708a230021c9c86b0a3e12246568a24871f029c21b43778922177a1b7c0a700290d0e321888c861f124426e42ff899a12f2172c32710290b2e3768888858311f415c82fe855b1f743328717104a22e214ec86b17060ccc498422380ae124421b41c58ed623ec3b3401196ee00420cac70112221bfa0bfc5cb0c15055638a8db282531aac3ef87cc8117147c045411395561362045c2a11129018e44e82ee80c33504592405f9a2221c202dc491168900462078bc4801321c400880090eae016c060806901a6018c065885f10c21b5c390870310da2a2c02f405b8012016c06a897910de00443ab8da910cd016e00880090dae016c00886d700121c845a089d10e060edc5b18a7f00c20d3c1ea854910dd018600480110dae1ad4030875704921cac166885f004e0094153894b05fe218c2f28059089e328443388590add016e43080cd12f221bc02d878c80c30f4c6534011802221c430e886680b7189c31286490012033444b88ab10d60f240454011849208ec03085e510c6219400881e710d6059c44c4011802201842f285ed0bd6002443583bf022621ac432886301a60024124823b046e07ac459889900b6029c33780151985044e43587571a4204461df8c30821f21ac1698b9481b312d45aa40618022035400480d312f221bc064885f112e1d5c1248243047608dc030886b073a0e841cc83a50eae0d3c05280a701b2029c1a7886b073a0e841d287571aa6256c47f88651132124405c8c99086e32f4177805718761ee469040d990c6036435586fb10262c3423c895b096a02e461d82a715110366431887110d61d5c37a87cd10ca124423e894d038610dc02b8b470b36204c4ad84b5187636244c040618cde049c096806101b2008c00f87571aa623fc4328167021d036606c86fb10ce2cd206cc7cd1ae62192030c75707320e841ce8bb3074a044443580d90aa2016c0308c7b01be22ca088c8631aa623fc24880490aa1043e24880dd85c6256a06cc8950646124444640118022218400487570476028406c85eb0bda348453b8b23027604b4535886a81b3004443080a1019a0024065887112f221bc44b8757047621ac1e4808b0d6603640508757027604b41b78d05096a1f440fb875c81b31ac4591834f199a29da045c0cb049208ec37a8491086a10dc0538b23002a04b418c4011802221c202cc5e519650046008886f10ca12bc0b988e110d5005609c8029059900464d18bf900121d5c1268249047608dc4338011018a02f4060808f13d6225c62e8ca9196e31fc435801513ae022c11b82490012219c00880c50182225c3ab8cb701be21941da8059067a0654395408b876a022c0048757018a030465b82a7112e0924121823b06820cf457e8bd50e5612d407b834f032a029c10a8087010a038c44c895b0146186c05c88ab0a3e30343a3408b90d6220c5b78b83177a2484201800b15562adc4948abf10ca29cc5318a43125a24c432083fb138e21ac44182a716de19f45c18bbd15562f444c280dd1b1a07d44ff8c0f0d061c9c2728673171e2e9460a840f16ee13643ff8a5d18c22b32044cbb1026d0166645886300b2038c45981e713ea0fcc1fc81c480b317742a885ad07e60fd407b401590d61d5c65b865d01de039c075801506821b8436f89c70bba1384329867700b21aac50684330e3e0c3a02cc37f10ca0a9c1c780f712020fcc18540159056193a008c8670bee00243ab8249047608dc42f865d10ca00443558715141a12ac691897500b21a8c2eb8433055621ac66e8aed1182138438f88630a1a140432988b30b3619dc48381e703d616fc16087a317660bcc25a82bd0a7e1a3c204887c802319f455589a31242100c55b886710be298c5218a7310ca197451c89d5001624a45fc8bd100121d5c1268249048608ec11b8b6f125a0a9c008834f07b60f540538c7f18ba32a465b886b17062ef44418899126219041c780150d66)) (q (ReplayFast.packedGroup 6 0x3be2b782ad0fee1d5c077808702b61b8436f84e110ce19745928c8507de22ac145824b0e01056e2b782ad0fee1c0c37e870b0f7a181432c865305160fba077c56f096a1d5c433882b01de21941a086e10dbe13842ae850d0aa207b45bd40ef8dfa1b643d78cf301ed039625a849100121d5c124823b046e217c06080ef023e039441483bb0d9e1ebc38186e30ed50396072823b0492124406080ef076a21943ab800904860b0c053816703a61cac2a88af702b6349a161c491044602d44ad821501720b8c4bf851f0542191c44a855c81cb219404a83b5049208ec44c869d014e059c39585510276049c0968d2717660c4c07241f78f16023c210842510be088c02d84e710c22df40fb86450c261612141c5f5083e108c212841d03c2137405a895b01720b8c140c551054230e213fc6cf0aa509ae43285df1932218c35a845f1a71092e385860483db026466f415b810a147a08fc7570d6a005422f86fd0c2e0d3c05280a71a721b7c2708c0b0b3503be43284dd06de3262075c01101261d5c07780930eae0044432809501a6047c05384250cde00542fa878b025a124425a886b077e059c075411f8192217c38c80930eae0044124823b023e12443fb87f904460c3c2f780d110c2032442f824306961a1c273411f812a0924121823b0bea107c21081e109ba256c43580b9022103be21985c711461aac353885f0e121c4c37080bd011e285c27088610f161fdc40886050cee194c32a886681d7012408840118126002412482430476186c2ba827f01d6004421980d101de20ac43340ef90c21f7c0ba87570ed21dac140826b0d2a1a443a684e700ae10dc22b8bab111a1f4c1a1864703da1ada008c0eb04fe024c30d857502ea21943ab809517a200241268249048608ec077801101de024c30d8575012a0924121823b10d605d4432875711320efc16980b512b61ea405c811f0fa2115c26e8110802321ac05a895b002215542f982e307aa00140ad401194e6134c4ea84e314c62ae45218abf02ea2d944f5886115320ce42728a3916de002c494892d1132256c05c87a9016a2fe443287071892218c52f89c503d623d40898aa9000a056c02b83d5083631fc3e887d318ba17b435a8011023e2ef42f5859b13b507b6125858882b705d45b2886109ce163c2c6874d05022bfc433411f8c8e179464d8863184623d2077c61b02ea219404a824904761f8443180ef0bd617b43db8b4910d622640f381eb022103be07782c310d503be3f0886304fe024c30d857502ea21943ab80950492090c11d823710d622640f380ef016a147a077c7e110c607ac0f681e903ce0c6c23e81750eae221c18087e102ea0edc17d87030e020d0437086df0d6622ac2e683b3075e09ac08f8283055e056c0778c2e86030c1c15080b505dd0b0e3f08863012605d443287570492090c11d8899077e079c05a88f5055e043a077c3c710f503ae13f80930c3615d40ba87570492090c11d8237018a032405e80c101d603bc21980b512b621ac3d488990172147c16186470bd617b42c4859b0ab61c0a161c31b0c4a0ae63ab831b0fa21144180427f8126186c2ba81750eae0924121823b046e217c06280c9017a030405a895b0f5209fc32382c30eae115c227888b122a1f4443586b50fc20ae444f8a65014a147c166812710e50b0e17186390c4d09fe42f81750eae16142c489e500ae10dc0f184570172222c435851f0586222c37086df04fe113c3e8831b0572221a161c87f0e0629fc25e82c30a42124c40b8829104a1c6a31cc7df17fd189e06080c501261d5c124823710d60c6c19386250fa2114415088728c4b11f444f8873014a049c16645e38552102a2bac1750492090c11d805b0efe088c2ba8585014608522bac6450cc607da1a5c243047609243ab80950192217c1a5886b077e078416980b512b602e417187a3055e178a273c4e70b0e028c6be434b8eae0d2c2ba461b81261d5c25a8d4b10cd17be25a8d4b10cd178e58283228aeb2184449881316fa1914273456f902229fa049c09310c9154e388870286371ad416a8914812721ac18d85530ade0254433824d0dfa0d0449180090492090c11d88b110e2349439886170dbe145c270855d0ba21f243e5849108fa14342ef8551185e2ac4032809905de34542b58317012623da2b7c8670aa621ac0048249048608ec35a86b10d662e7c45888710e6220ac2b788b10e621acc2f5859e8adf15742b785f902ea143444c895b016a147c47a82af0542056c1908895078e0ef41d98b4c8adf22c43988867173e21c4415859e8abb219c41588630fc20afc32d8a508aab124424285f28aa70c6c43588710d4e219c43888b10e66187445186e10a7e352c41e86ab0b8e10cc2708a170e121c4c42f87f7022a21f4293c6551b6d0c6e18d886b05a6034406480950012092411d833b1aba14a433788710e720cec4318861077e154c15d886f0a1a219c169861d1056266428b81110bbe149c5e0455390c605b46d88bb28a530ad44a845278922324228bc4b5103114360b381e711310c6e435824d11621cc41698d5d12ae0a5c24885d1195e21c44e7800910ce0afc43388630cb6179423584730e72294205ac099042a219c25a8d4a808f256c43188f5161a02d4177803d038e311432381e300ae011c4bf89670429047e4ad88630e72) (ReplayFast.packedGroup 6 0x37c0d8818481bf0024008886500ca21c4075886b19a208dc11d82430492025406f8154830b06141488b4882ab1ccc3f088670b962cb469a86990a3a066206fc86b0e66219415e80df1146283c16a8cd105260d043708c9902aa0d0c42f83b5140a0bc40e9895b016a02e45bd42f190d60b5443281d915ee17c417c82f10e910d0e4be85b51132015c0ba85d519e1055645186e112fa1fc44328661177605542e685c30d02134425d8ce885f705b4591426b90c607ac01e873a81d708ec124886510c621ac286806510e21ccc00882bd012a09ac2428d0710ce18744158d911a96145c14983410efa1e0c075886b10ca0b9c1df832116ce36245278c1681d71b8413082ef1a1e11c427080eb0e7a049468a427f877e0e845d9426b90ce21c40328733002218744158d911a961df43c1826b0bda17ac2cd426b922a1cf4092414d877e043a092c6b30b3d047e092885e8127218c1c483870dd223d401e8b0d038e173c61b406581260924121823b10d621bc43288b110ca19ec03283008127024c43288b110d5024e4388a7309a6002c04a886f011e27542718a63157224a442f886500220af45e88249048608ec0498b6f157e22145218be10cf605cc04c886113d624b454c833909ca19cc08f809910de21940b984af18fe317c5fc827f177a19f44358b83091209ac4418b8f1b4e174c6258931174a0d0a08fc86b05a60d2a049c86f011e217c00882bd0492090c11d843301a221bc5ad886517c219ec25781730132028c2e982e306de052c35a886b077e0c82008c0930eae00441a08b3510cd004611d8249002221bc4328243012a19ec04c8173095e2f8408f814d10d5047e11d82490126004443788650486025433d8065060231fc04789d509c62484201800b14c62ae44948a43157e221443089eb15320ce427284f5013205cc2578be110e2217c62f8bd117f2047c5de867d05f62dbc4358b830ce60aec244826b11062e3c49885d305c6312c5d2834286df2ce45f182230c8e16120a6c86510de0aec24489e70ba60534171434b90ca21ac1df8489197a0b8a1a1c641152232a4183c93517ba245a180cb37004e15a217dc7150d4e1aac1cb8cd90e090ae66248ab50f0a24b426f893116e5072e433861d190102b60e580ad12b50a0e302887d103e2072130c099150908ce432886b090a006400e804d182e07de3688af683db219443583c900aa0c641c78014823f1b3c58d4011802221c2072caad1a09032e35589ca808f1f842db401181261d5c004801101ca12d43b780cb019215bc02386ab0d4e185c50b404790d607b443282490476143401f82370476092406480bd0182047c062875704860ed413080990a3e189415c8887060a17ac2f28c91024e0a84455872b014e011a0f6c8630bca1572065c0e500221dbc3bc883d096a00243cc879b10ca024c3ab80950492090c11d885f13aa032c35a886b03da2fe421982ad0b4609fc11981f7050614341e488d300ae009c02684e70b0e154405380a306e601a419e82cc850708ec00480930eae08cc124889d012a217c049800900221e6c3cc80e5096a1dbc065886b03da09fc33e843311061acc3588bf90d6a27542718a630ef229cc432875717a209340fb83c911a60f4c1418c7f0be202644338a8510562aba141c4d31572290c5fc8c491706002c494843316de24b4498827f177a190449a8b210ef2137a130c3b5012a08ec53b872b0276049c5588a3b0aa1092e13088608467218c2f2855c83ef138c3ab8095049208ec0fb875704660d0467b41f798fe056c61e84e314c629cc5b788831706134c55c8a43001624a44968931157e0ce42728673171e2e94499809517a20024624824d177a19f449a8b2109bd07b635a885f10ca1d5c124823b01a20efc430874d03da015c6a8845702b6218c44e8863012a0efc3ab8249048608ec11b8c2303ee02940538b0d016a23d20fbc3bf0cde309c0968099021d07b606880950486139c2c380a703ed032e42f80e500221ddc3b784b5012621ac170886310ca02541248243047614340f680d101962d941e484330dfa029c1a0801519220b0a0f6c2e110c61e643cd88650eae02541248243047608dc430874d03da029c17d845f08a2115c14180950c8e17ac12542838faa1f7c3ad828300ae074c3a88587038e19140518b471342309c5a4428384760924432850d0bb60c0404c88f50a3e0abc1418d148603025461386fd1a2a2a1447a42fb812a24545878647049507b610a84e70146015c2c48b1103d90b0e5e08c2e85070efc192424b8bda16245a481f78146309a0f6c64712290396072809282b71f842f940ef91ea2262075c6ab142d03963ab8d4b10cd00460498757049208ec00880e501a203bc435883d107212d407280d110c2032442f801110ca024c04a8249048608ec1df82d3055a03ac432841f084a2cec5f08a2309ba200a075c5f509221fdc4f1826b1aa2044402b80ea81df1e2c3c9841f084210943fb87f904460c3c1a540eb82ce139a072c01101261d5c1248243047621ac141823b0492024c075886510d61fe43fb80110eae090c0fb89a316de0254004824d049208ec072827f1706220c53984d30016298c55c8929148624b449887810cfa12441358bf917a231245de80ef0c820edc56b89350e021b8459087bf115631fc2ea8c3d09bd))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac35a87cd0c9217b42f5859e818f258c3b485cf0b961724586886301560bcc0f5800505de21c404c861d0c9e05345424015849a090c0048015011e023432e8865002621bc00883cb049208ec24282d51a861744398846510c611cc06385cb057e0a2464c8cbd06a60094177408f905621c2046c871011a1f84008801310de217c05e88610e661c7c391808f011a00243f0801310de1ccc3cb8d2d10cd023e04787950cae035c41288b90dde18fc3b782e081af217c05e8861011a1794008871f0e46004c43787950cae183c33b86530c3a219a047c08d00121f84009886f0e6634b4433408d90c6217c009886f011a02f443080c100220924121823b01de22d46b58865090a1ccc0b6886701ae18746c88517011d03be046885f10ca121400a801107960924121823b012a093427c842d0e560cf415a846f08d224fc5d940b999322dea046c01310de1cc404684b510e2352c433408d811a217c438801310de1cc443380b9105618741cb85ed0bd6167a05cc009002621bc398886701720024415823b04860924248802510ca004c4378731017a21840608015046e00442ef803f01de04e409a88d90ad60bbc1da816d036a023c17e874105521dbc205408d93ae138c490840310be298c55c8a43157e002c49480c90012004c437873118fe2e0c5fc809517a20934065804716de30f4496833909ca058c43784b519521d2c046416390e208ec11b824910ca004c4378731008e02ac4318011017a218438f87230182005412180ef02721ad418d856b0fa6323458786490bda05b46b588f70fba1f5c2cd895b10ce173c141863b081103be432801310de1cc4124824304760ad4157872b02da02d4077408d977a2dbc441867312622e3c3208ba518920232055c863015631aa049cbe517ce0e245548a8d0006024a00ac01510e10576023829709221ad40a5c02519320bba09cc3cb172a04d604c84a90435036e04c80710435005600a84910eae092411d80db026a056c2428864826b218c075c50d10c9036e04a80eb1346036c00a84910eae004c0048011049a04d422b815a826b1d5c1e58d33177a19f449084030016220c5b7849110de2f444318253157224a409a89210806002c1298ab91252220c22a82d318fe2e0c5fc8c3d057104d609a844d192231fc61e86f917062fe415c41358eae219c0a68b3506820b0a075c61d10cd036e00a849108ae222a046cbbd0cfa143a034c21910c5009e27087c8802b004400a8069012a0924121823b10ca00940138019003a13742ef804d1202218c3688af70d6a0b5469c40278796219c30e814d185d009668f8864802b004c004801107960254124823b049a0234096802516de036c3378b23059a00543958bf910c227ac01389a31242100c531800b157224a409c80db002a00441e5808d025a0b340138013012a092411d812d059a0bdc3ab886f0dca03ac09a84b50a2e17ec40d413998fe0c741968b83110621bc5e881d91532147c5548135057212d43a58bbc826b02645428d9110cd03ae415886681b7029c04682af0492090c11d875701ad0096046812d057a036c012808d055e0924121823b014e1d5c06b40258eae092411b823b0cde0b343958025004e217c35386ab0e2a10dc3508a4702ea13842ea89a1073a2e1206dc61d10cd035e05a80dc811b023425a87571a96219a046c249047607b4046408f8682344a046c01310de2184008823b012a09241218867079636441a08d1316ce219406e8901014e074c0b38a4f002a0c92009c01309122192009c865095e004c04a82bb0492090c008823b011e0f2c15d867b17c205cc65a809905c602340a581350641023e121809500220f2c124823b027604e45b3818506f102365b380eb09ba2962009c87110ca12240468095057600441e587330362092400883cb049a004c0b7819913fa08ec12484230026003c0478011057621942448861001211dc026824302de1eec05583a101ae036c0b1815c836300a41668b6b096a352c4334029805206c20b7c23b049221940b788990012023424480950022090c1d2886502de0aec69c88631b6210941a08d9110cd10961e584af06f10e961e586b50e6632f41d2886510b623d21d2c8630bca15721d0c3cb074a0e8419184af1679108e432848f1645023604688b110c9108655f8ac6883f24bc5c18b8e87e70154242831887a7138c288438f82e6106a091c123012e04821c3c86502e629f21b7c6950f3207121a5ca7b151d082655f82090695082e1058abf06972b4458143438d662ca20a6c82b095e21bc3998516804321ac010802302990a06011801d05010be6157886a81772f445de8bc517be34a427784130a322b544a280ba85e32d6442f429390be1d342b0429195962b7a024c04914b109fe35a8bc084ab1f7c1f940b990c617942ae408d90de02e4435848910c901c6038808d06e902e604a886f0eae00441e58249048608ec43582bb095e21945118be102e602e426e85d314b20d0459a88668363009c18c419990d60f8459b88b5004e121a0c2c86b0576219419084890292012417780eb90ca008c0b480dc81bf0ef41be8bb280cb181c306401181d60194438873310ca004415e80950492090c11d886b01be0efc1d2827f04aa0c840a48297090a257c2a8838302ce0b8c4ad41558676359a06fc8710022) (q (ReplayFast.packedGroup 6 0xb063ef82c084c31b5c13042759a9621c20adc73902b5050e13a8142852f20c432f403385ae00ca0c0c18303010a062178870848736a4438420d8dae2a12105cd5b10e1082614b886883332dfc43841878332217a070c2af050102fe3f287170ce901ce0c38aa280b321c4027c04f0e8a1d5c43288b110d5013e216886504862dbc02780590bd217841eb85e510d201cc60280c90992117c127839509c627ac4eb847a80e7013c02c85e504862dbc2f485e115ce29cc269847713ae138c53183f31572116c5218af280b301642168ae714e6134c03989eb072a298c1f98ab908b6290c579407390d2219413681a515ce29cc269839d017a116c5558af3156e290c531886b05aa038202cc04f085a29cc269824316de016453183f309762194136824316de10b4027805914c601cc05f8a7309a60fcc2268c83092a2afc432826d0fce1aac3ea8491071a0694531865b0c3a29cc57c8653094a19dc33c81050412091422e820b0fee35ba105c48710de2b140b9885b05f20372104cabf10ca09b4248825b15562acc563820b04122b6c26e8ad1176231b42a8820d05f22fd4211449590c202f424a44bb95ca116c2268af2890f187429f84870bee3462243c87d08971c242e34423952a0dca082c00310d502fe21682dd036221aa02cc61d072a138c4f689eb13ae0a5c05e80590b0610cc26482dd118901ce53984d307e6108c3418c82809f10b453984d310ca090c5b78863080a123c1f98487009e29cc269840515720fcc05f842d090e123c1218b6f0bda17ac202886b05aa06c403989d709c630f434140bf9486320a027c469190612ec1ca84e3009e27b44f589d70cba112c2c18433075a0b7426480bf020912ee61e868288d3101453984d3089910b653984d3085a275c2718a6307e612ec234824316de1ce42f28454897730f421184f50d061392254c6d30ccd12961c38a5d155614445598689158e0a3456d446994e6134c21689d709c6298c55c83f315ce116c5218af2885b29cc269886504862dbc234861d157e10b44348ae708b62bcc226840514c619ac1ca89eb094a069c0c6857b0c522aac5698ab7052111a6234824316de0e5a252c61d10d202f4269844d157e287c555825f156e29745658a5715be124e53d828d151d11a623484870bd617b42cd8d5a891f29cc269840507e62b9422d844d15e501ce3558072890f29cc269840515720fcc573845b14862bca234ca7309a611a42f28ae7090e090c5b7846910ca17a42f0847a890f27ac1ca8a6307e62ae422d8a4315e511ee23b859b1b022d7c437882b102d11de35587150b361bfa234c24316de1aac1218b6f17c5119643582d3023d035e49480d686370aa418d445f95ce24842018a5d09ae0fcc55c845b14862bca22bcaf308b5035e06b845a88ab1f9c228c6ab0f95113655c8a428897063412f80bd143e194a1a3c395124102fe1a380be88472ae455a87848487090c52b84030016219c5558ab7125224b4521840514e629ec547828d084510d60b988e08847108c56f428d97fa360c303828c884b0a8c439424390d6090c21a8a5f084a21c221acae709e210d4005892915562ada21aca7309a510b6005892915562ada212c2d50d6a34e2211cabf1595105620183f380162ae4494415988f20562121c2431242100c0058aab156e24a44968a6314850e9643089ed02560fa21d0c33d0a510386435839513d6219402a83c901c21b92121caab124e21c4435839513d6297452f886514e601542698ab7125213c44968ae7157e090c565886f15be1d146308af70fc215521cec00b12522aac55b438991561f5217ec517095e331a0a0c4b50d4904fe0a0813f05f90e1e133825f0c990b6616f82d886f32d340e4434584be2ba216cc3ab05b200fc06141db8c12218a02dc435092221940ed88bd00b50ce61f9886a863b1f6c444431b8fbe2cb2171c289162d0b0e1bf88a6832f065c6cf42bd90c2015422542b9964a17143bb8768812302040488345040222ea14bc5e5192d090e432848902e6090c13b80551a890a265e884128083010401f86008113142c52a85bd01110a0e41587331ab20bcc4828a4484a727144324249954e2e0c417424390ca01542448386806b0b3401a8cfe84770b540d284a4846f1244242815a843321c465b891910f107b64de88d5059906d64378b370f5906c626489f0833323cc2b241858fee1f643ea416f8eae080c4b0416b90c61f8420a41639a8a10da0aecb8310d6220c498413995aa33b2091c72b059a22d40188cfc823f21ac1df847a81df0d041bf8bb281c3138c4ea8395024627aa06bca4315e5031e432818d0a1902ae32d865d18aa218a04ac4b51025023e0c887ec811b1c5435040158dc214ea009c02b008a071a004c99b023d000e433800900060054009886f0e6221941248243046e08ec046801f004605740554009802621bc00487e1046e0924432847d00d208ec0558731011b02540478011079621c430e864f029a0d0461740098012004c4378731012a023c4328249046e08ec0638015002621bc3988243011a19744328249046e004411d83530a82035c39888650046057405540d78a3e035c00e80ef10ca013400e83530bbe23d401e849100da1f4c07085a70dde14ba077c15d10c5035e1a9851f002a004c4378731011e219400882ef055e) (ReplayFast.packedGroup 6 0x29ea198caab15661082181c88315e90bd656381fc8273317c25d8bdd0cfa24dc5f88b21166604e2179c2a706110bae1b0889b06b6217c04383b70cba232212dc86308da16b203dc07b1b2d01b60f5804d00d908ee28f821b144d07de5e28bc718122ef43868b6e83e30cfc5cb41db868a217a0d7c96110e1050e25681428357120c5b64181835621920b8c33310d5059604084d082af0bbc28f803b875a00ea0a5c2bb095e0f245cd40ab89ae02065c18b8a805f00cc166400f8006003c15e8864805711ac5da8887076e3162007c00f090a2192007c871001e1874433400f805e21c42548245001e055c36783410e8a0a9c4bb802b013209841c180d9159233e404082cd043e2192015c14b005e230c0d78003098a130411e824510e2003c0ab86cf06821b5c37080ab08d60b54015887109521d1428b882b10cd00ae0b2834f0ef622ac28f8d15110e0bbc01588ae82cb2c2c04f81f7156102ae153846b05aa1d5c1ed889711a2027c46b85a510be219c04380810cba21940fb8ab1094e03641b083b70b72010c055830309f224040f8851e82af12a44338d908297003c0d7802f10e2091411e88c309821314001814b02ae05940c0823b005e21c412281af0006230c007823d0296055c26284c102ca060443384a90c3a205c41188a30e461c7c0b8838d10ca05b44b287f503c2173c30885e503b508ee43187f510c90606468885f0d562a0a0b2caf90eae225c04f833f11ae259c0fb8ab082af0d040ab83db112e234411d85a482af0d0412d834f0b36055c0b2818084b72c2c46885a50477021c04085a110c6219447a890082af218c3fa8864829721944338157035e000c01784c50982230c1228871001e219c1578af904720d0406f814b07b6225c468809f0b4a217c2a780870cba16842c08863008631320a5c1af055e00bc43880ef07960d040018245001e219c254861d04320dfc15286ab09861c0442f83b711a20b0c5f489650eaa052a0abc4a91b21052e0438156801f003c43340ab88d6131a007c00d001e00cc432400f90be197401788710c3a12a40558bd500060bac17b8977048a08f446184c1098a21942428053166207640fb823b001e052c4ce856d12d1052e438861d17aa0864299896705ea2bda007c00310ca003c006803510c502ae254802f10e2003c17b800d12ee08f446180030dc2166c2998865090a014c21b817510b200d4431402f8006052c463820103fe12a443382031616014445a802f12ee21c41208865090a014c598874503b210dc34e80ab19b617dc29f8551042608445588341102e2f54413892b10be010c11d85910b26141c43185e51352179a11dc85f008634c4289818680a3218402884968297000c0a582bd10c906b63598b46829706b403f885f10e20cc4001833f0b4a021c040823b08d6219c32e82d5054e0dc42c6858f035e12a44328485034a09b40a580051a2a0bcc2df88aa8477219c42f865d035e12ac35641ad92ee000c0d6823b116a0b3412d897704760b3417b88b5035a12a443388710c3a08640018865090a09b40298b310e8a10dc0ec81750ab2348454382f515ed096e4318865090a09b40298b3109ce096a283c003006a219217ac51f054e0bd404c80f700ee22da11dc3db04762192212c327084913e6513830284370264253822d0435139e0dc869c898f0c9c1518302835f25dc26481af07b62dc20d7c46b10ca0b9c2428cae805f06bc01744c38e2a1c02254c86f095e10d443243f390d60ca41de832287af080c2b18866808b21940d28a23008a23b2192c77918250526157832502922eca1d1c2a311290c3e3f08d2c84870fcc5348a7307a5058e0b1886483fb2aac23d8abf186500ee01d88ce803b0074264820910cd07de2838864803b007443340db90c227ac51c869e80f318cc4a4401d89ce0f5c03c85e510d2219413687450bd22d8435488ff04061784481833b0922009443583bf10ca1d141d1859b0486224c25a80db02220074026830f03ee24020f9c3bf003a0abc0aa407989ce179443487e710ca09b426184c70bc217a41eb886b0e8a152425483bf0676143c25a807906761f9c432826d0e8a021c1d4850d0d561f4a03cc4f90d5623fc248876f0efa143469680790b362a1c0fe890103e60dd41b080a305521a342c5827a8a1f139c2f085e90e8a166c0cc450d90ca12443b78d2d0bba141e1c1837f0b3113e61d583b713bd041e0838605103113ce6198a0b0859139e3a2845481170ed404544e5892212143e844e383d6079c088425d87be0adc12e40b39a7a02cc54f44df889a290a213c3d31865049e437811b024e2d6c2134435886a21ba1cac39514d229cc5ce4253884630d41298a5c81af249c06b4457885e11344948a4308ad1366283886280c31cd4030407d908201f21f4c34707d1135e5d38a9089a72e9c55244d1974e24ca25dcba51549107e529841e894b294c5c844958ce6107a243cadd09c911ee56e8aee88ef134c55b445f89a62ae2005c4d30015100e2018ab6889b100c55c442f8806002a216ca2b0e4d108e5158ab487e7138c36e439d89c624821cac3950db904360868864822713cc08941a1813e068217ccda710c907b658481ec85af3684438429f87a20a7a163c4f309b10a1616382850ffa16ec2d8880083630b9c0d8408f811e2192077c6d701dd))) (q (q (ReplayFast.packedGroup 6 0x17943f085cb057e32e20f1c1e304fa218a003c225000d0a1643885930b22041a0baca5b02a9023e02b8175011d09f60c6819309b507be02b81ef0d3905ae55f816a84cb108c5058c3480770b4c196803a832b0d1c26f816f138a218c52e84230329090641a869311f108ce438861d1b2208b60a6826083c7179426d41d583c608b4438861d190a07542cd820a82df30d40b7422d8c3217ac64241bf958e06fa0f1c0370c3a21c20ebcba109a505be55f8ac702de121a0e0cbcb060506fe5cc828d03f902be55f80ae834731b428540ab96ee02aa0b5cc3505e9058e4f6857f13d5056e0c9818d0c99046643784af0869043644e811101b2214207cc1730912058a079c77f037d02ae25280aa815f2aac4cf80f280f332a45de8bc517be34a4599851b00f21d0c171406190e21b4c23a403790e2043405786ab10d60184431805704e2075c07c85790afa15c433b86790cba2f5c2f286b10d6a35ec20c82ed069e159c0ba816b054e00dc0d1824103e2056c43787e10c061dfc13a40378cba2f5c00185e5071e10dc437844f09ca0c7416b853f027a1f9443e832f061a0c443858369006e0e1408c416b8832218c2f282ed0ace17043f0816b0c0634b43b98284832b2afc5638c93090e0a340b7caab1865056e14a867b013e292208cc1f11765043602b827100c2218c05781d701f215e4435865d17ae1ad43e18b1107aa12140b382330ab22bdc2a888ab1a42147c2a5899d01320d0455840f990d619745eb8003092d03ce0fe828d173100de01b885c815f018443188711a72018402b867f10c61794438865d164e082c170859b092232842fc40978e661c5c385898f0c0a1fac3b4406b80fe00ba030c8df00c20d04105406180d60ea403086ab10e203e4483806b076e04640a6406190e2018404b886b03ae1ad403583b507660ebc07c8907117a079c1db82710cba015c6b4838f10de1d14478874510d6015c5678ab110c202642b8851f118225ac057409780c201ac1d983af01f20edc0ca8701079615f4430810d10de21c4430870107961bfc07986a10dbe0394270886b055e325447a8003012d01860308870821b079c0f584a30f1d025e04b89b880c3043422c806b076e03e448383af076635a408c81d704e222f402b856910de36442cd87c700c104660ca8701079615f4550410d81f201ac1d783b31ad209c402b81e703d60edc0868119090a21aa08cc8bd0ad221bc35a87451a9e241c0f4816310d62bdc22183270da2289c1308099045a1d040b784b3156104360ca8701079630bc43540f980d60edc13880570232043407c86ab0a9a1a14248886f161e056c1c8839910e221bc13880570e8a1f240ea859b0e0a15f44df415b8232043402b827101f21a14437854d09221aac03583b701e621c2086c05704e20434435411980d60ed41d483b704e2015c08c827100ae0434435411981f2153434281e3092221bc0ba88710e62197407981d70d6202bc464853d023222aa057c1f9015e12f4421849c81e71d1437f87c9161e07542cd409b90e21ccc13a4075832603ca035c06b03f2074404d8075092221c40ad888b093a04be17f851480eb01d445e806b03a2015c650887104161b7c370859b023313842fc409b90e201d4483806b03f2074432e882b013609c402b8075117a15a204dc86f102e166c2e2811905422a6c04d411988220fb203ac0f910e201d403581f903a209c402b86850a9a21bc2488745015e039c24e8515099a12f207ccbcf01e7063464a40e78d7e1b2a057c5fd0be501d61388057021a21aa035c871015e09c432e805704ca021c03581d501f204bc3aa863104fa01d42cd80e701e6193c08c84190af2162a07cc06b032621c413880570d0a21bc6c886df0dc21382035c265010e21c432e8c95031a0704483812f0eaa0d5431885cf10120fb4035852d01f20bac23e820b0e722a4c2cd406b810e09c402b806a838309c402b81c1021a21aa132c26503d6079c0978b7b10e2082c39c80d904c221aa132c871105609c402b826503261a1443788170dbe1b842704265838209c402b810d10d5083e6c083a680eb021c14588c90a5a1c2c107857104ca01d414342eb807e35d20e5c86b05760f2469f41c184e2015c64a818d03c605d4342886f0a9a26dc248865d0e6224540df82eb10d622ac46680030a7a14b42b8849680eb12fc002852111ea12dc03a85ae81f303e454f406b841e15c45e68861000a23d40358075079e004408c412f920e02bc14582710cba015c1ae8361139a021c15088c90a5a23d4385820f0ae20994097806b10c20f3c08c85af002216cc64a852503aa12fa0dfc735164904360c885da815f02bc0ea85eb10e2166c10540af80ae09c464a81bf10de0d6c32e80af0eaa0432057c0af06b904361388c95031a19741f786370a7a1714455810c837f09c402b81bf192a21c44358745031a364413a84b504c222740e581c1010e24541bb8b7a85d709c402385cb0fc2124430585a90a99070632e83710396171429e88aa837f015c13882eb10e232540c6865d0fe61ccc6c88275096a22741b881cb0b9e021c472886b04c22dea0dbc1b7037e070414142eb992a0634138805710d6176c48382eb10e20aa441582a713190dc6204882a86b721940c689070d090bae32e82eb08221d5431a434585a621aa199c34714e6) (ReplayFast.packedGroup 6 0x217c094817d05a618744d683ab024e0e1c01f808f05821f3437d8d9082532e0c09c818d15ca1874435885f02b6196c0be846915e610144e289d714be29cc1e9816b1796123c0ae8bf9024e19f463f8bd1025207744d28883189212ec6448bdd126a2fc45908b3315aa32a410c8162827305f430e81270e8a21ac42f838710560bf409481dd076a00fc09c8db5140a000c07f41399b2209d413086e102b222ac35a82b908fa260a097ca5b089e01a2093c17d10d6217c43788b1057605cc2578757025e0eac50982d3013e082c09c8c71024e0b0437d87ca827321ac458875710de217c09782750c3a05f4486837b072e030a097c86b10de052c4f588b10eae046462484af02fa217c4eb89c51706187463f8bd117f204bc3258397177a2dbc441804f12621904654820b04ea0984061815b031a196c572833314be2a3c53980f908d20f4c0268af302d6312c5d68138818718744588757023220ac05d886f02e6122425782bb0ba60e1c0f28325061e00fc05b803f095e05cc24480f90186296c47a8c2f062e022a0bfc59b1b2105f62f685eb10d618740bc87451056167a0bcc82b11621d5c2f685eb0c3a167a036c51f00da0bba0acc7450f921f2c3b785e304a9008615780208273269409c412f90d622c43ab8cb682570eac19d84e303d6079c06c876500b9043668489dc8187218c0e381e10922311205dc3410c9d01860d981cc804f097c01f81588023075400885e5192e217c01380bb0c3a196c4a0886b05a627c400e8061140a076a030c235025d01760f982ee8023218c05d874510be1874008838710560172008c85f10c600fc01383ad01761d1402b8011068a253c030818b011e030c43583bf056a0c6424889b7111a0c2a030c0bb004e1d14008885f10c600fc02b861d10560bf443584e3038e113c34e4011804e02ec42f8863007e0eb43a280570c3a064c030812b1056004417e886b077e0b4c271869d161a071c248817d08fe173c23e817919221d8c15486bb060a28ec186810d04d20faa095c33b10be218c01f83ad17da322c0ac8beb02560b644fa894f07f20a6406140618bda17ac03080ba82c72e1c503412b90c6254c45940bb90de009c02b8058811f217c1d6829b018501762f685eb0b3d0166435848908c9010643782b30872174a013c85f004e196c2f28c97020a0ed42e587e100222814020823901fd009e0138bf913ae217c02b8c7f17a2218c52f89c504860174047886b170604ac3678bbd0cfa05fc6248707072e2dbc5398469009e220c1e989310c8224d40c0818d00b2078c5728a01157e05bc13881631a1a202c5d680f9134a0c0c62b8c5d017506065fc817f189204ac367867d17a22ef442f808f072e013c02e8b8310d6220c4988641126a2c844eb8a5f14e60f4c431846916de1c1c30e8243138a31fc0b7890d05da2eb462e8af512862f745f88b3315aa319c63b8ca90ec105fe013808f02920174435861d10c6217c3a285f703ba1aac22889870fc6050408341498c3a149a0a0c71f089504ae02e87451669023e02e87450bd617b42cd8b3480bb218c02b861d10de082c36f86e109c2243407c886a804f21ac0ea811510bd00460088027032206044318871034a325a013c01110be009c02e88630316063c0c988710c3a082c1c3885f007e0eb443887390df61f2c16c80c305360b0202cc57104f9009e17588710416004430e8ca913ae0e7442f8bf911be1b7c37084e1072e2dbc02c802714e62afc53d864b05c2137c0478a730cfa2ef45e88c7f00ae27140c6827d15ca08240b1857115e6297c50084951a1a202c3208b770156203c49a8bdd04922fc41448b33162e146c26a80f910d5023e5a881f9025d009e42f887104161b7c37084e1072e01645b782eb0c3a237c5de8bf918fe004465489d7073a21844f683a5048e04ac17089c5031a113457282d715560994521871d15e607f424a80ab0c82072c17181dd10d50046008887110be009c431805d10d60b9c4f88205041501764388d390df6082a013c057002221ac02e887110561874105873905d605041a083bf00ae360437d82610dbe1b842ce802711ea124434e405d890a0b9c1df88711056187410582eb02820d040a4826111ea1a72008c8710c3a053442f80570022218c32d895d10d60e3c43787330432364411b834104c2081434e81d9140a04141da805d16f5004642f886b05fe12140f7811510e218740a6882b00ae082c39c82eb0682098436f86e1103213843258387011e0bb439e886f0b3622ac0e88b6902fe341c44e855105de2ac4689809f04221c046a68011051a1c240c289090c090bfe4e2887117f220ac30e8ca913ae0e7442f8c7f04160bac46f86df0dc22ef42708b830c960e5c5b781dd00b2220c498864105da21bc17184fb15ea297c5d6824309be05bc53983d285eb21c430e8d9107c622c2176c057071d0bae438861d00bd0b8e6248bd10cfa30fa170cc9d04850b5e4eb885f14e6338214bcbbd0cfa2122146c713052d091e431865b0b961f842f2824705190a5643583cb1a062842146c28d0c0104be43185e5025e2d420bfc7e102fd04be0e8812f0971077601f83b5054e077446c8acc846b08d40fc8a40851b074464784b8851710341bc40118022239a143c96d052e183a0bfc65b0bca05fa131c8630cb6172c131822590c6)) (q (ReplayFast.packedGroup 6 0x2b637086df12fa172c30e83431375011642f8d1d076a040c07f807b1a5e18dc0b3812a802721bc56281a1090605cc1598221008a2af4204400b93c6061a002c01100ce21c4415861d05fa091411e810d00ce091411e823900220694002886308e202b4126810100ce091411e823900220694002886308e202b413584c910e2187410c8d9106822ef43998aa914be295c4e2800910560bf45b78bf91952093426084c5027e31245e8865d147229cc202800b09be24b40098067048a08f411c8011034a218c23880ad04d621c430e85511b220d0441582fd159e21aa009c9eb173a05bc24a8641126a2c84009826b10c6069454f83b5007e173c5ab8087021201ec5bd401393aa044c0588c5d090605cc5f08a21016a03ec00982b316da10fc06f886a8203217c1da803f020216ac435410d90de068433d40b18e0e2ef45fc8bd101562ddc5ee8bf1166607ec58b840f08250026033824d057a21aa002c005116221aa002c0670022001426488711b221b7c370809b107a1ccc146886b022a21c4270810c800b004403388711b221b7c3708341013612d4126823d047204fc0d2885f0cba1c54058886b090a0af401c89930012348c14184730fe227740028012827f019c008800f10d504e60b681f0825708ac4ad410d8292062a07ec46b1121019e00888710c3a019c07e820507c503f609588b110d5019e43880110282019c4318139007e11c40c8812b021a05cc25784830c3a056c431803f08e206440b984830c3a09c46c588fd00d229941da813f05de021403d80fc82b71374403815b07c60ed409f82ef04c221aa0adc12b116221aa0a0c871002204ac0868139028205e443583411056218c0c88173095e120c15d88b114b600e406f85d30eae111c5a785cf0b8a166c17b81b5013e2ac42a78b89120e15441e381c9088211bc0ad401390c60bbc47a80130d3905e600882f510d5056e0c88955169a28820a0c11910d504ae4388209021a12bc4388139002204ac4358863007e11c40c8861d05aa364437086df04c20ed42708387130504ae4358011027221c430e810d02b605e44848733105602ec095828d0bee1f7c0a08287038a1a446c886e1031505e609c811510d5056e431886b00220644438873310560434257861d02b624342f685eb0b3d04ae431819104b604ac1e88173095e0aec24080390e5a270447a804d0ca104ae1e884af056610e40d5410d90e20824435812b10e220ac30e886f0e6602ec17e8139076a218c01f801108e2064424282d5007216ac0868982825721ac438861d02f2004409c817f121220ac17e886f0e6602ec01c82d5076a218c01f847103220a342fb87df030204ac0a0860f169e33cc53a8309064e23d20c5c61d0d5613840a08185020d05fe438886f0c3a0a02005c00b12522aac23b412b80221214438882b0c3a21bc399813902fe02ec17e828d032204ac6c8809b0dee20f40ad869d04e209dc134827900ae23f44bf824b15622d3c1be83810e4a342a0c0c86308da064412d84850072296c1778c2f05860f1c1de849909360a2a0bfc61d043105f644c83b907622d320bcc139022a21aa05cc86b090a0b5401c8025017105d60f7860a82c70e7453d82e10d3e09940df415b86760efc68380eb185d056641a819d12c61e9a09cc86b10be21c430e8011192a0bd437086df09c100460088870825f329428f412794ba0f4a079c71f0e121c0203acbd100e9030e3968cb480e3026403888b6811f0ff41fa8d6c81030efc1698ac080eb151c5ee801b8102134a008c86b0022218c00d88630cb621bc08c88b109120aec0b984af0eae174c4158d390b961f8411286b50ed20d4c64c844680bb15441778ab1000a0abc68980a3152e161c2cd85bf0e99011e1688315062e26f45d980250aa100e604c83831561006e3a285e50c3a20ac69c804704ea03cc09240118c3a023c32e815b0036023c6c58011067621ac1df80eb024e30bc43784b50135006e008886b003600e409481271ac100e6435801b0022049c437805c8023023c32e861d12ba01d443580c3192a000c15e80eb00721d1409480110e8a187429f8551190a19e40a4882b05fa0ab405d8c2f159e2ac41e580a30b0e164c16582848253296c248844f0f92223413f4039807227541ce842f138a023c435861d0186325400182bd14e629ec547844d1252290c32e895d00ea03ac51c8bf90cfa2e0c63f8bd110de317c4588489057605cc257814b0eae296c2e989eb10560e5c34f8195195233ac1058b6f09ea05745d68bbd04c2220c6448af505de312c18340c38bd617b42cd820a80bb17ac2f6859b1b2100e6047865d10d618740ad895d01d6030c1d5812710de1d1401c861d011e1974435815b12ba03ac061812710de17b42f5817e807301741c3882b05fa364413a81110df600e40ac4127877e122415d817481871874047886b022a04a445481490cf2030c3a28127141a22340a08138824f030c3a2861d10d604a41c3808f0cba056c4ae80eb03ba0ed401f882b05fa364413a86df0dc209840ac84fb0d6a04bc09341398fee041a061c86b011e04a430e865d12ba056c43788b1095e1d5c1cb820b04ea0984061412990d617ac2f6859b1b2205e2093c2e505dd01760ee888d0922296c02e890d01d501761d5833b0222017425a879f138d023e09c818b10d6) (ReplayFast.packedGroup 6 0x21ac0048757037e117430a82030152055c1ec806a82af1f9c43883cd1a5a20ac0ab41bf90e211542f485e10b3606720d8c0c907560cec00e820e833f172c41587e10ed2055c655418b831621c441588630b9632ac15480090eae1f843b4886f10d612240b981b1076a067c35a8a3b037e21c40cf86230c4222aa0dfc913035e2064536834100720aec056419f802221a4435886f02e609b40c580090eae218c3f088711056172c3b4848913f206fc431818b0fc200243ab801110d227e4437817304da21c441585cb0ed221ac24489130406067c36d8199198a270c26e8c6f015a0ac417c41bf857612bc2e984dd088e026401c8151017506c6355818b10e220ac43185cb19561a444378173002221a413680090eae1f843b4886b091227e40cf8913035e20645368341057600e426e80ac833f1d5c101862304ae11744d3418b823221aa01dc871007600ca0c1c04101b900ce67385e910e220ac67385e10b3d00264318871002221a40cf80090b9620ac39c87e10ed232ac154803304da21ac08a81570406188c3108257115605bc1a0828f0b3636ac3f4827b05ee06c4242846308a601fc1c4818b059a28dc0b6835301ba088c6788d1482df21c441587390fc2172c3b48cab02ae188c31088ab04060044434826d0f3a0aa40cc8207096a1dbc34583890982131423184530bd209ec4f78001065628ec439806b01c20ca43d2415790e2205c29a828f0dc21dbc3bb827b0ab20e22019c8b110d500260ab819f10c621ac019800882bf1b7c3708a351616060c0b6816e806721c437086df04f60044434800d0066057c24282d504da01fc035816d146a2a045b48cce82bf21c437086df0e8a06fc1a7815e834309b401281d900a626f20cec19910e223fc3be81af0d4e00ee31189a680130044434815710e200ec3a2819900fe21ac1368839107a12d40cf8863001a00cc1da81b5001226f40b688f70ef631bc10a85cf0a3e06743a288630fce0e3435586ff11321c2436086c90c2217fc29b87f7130e0db424282d50f42068406e419d833a1ad416a88ff096a31bc24880dd01c2101a0cec51f147606741774157916221aa0a8c2030cf501c62f08daa807721c401d8745116221aa01dc01110d203240cf886310e221ac1df82d3007609b445886cf0ac630441eb811d0332093c58084b5073e007447f802100e21244012815680770b4c0088869001a0efc1d680c910e2070c1a48081038e00740df803b00420bbc0a889bd11ed071e43782bb091210ec651843901c1070e19d89c6838300bc435419f802221a40cf81bf802221a4435803300d506d615482a70b9620ac655411d90e21b5c3a2811c827f24d409f41b3816a0e2a0d6c3ff07ee070a0d5c2a904a9068643582af059e0d94190419d90d60abc1518425064210041b182ce83271cc42e588350fc2269c349876d11fe1b343b8868c82b7056c121418f98fe243a097c229025d062e45584fc830331dc402417f957e137c249829082f306940d387cc82df088c67841618e1e19b4419415f9156269a09fcb21027d019e0338862826703e4099415b94160d2a02ec39514160172080cb8d020104fe4da813e82933144080414181fe2f6459080fd027f250c59980f9177e04ce1c58c770257243c05a412997de13da086c84b18e9041e3198944820b18cc634410395aa2512080cad518d103fe5ee893881fb2f745f940fb885e24a207ccca9123502e6654891e816b32a43fd40b38a121362058c10710e100262b58008815f341c094400f801e2192056c4b50649029645281a0804f0634013409b815e219a011c02303e50086010886a812f097443740158c460052019c2d1074100360068032811f0704435408b87a2120c07e40078266001a033c2a5011d01761f48a8e808b11e41794037807e11c41938d1a8027008c045401185d6000a007c489009a296c07c827104f900165a6889880070044033800500060f4443880130eae00dc323855d0022001400188710c3a0f8c1a08067095e0f7c1f0800f10d500de32d88710c3a194c67783e28027019c0088863000a000c438861d10560f7c1f0875709620f8c1a0886b001f069413681731962002e6d8888e800721c400580030c3a00143ab882b10de1f8469685351b221ddc3b786e10baa2ee2005c0670022003c435400390c621c430e886f000a004403381a50432000c12f807f00160ed42388d3d007e2a7c0598907014a057c295816107ce0f945758d27010a147c435400b801e21aa001c86f00060d046c8400390d621bc00588630006217c0ea8067002221c44158013133218746c886df0dc204140a6847104da121416a823301021f14063851f05de13842a88cbf14c22b3c0d683b700b9004e008845d0009002e0338011001e21aa001c06710d6000c15e4009874200ba002c8711056187409f8009002200142e8886a80131ce4131400580ce004411e824510e2187441582fd000a196c2e58013000a172c32d806710e220ac30e82fd049a091411e8239043236441a080450022019c4388d91000a18741a082190b9620ac17e8245047a06940048d1d076a02e2004c00510e2172c04d883d105604fc0048d910dc21b7c4be8149012e1fbc30e8991006e1ccc32d8993044a172c41e882b0dc21b7c4be8149012e20e439980ad0eee34b42fe87eb0015)))) (q (q (ReplayFast.packedGroup 6 0x1ce4415826d00020634030803f001a0ed401d86b50d661ac45b08125069e0b3414d830501d6147a01dcbbd10d601844418b8310e2013c4988641002221a40068b6f18fe001401887070e7220ac0138c490002097c01d826d031a05cc04483b500fe004c07082a10ad610743ce825503fe2a72044c8f5113100ee62e808910e21ce401d88ff00d61f846738d2d0bd2062436f876f0a61022652f8a5711062e0c434826d031a2b9c0758405011221a413688ad077e26f415a810e8113137c5fc80a880cf117c5214061970631fc00280310e0e21c439c886b004e04545de8c49002221a41368001031a271457386ab0fbe06dc4e5839706de366c53980eb0b2e0bbc2a88171055e008c5fc8061004e21ac1578871000a1ce4507882b002221a4136800104be06340b9878108361dd46bf88930e9e2ea40f4834101de28cc15480df078e0c4c66b82cf02ee10fa030cc5d00c21b7c077803b0792175c52f840513d6275c52b8b9d1a1a065422b8bcb011e107c644807880c32fe40028871036e21ac01381150e721f7c1b7859714e61aac5c1882b157e1c1c5e88bbd18920044434800104be06344e28ae7035e224c37f8a1f0ede1c5405e8d2d13ae27ac5558a5f080a0e74275842d011234340ca840301ae2de450c81f71796023c20f8165028100c6008886900fe21ac000886f116205cc2578031012e04b2018c03117f200444348001031a21ac437817304da12240f28005004e12bc15d85d3088e052c4f583471896317c5de88710e7220ac624825f138a2b9c63f803f009e0ed420582a904aa34b452f80b7072a11345398b9d17060a7461a86410f0a01e40b58af3011d00c6008886900020634435886f02e609b424481e5004e12bc0638110804f21c439c882b002221a4000825f031a244c3118621175e287c45580bd19a500260428871000a1ce4415801110d209b4000825f031a03241288baf115a0eac48981af10320d0425a8099070600241b983750552046c1cd8b07137a00c44a7810900c2074c10b40178fc23352002c87110d600143a28118800b04ec43880050d9e20b4435801110d209b4000825f031a30442b183d71126287c25a80bd01822d744f483bb10c20edc01f802700ce31bc09a816d002d019e23c851f159a233c151856b11ea054c0e74017856a1caa002c86b10e200143a28118800b21ac0088869000a00040ee826d04be0634438807f0132005c12c80c500ce0d041068095138e12b425383b1077203a46264067802e21ac00081dd000a004443486ab04da029c0cc816d096a31ba00bc00510d600040ee801110d20264355826d031a21c40ff80a7068208344e384ad094e084c0be400590d621c400287450231001609d886b00020774008886904da097c0c68871000a02f406280c110c22be400b8095018e322c1a081dd1382154415782a51a2e03bc06f849909360f2c1e385c7169a0edc45980e317d1005e435813b000a00040ee8871002221a405e886115f2030406286ab04be06340cc89f71a7612d40338119033212d4355826d031a03ac07b801702da07fc0cb819c81ef1aac0f88b0b185e23fc6cd845480cf322c09f816d03fe1eac03383fb035a038c07b413f84da07c40638c2e812b1b7c37086ab0fce285413d815f0fa90016435800103ba1aac008886904da097c0c68871143e09640ff82010232047409f817f06821b8436f8a1501d6322c4e08551055e345c077809501be0dcc24c849b078e0844002417f80020044434887104be063450f81ae827f25dc09140d998ee31446318086812b025406c8d1682770044434826d0002097c0c688ad10d626b44de82b5077e21c409d81dd0362047464580c702a904ee08c886a800f07a4003412d87c2048a095cc63071631e409540a78032007c0428da313ee1bfc4e38715014d02a65a98078814f27ec0f8408782062bea03ccbd10cfa04fa035c8710e7200ca004c08507060d7a000c001031600243ab886310e2004403582030c46011c608819280d700243ab85630001011e22e86148003062c004875710c621c40088869000221ac35986b116c200340da83b504da011c3ab834111ba07c436c896706ae0d3c53b8087157622aa023c19f14ba295c000801110d221c4431818b10d61aac5558403001a0024359807f12f2317444b8c7f023a2f4433e8bbd009e2e0c44189310c8224d435a83b5036a28ec55f86b116c22dbc3ab8ae7138e011c0c5887100021acc3588b610df6205c4e7404797f201ac25a80790dc2166c1a781c114e604b40bf8a6b15e627ac5d68395173a2bd404d804680f31d5c0d7406b88062ef44388b8316de06644b986e119ae07d46368a7305220d2c5798ab3175a2b1c57a8b99008f269403c4001831600243ab886310e20044434886b00fe0034000845d0c2a225c101819e800321c4431818b10d600243ab81bf015221ac008886910c600243ab88ff0922003413681c300020d0409d81f1033226f405384b518de037407083f0800321c4431806b036a21ac1da801110d200240c5826d00fe00340e1804714761d5c47f849100760fec00081a113e902a6054803a808f1d5c47f8491023a15ac05384dd008e10da0e1c01110d200244318757034e339a0dfc01110d2218c13680090eae1f8401989f91b2502a636f816e80d7004443488630316) (q (ReplayFast.packedGroup 6 0x2ac066867d17a203ec27884950c8224d40718b77081e2f1404a851b17b23124006886510c60cec1d4886910de0b74264847116860e9c435400d98fe00340948c5710890216438885f0cd6218441581af160e0a3c41586f30dc2020e4c98da480e721844378865006e01cc434808b006501e608c886480e721c40da885f0cd60ea441581af00e60afc01983a910be0b742388b2b082e15441b386f3052500ce0d786fb006501ce41580bb101100de01b886a8093217c33585090e2a021a01bc86910ca21bc438885f0576122401b82031206188c08c84af02e609b44588c6f0ba61d5c05480dd011201bc2228daf169e1b0c362862b0c5a232201bc8710e7206bc1a0886f105612c442f886510d202a40248c7f15ce27541ce8a7302b6113407d81cb13d6007c4308a3904a61e14579845b02ba2e0c24482bb18be00dc43788650396122415d8059077e284c67a8057021e028c0b486f70bb2174c13880ec806f2fe45ae80370bae10cc5de886314be2d9c14a8d131a4619044e28d0d009a0bbc0bd808f02d201e44708c48809321c439c81af068221bc41584b110ca072c430885f00e621bc16d886910ca122415d885f0092174438a83e10d562dc438080851a26241c1c18c1680e7218c03980830bd2167a05ec86514e602f2071c86310ca2714539885f10c228e44f58a5f15ce27545558ce2806300c443040df804621c439c8865141e053404684e31201036e23683d11405024e0498868819b2f4433e89b48193231c4ec89bc818b275442f886113d628e421640c194e6219442f88611472018205ec9c5084d02de5e88296809f013c59b4007966602f428d800718920032007cbc717a202ac4da8c7d108a211c28d80b6801b3144082800f001a1c1c07c8c5f025502de09480b6817b2ccc28d80b798b6003a031c9ff146204c40858062812f14042bb8186811b21c4415822d102d0056691882b10be25c4004808d0985002638f87231a4606dc42f871510560dbc4b8874d001200540c386690ce214043078b4f012e0712042c71519ba27cc261404988c61174264886505760214215843110c2175c02440a9834e063404140a790de0aec24485d28013002442f403f90ca05cc257803e812f1a444d5408990c60f34348808880131504004409597a219f41e1409380062192046c85f0e2a00542c686c7030e171435e86b916590226431827b0105021e42f853d0abd0216432805504e60d6c45040838106218a03fc043030d01d60038c4880e3211c6ca406f90ca07ac02681de80c327544f5801f09e5014e43582bb13b60c8a028c86b056e0b4418f404f90d6122402982e9023d011e0c682d300a603543c340458fce01c422a403f89c6226201dc2af01dd00de38a86a30d56023450a4031819a0142013c32d004d006e00d8078805f20845fd4027807a011200fc9d501b6217a00cc42903d9004e6298012802f31dc043401398be251c6318c7901720e2c0d480b48023314c082400f820e04ca006c103128e1c1c62f40098b1a1ab2003c43d163d001643886df11950006438801110d2000439c8007000a0024435800510e21ce4415801110d209b4000825f031a2ebc45689ad122620644de84b501322872004c6cf18220f5c59786ff013212d41db871100f622dc03b8116800b001c43880050e720044434800104be063436788df18220f5c5d78a1f146621ac5ae89e9076e00fc004804705aa114c458816f1305002663f88710002001400388df175e0044434825f031a287c5ae804f0d9e2e0c4358883126200fc05e89eb068e1ce460889e9076e2dbc5fc8c41165e009c5e8882b189209b44e28ae714e603ac1a5806715e62eb464480090e0e064c0498a5f126a2e74590816b16ee269403a8b33020603e41c580b5121e31dc5df8c5d19ca1e0420581ab0fa500260088869000e21c4367886b0002063400288df04be287c01f8739182227a4597882b10de05cc24482bb001e02b4371840a800f21c439c882b002221a4136800104be21ac0098099000e003400c820d096a12b4253874f14661304231801f002221c4002873910d209b44358013006221bc000825f031a00640068485001202141c18115002e1ce41da8a9f17d2173c18d401f807e2c7200cc8710e7220ac008886904da21ac01380130132000412f818d035e224c1018a1f096a085406281390071003643880050e7220ac008886904da21ac0098009010a007c00c838300fe000412f800d076a349c01789bd02da28cc637821b096a12b4449834100de05dc24f84cb0942133a018c09910e212bc0a88261035d004e01d886b002221a41368001031a03ac68382ef002600ec008886904da21ac000818d01d6341c1778b83004e0abc5398c0517f2121443880050e7220ac0188abf0e0e19f408a8bd1177a31244e28ae7036e04dc0308c5d002e297c2028a5709be115c579829d0c8224d4590803701de0f242eb89eb13ae3434405808f1432022201bc01110d20004435803b04da06340758d0705de1aac4fb82d5006d004e16a8012811326d45e28b3317b22efc58c80d8802f1f7c35588710e7220ac0c68b0702ae172c69686910c4618845b087950f2e005c13d80f30a061fe4678853702e9018603f826d13b22cdc65a879d028e2d3c43b85cf024626f40a7403b802221a403f886b10e2) (ReplayFast.packedGroup 6 0x137c57984950cfa2f4442f886510d6003400288710e8a01745de846711062fe443189c510d224f40058341067e0cf40cc84b500260cf4050802d014e07c2009c61f02d62e0c615800510e21d14136805900ce317424482bb008207b40d7803500520dac0a8400b95ce27541ce8a5f0486115c5b784df15e6125433e8bd110be2194435800d000a21c43a2805d177a119c5fc893d110621a4431818d138a09b453980c707a605ac0558b83139230a45ec8b19006e016462e8173095e34ac4ec800b03d9003657389d5073a297c12184df15e6218c5b7886910ca2afc0028d8101ba2aac4cf886b11062e0c5d6800d011602841e2801f177a2bd406680951852272405e847a801b2b9c4ea839d14be090c22b8b6f09be2bcc24a886b11062f4433e800510d22194136886310e22e0c5d68053077e011c42f833b01ba36041d4800d002602840688055024231741e28595003e2ef457a80cd0a36038c23c88e91696010c0c386f300f9003657389d5073a297c121845716de137c579849510d6220c5e8867d000a21a4432886317062eb402983bf10be2aac06e8d810752271455f886113d6031451c80a31392075c066851b001a007c5de8c2917b204a44228c570a162ec45fe80ad072600ba045c00501ba36044e28b6f13aa217c43089eb1472007c0518bbd139202ac61480cd012900be62e80e2803f21c41d4818d000a217c2a2882d0e22158c3678c11005e23bc054870504ce340438f899319f608fc021859111d205643eb808a801b001402c8067003e0032028c05100a6272419a833704622e62006c00d18b901f60cc84b5019e01f2033cc490e0e040c0a480b880bb21c46088ae080b3316c4a38059071602d4033870680af1c1c02e8af500ae26d4599851b128601641c580b500ce316c58c8bd918522e0c37540378e0e31245e880fd1666040c071805918ba0e2c01b80b51552040403340e398921c1c5df8103017103763a28870819f28744de40b980b2019c0d940ad9aaa31841d18c6c815321c43a2883d1125029e4de8958814b017c63940a389d6003c0b5811315ce000c538408b905621f437686711099022642f866b0a09021e1638ce316f21182042c39d02b62192041c3dd18a613b203ccc79017101ce63c880480df31dc05c406798ee063a030cc5318c5017e628887480bb2de4252405998fe03e202bc64101fd014e644893480a3134449a404d906e21aa00dc01b10d500be0178870808307fc621403f8fca058201bc1730912079200cc01910bd0016002886680372194244832d009a13740288a48800b001400d82ea803f0b7c6c2401b90ce0014438801b0dae20ac02f8a290c46188445586e70df9006e00d886f0396219200dc86710d60b4c42f8861075221a4002886f10e22194244826d02e6007c00d8863031a35fc06388ad037606e441587390dae2e8c4e18c6f0289007e101805e8037217c437800510c21c8443886d70a7220ac39c805f112602fc4e18621107e20ec45587050e1621940b9886904da19ac02f85cb0fc2080c24689f9115a08545118437014606f430880570bfe155c2c3400d885209b4006401989fe2652009c26f01421cfc25783c1110a033c525400d801a0062007c05d10c900364de8dac800f217c6308c6d18ca0a842c7813c800b0014432800310cd00164338005040621c443784af10ca21a41368173042a003463f800710be22144308a3913aa0e74539815b089a03ec573803716de13c40338af3092a31bc4f586231206317c007886b1706220c2448119014e2eb464480f10a3e004c4318a5f138a0634037811318962ddc4d28c490035004e432886f10d6122436780130d6a014a009c7390b96269c3f080131249003e438873910de219413684af17f23044007886b00b2218c063804d0221001e002820310de12bc432886904da05cc10a800d18fe19f45e889d5073a29cc0ad844d01f62b9c01b8b6f09e2019c5798495177a190449a8abf110a27ac00f885f10c228e41298ac718be2aac030847b16ee02ac0668007000a080c438886f095e2194434826d02e6085400686230c42240c5fc88ab001e218c0c6803f10d5001e003840f170d004e432826d10de12bc0b98c6f091a27e40c1400f90e21ce4432826d10de12bc0b98c6f134e1f8436f848d13f228a406e84dd056601040568d2c801b027c432886904da21bc0d280a508ba0c044d7400590de00140e58864800b21c439c8563000a01e44354005800a00346248bf9006e2dbc57389d5073a2194539815b089a27ac00f885f10c228e4129878515e62ef452f8863138a343405580cd1666317c5df867d17a203ec27884950c8224d428d89a5170e004c05b8c571556338a002c037000a01e4435400590be19ac430886510e220ac3f081af000a0afc58388191a5a1b8434c827b0d36148c43580730faa1f44378808310de120c438882b017612c440c87c5001d01ce16482c50ff9003e15d8173007202b2006c67d17a227541ce886514e6056c22680fb15ce00dc5b784f113d6007c42f88611472094c3c28af3092a2ef4320893510d2317c437800d00e6021403c886a801b218c52f80e3138a34345bb840f001a10f40458c7f18ae003a006c03716de2b9c4ea839d10ca29cc0ad844d13d6007c42f88611472094c3c28af3177a297c43189c51a1a))) (q (q (ReplayFast.packedGroup 6 0x35c4988a4315e6002c4388093034a121416a8c990cd62afc4cf8bd1000a132401180810e8a31b406a80d317322dd45e58c49002620ac2e587e10d2e34d43b4874d0f3a33ec5768bbd16de023c4e480cd185213bc5ec80950182142c62b8845025200a462e804f1969004642f88670a8a001439989630482355a004c86110ce217c43880930016218c0cd8865003613245fc8aab157e297c06289d513d628e4007899f073a11345218487082a13d40ae89c501462e0c435848505aa3264002874500062b9c5e58013003e2ef404780cd1666146c008867d17a2220c6918c650a161bac6148bd916320024136845d005e29cc02680b68013002443840118016024c2648bf917062ef404780cd166619f40018ae704da21ac24282d51932220c5e8800516de27246148bd9163200b4010850b18ae02dc008802f004a0f4462e402190be002c16a8020805f00440128c5d018602640a8808c805b002c2648bf9098213140018ae710d6121416a8c99000a312401487070292005c22e8c5d00be32d415d80b707e6315c2858227087e31b200fc05d10bd006e4ea839d13d6217c4308a39001e11345558a43082a2afc4cf8a5f018a121c27a815d10ce218c43289c501462e0c5e5801300062b9c049826d001621ac24282d51932066c4418005003e2ef404780cd003621844338aab157e297c06289d513d6217c51c800f133e0e742268a43090e105427a815d10ca218c4e280a31706007c5de808f019a21c44358bcb002619f40018ae70016121416a8c990126066c238888317a200140118081008e31b40698b430a16311c62e86eb1892002461484ef0116315c5ec802e80372fe4599851b004e348c00d844918ca29cc043804d185202dc0388036804f007c5de886b0016174433e800315ce121416a8c9910be024c0cd888317062f445b789c918522f6458c802d053e317462d8027016e315c010850a805b002c43582d5000a00a43838c5d006e107405b80e10346315a010cc61015a319465f83b70041007e435887100160b54002874510be024c136819b00ba020400f802d003500de083801100de009c1c58c5d016a036c0c08c49014900d6434800310c9006642f8711003100ce41380be804b01844a38079004a0e2a013c947004d00c63108284805f21140948028805b002c264819105ba03540698bb716e900a662d8c490e0e0362013c06100f213a4012c0b500e631cc03a810c8043163c03f401d8fe20052005c00b10cd004e5e8867d10d6220c029400b80160474002400b8016000c432400990560014398885f0fbe0dbc0db86ab0e2a002400984c30e9a061c13380210d8a02ca005c00b023a0012006c51f02ce04bc10e400b90d2001442f800b0d561c544388745141a261c006804503321bfc57683a91b020cec00e868711d5003643880050e8a217c005867d17a221a4432826d157e2b9c4ea839d10c6297c4e2818d0486137c22b8af310d6220c016885f10ca21ac4418863004a2b9c4ea839d14be090c26f8af308ae21a40c689c5001621c400287450e2a19f45e8826d157e28e453980c707a605ac20f800d096a12bc452819918ba1b7c3678bbd005e0ea46c08023077e011c0138155147e0bbc15a809100ee26f4014402f97f210cc02b814d10162d8404b89ea805b21844f682bd02960f2406882ab18ba00ec5fc805d177a29cc03180a31016107c02b4029843e0b32006c85f0e2a1aac66e886308f200e401484330bae344c6178069015e00f46cd800c80530ea46c08027022100964328869031a002c1368005019621ac00d8861057a039402d82b505f5006e438882b0fbe00143a28013002a099c47780de8027217c38a80051a46358a006c26700da039c2ca88c080172b9c00289d5073a2dbc005886b110621c43a28b83001a29cc04284df15e62eb4009801b096a066436786df0dc22ef413d8af5019a2ccc04a8bf918520ea46c086fb139208bc63083311731006e435886910ca09b400d8013000a002c4388b8316de2b9c4ea839d14e6021426f8af3175a00343a2885f10ca21ac441866b10d228e401489c903ae033404a8c29177a1b3c608803f19f6066466588fe80372184018801b07920284016401b90c20af41e480a117122564610401390e200143a2800b0fc2004c25a814d033218846d5401390e220ac005886b110600145c18ae713aa0e74539808508ae24c45e8867d16de137c5798bad00a600343a2885f10ca21a4136801300161f8443880050e8a21ac434886504da360401982030c42188c34588ab092205e464c80250221004e5fc893d002609b44ec801b0406080406480bb12f2274a009c05d18ba2ef402c8b1917b230a44e480291472218401883c90142004c016cb89056a26f200dc26d13b205cc10a885b013e25e400d80c2805327540428abf02c627ac1e480a117120ad400989bd013600b40934013879202845c482b5055e01544ea808504da30644ac8b23024201ec0fa82ef02d6012c1e98cff14ba0cfc04e848b06a22b3a006c8710e8a1f844158d2d001a21c43a287e11a5a18843118dab0d161dbc0cc400d80d6206409287770bc2159a005cb6f10ca2b9c00289d5073a217c4318a5f138a090c26f8af3001a2fe4438874500ba2ef40058b33019a02ac0b58a7307a5002e57389d5073a297c121845716de) (ReplayFast.packedGroup 4 0x3200bcbbd18522f6458c845d005e02dc62b80c10a150046009800910c2219c43880050e6600744388861001200445de8c4910be219c049800b002a1304262801317f2219433e8b8310d6220c4ea89eb1472003c1ce844d1556000c57380d71262290c5798abf133e2f445b78bad00a22c8457a80cd166629cc0608163139230a45ec8b190059004642f88670e220064044854300210056009885f10e2219c0048861000a1d1401980150e2a2bb402486a308661aac13d87230ae633c40c28030802b2e0c435888313aa27ac42f88611472003c1ce844d1556219c432800315ce035c4988bd1001219f40058485000a21c416a8093034a1d14009801500ba2ef4233829f18ba11ac5fc8a4315e632643358abf133e2dbc0038bad17322bd44e480cd18522ccc5ec851b1632316c01280b718ae03042854015801621ac4328485000a21c416a885f10ce1d140098bf910c2002433e8b83110627544f58a39001e0e742268aab00062b9c06b893114862bcc64c866b157e267c5e88c490e0e20ac2e587e1002a1a5c69a876916de1d343ce8bad19f603840298bbd18da01945908af5173203344e48b3318522f6458c814914e603040138a5d0106005a009c8610012219433e8b8310d6220c4ea89eb10be28e4007839d089a2aac433800315ce)) (q (ReplayFast.packedGroup 3 0x1c433803502860694001827707920b5419c82b50c5e0154002835903b232ec0468b23040626c44c484c101ea08ea003c85f10c221c443380050012004c0038715071a2bb402486a30b2616443a284330d5609ec391857319e2061431080b0800f002c008846b10be219c0498015098213140098bf910c20024432867d170621ac44189d513d628e4007839d089a2aac0018ae701ae24c45218af304da121416a8c990cd62afc4cf8bd1000a2dbc0038bad00a22e644e481d7019a2ccc28d8017054e002c235885f10e2024c136866b10d60b5400286cf003220b42a282f1102e00ac59582030c460d3429884b50072) (ReplayFast.packedGroup 0 0x219c001800110c9000e0028867023a002c4358865090a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008200800400000404000040000000004000000a020000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008200800400000404000040000000004000000a020000090000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008200800400000404000040000000004000000a020000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 77, 85, 87, 114, 154, 174, 182, 206, 219, 229, 235, 250] 0x40008200800400000404000040000000004000000a020000090000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j4.mp hpred)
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)

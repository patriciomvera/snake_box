import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1025fd260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2744888d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c678cb)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x117e2826c)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x2023c4768d1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdbdb035e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x1c22844e891) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x6704e)) (.fork (leaf 0x16a2744a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13b846)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da394668ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2844f81f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x10815d) (leaf 0x1328b4)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14224446889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xed5d3254)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb5563234)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11fe38270)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e638c59873)) (.fork (leaf 0x1922a444809) (leaf 0x146685508))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe0dba372)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x17e2dc4f897)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13583a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x15222414809)) (.fork (leaf 0x1422644b889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11f88e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12f65727a)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 13 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1d432835) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd159b244)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x131832)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e27c4788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe95cb252)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xb155b2b4)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11be3026e)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14624c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdedb624c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023f44087d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619431843) (leaf 0x110619268)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf8dea25a)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11e88c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13c8c8)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 0 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x106a0b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x105145) (leaf 0xd85a9248)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10ae0e264)) (leaf 0x1151d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2023fc60881)) (.fork (leaf 0x16625449883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf0dda256)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb956b236)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13a844)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19626c45883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe3dc037e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xda19422825) (leaf 0x114e22442)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b22e44c889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xff5f725e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x120890)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x13365f4bc)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 40 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c72869)) (.fork (leaf 0xea1cc32835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcf597242)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2844e81d) (leaf 0x150870))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1035ff260)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19a2b44680d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe7dc8250)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d239c728e3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x2022043c841) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdcdb2362)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xde1ac33863)) (.fork (leaf 0x16629451883) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10e615428)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2744c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12d8aa)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xc05792f0)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12964b276)) (leaf 0x1da394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1dc33837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd65a5348)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1722d41c835)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x109e0c264)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1a228448889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xeedd63aa)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x11b806)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x121e3c272)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13623c45883) (leaf 0x148689288))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe2dbe37a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17e2dc578a7)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x113e2043e)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722644a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc758730c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x13165b27a)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1111e9)) (.fork (leaf 0xf21dc33857) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd2d9e33a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x105e04406)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x112a23)) (.fork (leaf 0x12223c46889) (leaf 0x1478de))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xeb5cf252)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb355f2bc)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11de34270)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f63cc71873)) (.fork (leaf 0x15224444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdfdb836e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11161b268)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x14620c11803)) (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xfadee25c)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xc3d802fe)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12d653278)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021e43a859) (leaf 0x13f677282))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12581a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844e899) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10c611266)) (leaf 0x1ea35462895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x87)) (.fork (leaf 0x1a62cc49883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12c828)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x125643484)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2744688b) (leaf 0x1458da))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1368bc)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1005f93f0)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xcb58f240)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1346614c0)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21d439835) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xce595242)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1422741081d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x102dfe260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xe75c7250)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x118e2a26c)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021fc3b83f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xdc5b1360)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844e821) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x72064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf5de4258)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x128649276)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3945686d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd5da4246)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13e26c4781f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10960b264)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1a224446889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee5d5254)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb6565234)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1398c2)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe25bd24e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x17a2d4568a5)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0xd219431845) (leaf 0x11361f26a)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc6d8623e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc39857) (leaf 0x140850))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd1d9c336)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xda1ac1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105603262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xea5cd252)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xb255d2b8)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x138840)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x18628c41803) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdf5b736c)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x110e1a268)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x11620c05803)) (.fork (leaf 0x1ae27c4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x12e82c)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc357f23c)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12c651278)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e43b869) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd95ab248)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xba16c2684b)) (.fork (leaf 0x1c22844f89d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x133836)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x85)) (.fork (leaf 0x16626c49883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf1ddc256)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xba56d236)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124e42274)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe45c1380)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba354668c5)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x115623444)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e2744d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xffdf825e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xca58d240)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x133e604be)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ea1d439835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x122894)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xea1941a825)) (.fork (leaf 0x17a2744a81d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x103e00260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15e27c4888f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x129822)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3cc738e3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023c440871)) (.fork (leaf 0x16629c51883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1348b8)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14b866))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf7de825a)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc157b2f4)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12a64d276)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1121ed)) (.fork (leaf 0xee19c2b837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x124898)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10a60d264)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x340580a012223846010) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12b8a6)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb8569236)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x122e3e272)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19623c45883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe35bf37c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee39c5b8a7)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x114621440)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722844c889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc8589310)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x132e5e27c)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4b81f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x106e06262)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16224447889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12a8a4)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb4561234)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11ee36270)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f63cc59873)) (.fork (leaf 0x15226444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe05b9370)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x111e1c268)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x12222408809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc4d82302)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13d84a)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023c4778d1)) (.fork (leaf 0x102a03) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdb5af24a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1422744c821) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10ce12422)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x5b036)) (.fork (leaf 0x13a2644a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x107151) (leaf 0xf3de0258)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x126645274)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe65c5250)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee39c6b8c7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11762726c)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62744d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1308b0)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x121812)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21d439865) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xcdd94242)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744d895) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1025fd3f8)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44888d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe6dc638a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ba36c6a8d3)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x11862926c)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1021fc3b86f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdc5b124a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20238440861)) (.fork (leaf 0x14227448821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10de14266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11d88a)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13b8c6)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd55a3246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xea1cc1a833)) (.fork (leaf 0x13e26c4b81f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x10c15d) (leaf 0x108e0a264)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16224446889) (leaf 0x148860))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xeddd4254)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb5d64234)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x139842)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e634c59873)) (.fork (leaf 0x11e23445883) (leaf 0x144858))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12789e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x14227c4e89b)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1358ba)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19222424809)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc658523e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c64869)) (.fork (leaf 0x1ea1d432835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd1d9c244)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1318b2)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe9dcc252)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xb1d5c2b6)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11c63126e)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63dc79873)) (.fork (leaf 0x18624c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdf5b724c)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619431823) (leaf 0x110619430)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e27c4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf95eb25a)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc2d7e23c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x12be50278)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021e43b875) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd8daa248)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xde19c27847)) (.fork (leaf 0x1822844f89d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10ae0e41a)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x5)) (.fork (leaf 0x13625c49883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf15db256)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb9d6c236)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13a8c4)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1962ac45883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe45c124e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11562326a)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbe15c0f817)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xff5f73ec)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc9d8c240)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x133e6027c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x122814)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x15a29416825)) (.fork (leaf 0x13a2544681d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1035ff3fc)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e2444788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xe7dc838e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3cc728e3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11a62d26e)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63d479873)) (.fork (leaf 0x12622c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdd5b324a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1c629451883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619431843) (leaf 0x134838)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf75e725a)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x129e4c276)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0xfe1dc2b837) (leaf 0x141852))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x124818)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be27c4b81f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x109e0c416)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1a22c448889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12b826)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb7d68236)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12263d272)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15623c45883) (leaf 0x148689510))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe35bf24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de39c578a7)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x11462126a)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22644a889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfe5f525e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xc7d8830e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13e84c)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x123816)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2844f897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x106605262)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14224447889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12a824)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11a804)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11e635270)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f63cc69873)) (.fork (leaf 0x19224444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe05b924c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11161b434)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xfb5ef25c)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xc4581300)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12de54278)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c5786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x142854))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12589a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844e899) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5602c)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14a864))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbcd722e2)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x125e44274)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2744688b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1de39c678c7)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x116e2626c)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b62744d893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x130830)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xcbd9031e)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1d439835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xced96242)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2744d895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x102dfe3fa)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2744680d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe75c738c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63cc6d8d3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13783e)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xdcdb224a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1cc32863)) (.fork (leaf 0x15629451883) (leaf 0x1578fe))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10e615266)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x79072)) (.fork (leaf 0x16a2744c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12d82a)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbfd782ee)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x128e4a276)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x13be70280))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd5da4346)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee1cc1b833)) (.fork (leaf 0x13e25c4781f) (leaf 0x153876))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10960b414)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16228448889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee5d53a8)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb6d66234)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12163b272)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15623445883) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe2dbe24e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da394568a5)) (leaf 0x1161a5)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x113e2026a)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422644a889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc758723e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x108a0f) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0xf21dc39837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x105e04262)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14785e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xeadce252)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb2d5e2ba)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1388c0)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f63cc718b3)) (.fork (leaf 0x13224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdfdb824c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x110e1a432)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12e8ac)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xc357f2fc)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12ce52278)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021e43b859) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd9dac248)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c4e821) (leaf 0x15587a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1338b6)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x7)) (.fork (leaf 0x1a626c49883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbbd702de)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x125643274)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2444688b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x128820)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da394668c5)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13683c)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xee15c1b817)) (.fork (leaf 0x13e2744d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xffdf83ee)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcad8e240)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13466127c)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21d432835) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd0d9a244)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x103e003fe)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1298a2)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb0d5a2b2)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11b62f26e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x18622c41803) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12681c)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023e440879)) (.fork (leaf 0x1662ac51883) (leaf 0x2b3))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10fe18268)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2744a815) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf85e925a)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11e80c)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13c848)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13d673282))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd7da8248)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e899) (leaf 0x154878))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10a60d418)) (leaf 0x3a43c86d0d61a630849052)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x12e25449883) (leaf 0x149862))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf05d9256)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb8d6a236)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12363f272)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15626c45883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe3dc024e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1622bc568ab)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x114e2226a)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22844c889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xfedf63ea)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x120810)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x13365f27c)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 6 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 32 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xee1cc33857) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd45a1246)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4781f) (leaf 0x152874))) (.fork (.fork (leaf 0x10615d) (leaf 0x107607262)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a224447889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xecdd2254)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb4d62234)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11f637270)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e638c69873)) (.fork (leaf 0x19226444809) (leaf 0x146685286))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe0dba24c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3545a895)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x111e1c436)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1322240c809)) (.fork (leaf 0x13225c4a889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11f80e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13d8ca)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021f42e83d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdbdb024a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822844e891) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x10d613266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x5d03a)) (.fork (leaf 0x1aa2644a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf45e1258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x126e46274)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15a2744888d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe65c5388)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1a233c668cb)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11762744c)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x101dfc260)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x121892)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13f84e)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f1414144e38de21bac14444e1917e04e226fc88b118d13561aa842188420fda25bc75b096d133e16582cd050112e624f8741096f1d7c14444b584c60a02259c5750f8a1542258c5c712d61702257c0db01ba0a12255c9290c0112a621183f6894f0fdc252c2c9058e0a02251c8bd037624440db44a18dc6230224fc8c30e7a08dc3a0449d854a0aac142449b9a9a35721e8c3d1175d12661e88bac89130f445d5448187a22ea2239c3d1174d0bfe17f8ac488e30bfc561446f85fe2b02236c2ff157d11ae17f8abc867f0cfc55b4469867e2ad2233c33f1565119619f8ab088c70cfc557436586ca2a62230c365152d117e1b28a9488bb0d94549445b86ca2a4222cc00b1511115e1da8a3488ab0ed45194453876a28c2228c3b5145d113e0848a12871f0e3c501444d871e28021d5c3ab13e90ede1d589f2868327941db834113ad112e1db89d2889322d42b2410f916e043a020c8b70081111644084cd0c01110e44586830fe510fe0368335019910e612e83ba886f1c5438f832d060510d62e3895b0b8910ce1618280884b15bc2e2441791820f6c1f4c245052d0f8e2e4855b0b690f765e08bc3048f1a1412388c087a32e8c0008ba4879f1c0438288d28787230401b829f004e03421dec8bd041e15e430b4023819a008c06943b3917616d44aa85b2870b282c5068381899e230a1b2ca8d059e2a3a19fcaab0af62ab219eca9b12162a7219dcac9025f04bc2cb88ba85ff2ae416a8aba8143028445f40c194f229dc4828a4e817b02f4531400b801629cc531810b00160dac1da8a730182289451a8a4700160ed40848a73018229d452d8a5d149e290c51983bd1445042e51c8903147503065318a1b11ea2872005c3c301820ed451b836b14520ecc50c838f1412042c19d833d067e0d9417f800b1ab635644cc400b8016269a17fc2ff13690d961c089be867f0d944e6433d867e277219dc33b13d9042e1c289fa81830ed41b58109071e0eac5258a4d147228ec51a8a25144e286c50a8a0313ea03041a0833d13aa275c4e889c50216270a060c9e50182277a1e1c3b506d6042452f8a61149e0ee45238a35144e0ef65098a0b11de28321dcca4f147223f451d43b7876e270414589c2876f0cf44e243b594560b4c516436b82120ecc50b4109876a0edc1b58341067a279c4f489e113aa275c4e889c50212270a1dbc3ab13ed0ed61c78a0487670ecc1d5838513f10ece1c78a06875727bc00189f0871f27f415189fe870b0cec1b589ea86770cfc19d89da867f0d9419f89ca86cb0e041b289bc87030e041c28d591aae265a1c2c00b13490e0617f89b286d70cec1a089d886770cfc19d89c8867f0d9419f89ba86cb0d941b58d571aaa26521b5c00b13450d9617f89b086830cec19e89c686770cfc19d89b8867f0cfc1a08d551aa6264a1a0c00b13410cfe17f89ae867b0cec4db833d067e35446a7898e867f002c4ce433d85fe26aa19dc33b067a354c6a88990867b002c4cf433b935a0bfe45b89a8801722cc4cd40098012254c00542fb8012254400542f78012253c00542dd8012253400542d78012250c0054007801224b40054005800a238c00342d5800a238400342d3800a237c0034003800a237400340018002236c00142cf8002236400142a38002235c001428b800223540014289917222d44674285916e22cc4664283916a22e44654281916622dc4644257801622c40044255915a002a129c8a90015094644d800a849f210c005424d9082002a125c699000d092634b800684831a54003423b8d26001a11bc691000d088e347800684431a34003421f8d16001a10ec689000d086634380068427197400142058ca6002a0fdc58f000d07de2c6800683db162c00341e98b12001a0f3c585000d07962c1800683c3160400341df8afa001a0eec54d000507562a58002832b1524001418989e2001a0bfc4ef000d05f6275800682db13a4003415d89ce001a0a9c4e5000d0546271800682971384003414989be001a0a3c4b90005051625b8002828712d400141418962000a09fc4af000504de2558006826712a40034125894e001a091c4a5000d04862518006823f1284003411d893e001a08dc49d000d046624d8006822f1264003411588e2000a089c46f00050436234800282171194001410988c6000a07ec00708c2001207cc00708be001207bc00708ba001207ac00708b60012079c00708b2001206cc00708ae0012065c00308aa0002063c00308a60002062c00308a20002061c003089e000205bc003089a000205ac00308960002059c0090892002a058c443001102be21f8008815310d4004408f87d20022045c3410011020e19f800880ff0cf4004407d8676002203dc255000901e6128800480ef093c0024075849a0012039c24b000901c6124800480bf088c000405984420002029c21f0001013e10e8000809b0484002404b82360012024c1190009011e08a80048073044c002403580fe0012019c07d000900c603d8004805f01dc002402d80ea0012015c073000900a60388004804f0134002402580920012011c047000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x234a14dc8c1052e0a6c11c8027050922ae45589e288a7114c53546e38dc63492465c6e31a4523262298a6c870b0e1450748839106287a39ec8c30ce61e5c39e41a3833e24340d147458ce61d1245cc0ff009a0682156cc15055a305a315cb4b0c562d323b0cc630ec2319245bc023050922d65c48179170d22c65ac8b5b16962d3459f892b166d22b660a86f3182d20ee3b588d28c2b185445e4837860623ec18543e587ca20dc4604603899e10022cfc4e310760a22281c309126a0c0a22cc75d0eb2234a210c421118d115645e806d085a225a227c8bf02590ee645e84dd0a19083e23e86b882f3083c45f417782f205dc14043b58c06231a1b5c5790b790d9608185dc853b0a744604105851611d2081c103020a22ea19fc2df189d0cf645e85710c4a186217fc59f1179042638b8713050502f606888f301ad02ee60a82b9182d002e19e88ad05fe0cfc1c78aa906ca1154227800b02120dac1da8a8914ee2a2c51c83b9017628ec53c8503141902ee5098a27017a28e453b80bb143502f651a8a231466292452d80bd14dd113e2278a4308b2030452b445588b2030422a8a5b14e2002c54548ad86762b4a19ecae715ca22b456a833d15ad22b61c78aa508d211c4230c33b15a10e3e23088ad08a629c41c7845514b922b6543845314d6298c5428a79120e29da229c38f14b2295c1dc83ab868228fa1c7c341089e29121a0c453115a22c41c783ab11560d02458c385142122b64418a209157277c01f89e091532e540038b96914b2f3c0028bd0913f2f7444f8bdd04e62f7a44fc8c10d462f7a44ecc990672325a44dc89b118a33dc4118cf4913733d41e58cf68dc71b8c690840b1a3d1b8e37188c6913334f417d8d3e88af35140048d4688ab113c524845711060dac512444f88aa22641c2844e9133220c511433b867622fa44bc1b11179220e50d806f143921fe53b8a7910fb150c29e828890e711e4288486d85a60a12428c78f090a1a9435c4843847a09b41124841918e1c543e3483f88fe16da41ec56f0b8520ee33686c08df30004130883a8deb1bd437c483b8452089241cc4c70c011b4618b86d10a2920c666d839d19b91be637c8288905b1c7426184ba8a37146c28a44f789ea13dc141482b91861cec4c287428fc323143f089790fc51cee39d88c29033318c63287711185205e4638865130a21b2219c2bf086506ee0dd88bc80530a8c014805500a100a6014802d033910e61ed84388817102c206c40d11890fee1fd88c6901f0b8403982e68b6316c445d480b91820cd401d8296825f04bc45f440d90fe103446348098a620a223eec09f065e0c1a3e3c87b0f6a21ba3e0c09f060d1ec61e083cd11a11eae45f81388ecb057c0284395872a0e5c142476386c20d7c14047098dfe1c241444749918619cc3c587150e7321ec396473791861d044bc87428e5b1cf4461472b8fba2312394c1b1036e011c29fc1c305090d8e46384d507ee0b841b18247106a1fca29dc53f0a82234a29cc8071006200440282890a7214ec469471f99b6202466e47058eda1dcc14445d58eda1dac3b982890baa234a2eec19d11da068204cc0690132034a24bc79d0f4e234a01fc03f092e23022d3c4230b4d176e2ee85db11a5152639685488def1a9414146e59a4e10bc69446e39a3e348444188c28c6f18dc46946d39016203c46946d18992230a365c29b118118863d586208d332c0458b46979696071c5a644ef8b2613ba34ac5330a6a187a349c6670e851a463a288c28d1f05040ca82828ab30d242ac45638d0620d42b1468d917a192c26c85ef0b351a2e45d85c90b26154c2d944bd897a1532344c3a311a119463fb897b0ff5188632886208d0f342416e8d0a8d0b155c141465f99b63374409881505111976144866d0e89193e325864f01a1196e61c8c4a8cb3328c16b8ca48c7734ac31d465785820c0a32ac35507ed194e33c82888b47168c69a463b8b4634ca318c8031002234a314c4f90a25188e2c985750a15188645188ae8c3f222444388d28c070ffc49183f68bfb086410e86b683cf22ec2d881e70b5d17e63fa898d0ff108de0be82370511166e2cd88bc8baf13d425d4237846e090435b459991261662088c3e7022108de0be82368ba722ec2e485530b6d16ee2e585c48b73172c2e788d28733336c1cc8cdc8b5b1b1c36886ba8b4f058420045a58d7225fc35b45a39a5e0bdc69845a18af21fca2cfc64b0b35167627288648b3722342ccc5790c29165e377881d0d75163e2f785ed0505163649e83048b1713ec2884589828a0a0a2c3c5bd12de16fa2c2c6ed0dde234a2c1c51112c6143a2c0c17f051115fe45d857d0aaa156c14182890d4a198c35c457d917616bc4b785ac8ab3231c0b08558846f08dc144456584960a222b1c8c10dbe25fc36e455f8ce621ec3ee44b98972230a2acc40907f9153e27284428a9b1cb42f784fb0975152e2d085a90869152639582828a8f230414f893305350a7e14f88c088770bdc21d4105820a158c462452d8cce1ae212fc25f04b20a0225ac8c506ee0dfc0258395050909a613484b48a4b22ec24185cd0b6d143645e888f0c29142e16785e90aaa1542284c88110cd13c645f81f102d2078a277c5750b7913b62c984b289d700244518831111222ba274c6e112f61b92273c8c710da261c43444e58f86) (ReplayFast.packedGroup 6 0x24ce3c588c28f7b1ef43df82828c5b161431684e291bb1ef433ec67d1089236e6398c571876310a115c22b11b3230c3c5872c88730f1c1a1843891af32fc66744819966323c24048c998d231ea45acc3f18b122be61f8c529157306c61848a987ba3012453cbef180922965f78c0a913f22a444f489b96a22d9a44ccb5116d9220e2318b3a90e72c9459d4843964a2d0221ec43d162d1ebe56d8af286770cec576473195b62bb2371c4bd11ba31f225ec47311b631aa239c47311b23152239c47311ae3102239c465119230ca232c44d116a3072226c3dd114a301a1eec3dd089a11942398bb887bb0f745f8444d897a11344578b7e897b11ac4558b6888d711a44538b5288d3118c44d8b3c88c7118c44c8b2688c710f44418b18887b10c42358b0288630cec2318aee8677116c19d8adc87cf0a8c26884bc842f1ebc3984045842e011215ec3e7057908c6218823081e310f40784341868211a21dbc34114ce0edc4398a7e88b70d0422d884314d11a1e34386e291c31a1c470489d913a2382496ccd719d124a666c8ce6924b335c67349239972332a490ccb91991245e64384989223318463b490b98be31da484cc6118e9241e62f8c74920b30e462649039822309a47ecc13184d23ee6098c2891eb11bc5fd43d196e60f42479cb7507a123be5a48b5c91db2d1c5ae48e796922d7a472cb1f1661002e0058b0e88e3002c586446994ce116a1a0c46906822902234ca3d14a9115e69b845688c334dc69d408981122bda225c08915e9002e044800b15f10e3e2258ade81132394230847108d202241c78aa691cb112c57148e388962b8222bcd3908ad168e69685a28dc7347437148e19a361b8a465cd191195237e68b88ca8d0f33cc343489d99e21a1a41fccef107d1eee67687ba8933325424c44899926122232ccc910cb2227464e46598cb232a246ecc6711b7314446ccc3d11af30bc464cc19116b300c452c3dd17d911be5df846e88db2ef423644679776119a44fcbb708c90f76239889f114a2ed41ee8bc4914b22945e9489f913e2f821e8cb8507a111765c1845c88a32e0422848a996fa1132239c8af08e622a45bd88b5171522a64548b98915f2d94455cb4f114f2ce444dcb2311332c54441caff08d72bac231c33b15b1116e53e83b6867721cc19d846b08c62a7c53d845a86770cec565487394ca210e51e8a50870b27441c2449b939e0e1222bc49b08ae22646a1445788ae352a24dc49b108622646a0484388ae3522343c6871a0e226c67e46878d0e344241fc83f1a0a226c67d483f8d0e343a3ddc7bb1a06226c67c47bb8d0e343224cc499113a328224cc65919591226244889d193d122632c8caa8903120444e8c9a89031964653446f88de12041ee8bcc890322945ed446f913e2fa2236c46d08de0f745e5446f914a2f62236c89f17cd119e233846d07ba2f22236c8a517ad119e44f8be488cb119423383dd178d119e4528bd488cb227c5f143d187a2119445a8b9288cb22a45d0445d8932117445a8b9088bb22a45cf44518912114445a8b8e88a322a45ce444d8902113445a8b8c889b22a45cd444b889611bc0448aa308cd112e19d8ace876f0edc236846508ba2a821dbc33b15990e162288883070a11341db844b11550d3e1a787bb1189175667f83e51a0107d63b885d483df07c40f781f510e622ea394c7291179129e463841f094d20ee6318c65103220ea330c0010d5219fc330483d917e04b225dc2a3097e12ea416c5c910790146151805700a1200e00088428f8f0c5436847659176173441f46218546020403380508baf0a8c4164563854601ac028454d85461d9229dc7c7118d14e640088030a7614e228cc0090c4113b62b188c087c70a8c2eb438b854615321c4c3e3117506c645e8389071606c21dec207077912ce16784b289ab0b3c276444189aa231a1e6c51312ba14620f1c8bf122e078a17dc31305f60f3422046238f8a188a1fec3fd118d0fde1fb88c687ff0ffc463461d8c3a22f230cc6191179186e30d88bc8c2f185c45e45b78b6e22ea422c0010cc10b7616e88448fbf1f7c462469b800a1a6a36ec6dd11811ece17d844089e70b4c27947438e86230a39fc73f118513ae3d384ea821f15ec0874225800208923a0c741118512b600184ac85af0b5c3d944e989d22302373c6e711811b7e36f88c08dc31b84460437786ee23122c8c2d50b211546151805086ff0dfc462437586ea23121bdc37b11890de61bc88c486fb0df446243eb85ba0faa10dc2cf0aa106d60da88bc836f06dc45e41b3836622f2003c007043506e60dc88bc85330a6446047e38fc623122d9c5b3117516d62da88ba8b5f16bc45d47e58fca2312437c2fb114d0a8615088c0852f0a5c460486990d2231a435c009115d219643288c68fb71f6c462486790de231a22fc86b118d114e43388c687f30fe4463444783c622fa1d5c2a30975042e00484468113117c0448a81018229dc53c8a830a6e298c5338a53075628e40508a3a811323242298a630216232404483ab14aa28f42288883070a11341db88ab0896273c47389d08217293c529810b0755022651c8089147509d613682750501027604e809705010c6e18d878b060d235657d85d115f9157e2af88c4919f0d3414048cd8012111a23ac28b0d42124c23a44258b9210923b7c7690ede))) (q (ReplayFast.packedGroup 6 0x1fda533c06d05cd29961e4837694c3231443d87b512cd297e365829f07ca091c3f949678fbe259c3f24a5d80060bc41424a5b893a0a8252cc03701a9295e3b682888d27230c3c5869281f703ec0cd4a5580060a22478c681108913b63d084ec837322f40dc88f10369162607d8376888720d4221400781be001a109c7b5111621c208ac11504261622529c8c1115a307a32ec6c10cba09041444a51911a2192526c0db00c6034a324c64913d9292e4638175095105663ca88c282af2bec57e815702b20a12524c335101301b4170419f8a5e2022024c19b0092067a523c0df01c22342522c22d06e91676463888d0b39283616a82889397230c4408a0c93670cc41278844922f230c4ae873e8bab17544d9449b9396245a240c49b139612023ddc5d50f7519664e5865891c7121c471489f8726227a1eec48707260e141ee8c0a88cf0e4c233446b890e0e142358b6c88db0e4c23648f5872623d2225c48708950e3e243838e8113121c044444d890e0e4c1c2844c91530e1424383931151220e2438385110511a6243838508d111ce1c28393090e11ca232c385090e0e4c2328c3086770e14243833a94870e14243846b16cd10f62438385087910c624383850861116e243838508b5030624383850181118e243838508c62d02472c00b11c922762ea889c8d0f175434348e18baa238241fc5d5107d248e24d89229243126c49044899396122224cc9cb1912126233ac49b196910a624d8cb6866319d4461421588520f641988215021529064618283145a199c3964a3f827204ec1404a3d8d2e2d62513c8bb0eca11fc2e68a26946f0ca41814a358512254c33c87f894670cd406980d100d200ec1404a31917604b2517c67f13a125d639f89750e8128b638d871d050528ae44689f990f627e2514c8bb0b6e289e4b385b094171e345054a259182125441a86dc944705e432581b684cf2d2c0e98b4c84c30984133828083c722fc0f881e2944322f444685790c3914de53c853714ed287e3da89530fc528763388288943719042d742a9917e081c0428446854f0a9c15488d0942f19d41c0872c80b7016c39646a1855a30245f58bf28b1b307c61082ad17d6229a127c69d0d420a0a0fac24f03e911c62c683068017121c2388a1b15d2286450b800a9437112c0054a1982aa2b5224dccaf069e32c2243ca9b02062a721c2c385090e126a1c9c3931185285e1c78088934b269446145018a0212444c24a1591aa2b5a509c7730e752846192830c8cc7198c33b8844844308843fd44ff89fe140414149c7938e230a507c5330a6a234a506c8c30cea282e266872c92bb257434844d98482088c39f43e389b20f8a504c6830ffd281e45f81349047208c1e54a05917620842b0857c87970f2c4624a038d76088c35c423f847e0892091c1330246143a0f0c1e10b7d088611087f2880710542018400940309bc4ffc329106d27f62e4856d0b8d27ee2e4856d0869271627189c49333266445e49f98f6a21a24ccc88d1331270e4e186c090531bc441449f785620a124fac8bb0b92156c1c489570b6d27ce1df88d093e322fc09a49ef8b920a224f6c5cb0b8119966718ce50732333466843b78cca21121a0cb4b0c6a2d32060c34101820eda4f5cbf31811176657d85d915f911162ad86410889055657d815515f927a663182f518c9279e2b787fb03ee17124f2ccc119a122ce03680cc845f230c33a88b3045d278e230845682370dac2bc811a93c32c8459449df917a15b430e81ed0b892776204840093b7124c1414639969618e45a6470598c61c1463249d982a605243a049d7831205b43a049d582020df24e9c69102fa1cb24e8c66710890e46100820d072109c6138826b050105c60b881730501273e0b28167050120a624188290d7927360f081fb0bf1272e645893719190e4e5d8867517650e461c98390939319cc3f345538aa6086a08dc11b0b89271e33686c104821a424e2c2890b3e19b44e1c9570d7d266645e86251331270610d8282937f316c6384137826e04742e349bd917e04d24ddc3db077525964b285b0937333144dbccd319c526d619788369367227441f85a311be118431d845687230e4446849b18c4e0a224d7c5930b2a0a0a4d6cb29167d1af635d89750d7926ae24a84ec93531cac0f487e4922722fc4898446934f199c141447788ee04120f2c1fb03ca187232ec6b902461b02265c8c3097212dc265865c934b12dc144866d0e85268e4618673110a1cb24d0c48510421ae24cfc795090a267626686410a2113761ea83bf0775104e45e857909ba224c30a440d882610324cdc09f040e0332368c1330246144a048c3150a5e1b42046c08d01220a02487c1b5121e06da4ccc5710c39265e09c813b086518ce4638423076918b627186330c59146e261851b07c5102e43d88c7081605841fd4995906a0daa4c9c47b0209264629c895308fe0f324c7c32d010e0c324c2c47d02092506161808d128125fe46184c5110a23624a1c09d12852366461867311b125ee264852f0a2925e614484e30cf21b9a4b8c7b70f720a0a4adc6670cc1253e3db894e92a72014403828892a322f40dc88f70375253e3358660923324641dd48cf8696233a4a6c24304490d761ae835b0501252604f8943865a0c324a0c06b00ae153249bc797118524d613b82790501) (q (ReplayFast.packedGroup 6 0x2cc619488bf04de04b445d813b11862c9c05188cf077612143ca88230d6d2c9e461830706061e5c592c2c50d211c66462823b049622fc38c8b1991861e2c3484719918e0d2438c840916312c8e1518282963305ac1fc45018d4e140258bc47b0d7d2c561e38349077525f63fc897d0ff5104e45e864b08252c3645f812c94ab0cc42434a0d861e2952505c2f10eda28321c5c06f00da0e2c45e499389261912404c42d1011191627e8992897b11445aa8b6a890f282c4614393918613345864385924619142438393070a12f4640445192461142237c92308dd227e491889e88bb248c22e48f3924623ca1e8c92307a11136491844c9153248c454446592461192586cb0d11852c3e4618381161b22043964a9389f22a4a585c4f90f1e1e22506ca0d050908d611a8224961301b40954b0390460f24501848511752c063ca84850a21142646387150a1105be0b782c900d201424f0c8c501fe0e5c1be47358ec2313a399cb59116218ac4f046bd884615dc45e459f89c6167c24186bc82fb05f439a87330cb92bfe204841f058205a42004aa5891e2a922efcafb0bbe2bf2283c69716a91416283850514512be64f783b295ef1aac24986dc93131fcc4c487f491af337c670871f197a235a57accdb19ba205437c4af3982a305c05d89f692af171c2e2803f07ca0a5a2dac5b712ae16d24d2c0f501f22692577c48f0b9a1702535ca6b1185011e45e8207036e011c44b4aed87021442575c04b06fd2b9e54b850f014207f42234a6b94d612e2572c4910a5d297e461875b14bd2b8e1038896938302dc06285930aae15cc4e04031806206da475c061153106fe0e281bf11a10a7646082a111d60a722f4c5e90bd60a0a570cc150e12305a56fc55b0c4a17242c84add82f213c24bdc51712aa25ea56dc06d065a0b823b3c66d0ece1d0a491cb7903fa2dda044c92301122474578408981122c2248ecafb15fa24745744ad9985a0b1461546f999b61be466e49c18f7a2702569c8c50ac219cc3edc7db13121caa568c09f117d2b3e40388c312a6132425c4acd824a0a22499c9330d812b2e1f283db0ff52b261868319062223424ddc8c70f6a248223bc6a708ed25de1aa89ba8fc723143ef89770fc515662ac88c68757130c1d54ac7865a008a562c66702122112561c4950a5d2b066368c6f0ec2313c4574abf917617242ae85b494bf19c448b4a5586262342528c63f0c6114be325836a8a2f13242978516943b231443d895313f229842ae8a1c94571c545154a2f9696073c5a64a2b90f62482495c8c708120ff2477c78b1185239e47788e716962d345a18b3712562cd24b9c76307ed144e3c587150f110576289815d0a2113be41a84ee9243231c229897310cd22de60a8707182d1266219832d101e22da214c4990851119e24c892088a31144233444b88962c22491c089161510a621489228dc710a466344818c8a31a4640446f89020e4c1c284870dc511b6236839308de2ff233ac46d17f119662368bf68c8b196433a4489990a1222052c0a3014907f60fe864511751a4e461878b0cce1a9432e86928a8f151c52f497992f2230211fc013047d287e463816b14a107de45f81f1139e111a0fac1f703e927e650f88c48a031654280469d8d3a28ba4bac9f9118d237651588c68e4f1c9c46e495b8e26256a4aec3e5077511d623e84748df30e9c52a44d992ea230a1a3c17301460b0c2b142418446230c120895d09b1090e1a382bf04861be24a7c713129d1ebe47187ae957b130c26d838a9577018406944a3894622f255cc57b0af206ec55bc207117923fe06a88ff019d0c2604f830886b3220422f435786ae0d641404ab587aa0f7c1ae4ab38b1e28aa558c76304492abe43d88c6955b231c387888b13f12aae641848886bb07cc0f588d0847f0d7411f40a5814a0a02554c70f118d2a9e1108288954b17342e144a3840e128a551c1250232171a2b4c5690aa52a861a8835305012a7e197830c9343081c04f832f01a523a604a809b0501126e33989a08863034c47480d4856f126c49042b5856a0adc4684155886210f434c815515d1035e06988eb01ad2a766368a9b8cea31fc32c490f921e22f254cc01f002e22f41038728952f14544aa851693df17344f74a9594f2039c53b42b7982a0adc60b42b5982e305415a893b915a2302379cc151276305a15bc6f3056e2302464c8c909011c6638c88c28def1a9c37b43fd918e0fe449f83fc8dc323043d484950dc12a4e3d486a38f1a1e2230dc61b12d21862095c20701a5049e093812b050109ce13986a311812a4645d84850c8a16ba547c8bd166a18ac59f8b54943722ec2428a1a937320fc21489b8941722045054a8d9416230a29fc1c10a7d2a2e462855d0e551c962e4856d0b8916662cc88bc8a1b22f426d85ef0a191c863908725050527ce1e289f291632d6c4588b35167d2a2635d8a03026e0a22543c7b5150b254c3fd493191820a7449886ca9507222c29d4a81917a081c0e2841b00da06da53fc49314fb1654082c479020929ee1a08639051111d62ca847494eb1e3c242851294e70254538468999b63374418868888770bcc21d4a7180d2154252ac3a5050a204c52a4a6f88523312536c06d05c929ae264828891f3033447c80ce85cb0b9c49882e492cf259c4624a69848e09144b5c7fd12d6) (ReplayFast.packedGroup 6 0x2e6634c8b2a8faf203c29f47d58fae1f543964b978d3221ca45bcc15182e22dc38188d2972b318c63289e91415232e196809f0a0518ee465863a97272fd46044a0b8ee6282a588c4c90ee61cda0dacb1103692e4660f8b3b18850ac660a82b1182d16362c68b3a96c321ec5b049b7823626da5c7cb53000a29ea589cb2b166a2a3c59f8b1296d72dac2284b8d8d322cac59f405580aa15425c5c06d008d142646385e90a112e2607688d0954f08f411249e7882a10141fd49b793ce2a9a04bc09700d203322eac92514de26dc2ea4b87874a0e9c1424b85848e0b825c1c67310f6274a5c0c5c90aba16ca5bfcc4518ae30ec56048f980c610c246bc8d7050122ae03688f888ef122c23b4589918a10242c448a9915211344558b7d855a2faa101c20311890c6618c87b296f70ad45bcc8a71155087e33388f08433087c10c86908bc317842f182828fcf19c43f34b77938e0a222e0c9690b812dce33d8b72815302a41bd4a15824a143a49ec305127a285250fc061050919de0b4815b143e22f2277c49509dd112622488bc8a6311fc29883cc876f19dc1db4b7585820c544c7421b8ae6086a1bdc37b11892dce40987f496db027c23244a9858212a25a7c8bb0b9a11fc2d8472992da2d3a0aacae902a9047e08f85148677203c39443058f361e341824155867605525b4c4b709921cda50ac79b0f1a0c1a33ec66b0cf9237e34388cb11bd0bc663182f118c9055634c8a1502a9163660088c117ea30242c64b4f81ea03e45a74b67892e1e225b2c9d309c529766318c6513d2297438243e389860f8a5b0c6730e592d7e55d8b5d94be29aa509c4c914252d6e21784230a751c9e335872696a72d2c0e98b4c96a3122c1414b4f92a61ff432886790ae20a225a4c2c107692d1e19688b283db0b4c14441e183da07825a0c433060528de1628715146d2cf624f89d705112cce3ca8a40963f22a44554ad98ea616624f1c1190a1d11ee27e847b0a211d463a8890c924719ac54648df8b4618ec4f148d7894a200a3efcccd19a2235a372c8df0c75141e1ef82a6808300fc02041558fbe141c0aa438595b21f7c283838488df2b6428387df08dd175637285d491572b6445543dd8fbe141c49183dc88d7141c3ef846a920b2b64482465b95b2196a454c5070fbe22a2441c5070fbe220a234c5070fbe11a2239cad90fbe141c49184728677141c19d4a438a0e1f7c521443d8a0e1f7c21e40c18a0e030234cc7df0d31118e3ef850708c523963ef88e480171f7c0058b1f1665168e37285a28c771b9431d4b3b95b230d258ec7df16392c6e3ef8b1a96732b6461b492782461b7a111c123096e0a24111874292031a0c3fe43ff918e0ffc49383f886170c14480830a96630cbc04f8302957715bc403897c936318944d84203820210241bb40e38406038c55d4b27813a0c0a232c32d0cad11363ef8ad90a0e11344558a7f08c92c9634b8b3496272d5c5908872913322642284b118af616f2199c33302152b8e3398b1886b3231c38a835894ff2ffc3798c008dcb1b9469388951a511b9637288bc91632d144584a3d89c61c2446083db04de091419482a083a7074c0e78284925705a4495490d91861c2c3c687408fbf2c440b58b128dff22f459b8b43147905ae0b588be86ff231c1608423024d050660a86ff182d028e0a080a3118d049e463812707ed0506461814106fe1f7c11d827304de230441a86790442077448682828fbf22fc3ef832d15c60b1404f8302921b28b4422437f94fe22fa1bdc37f121a0dea53fc7df15c60b141968a7f013e140a58bc57b12a12b8e11d8567122d29fe3ef82c5065a29fc13988bf013e0c0a53fc8c30e4208ec3ca8b168e7f00fc2498930828f108c09441418ace08ec0a381410e7d1dd63bf87750d2129265378cd294771aa435582828fbf1f7c05188c68fbf159c11d87df163128e6507863f14e9275645f8207128f23a422348f79136227a477c25d054e23441ea82a08fc713f43558a7e8fbf1c54461473b918a20144b342eb85d223dc1754721843a09244b545e7917e081c04f89128acf087c125896a8a6f0a0c3908844837714fc0dd445b88b6141e51c80a1147512765958b3f0a0d08ee10c823b12d511260368ae2842f19646064163918a0f244ea40a3814603e407a821712d6254c462842302c604a210bc0a30cf619e4460824708460b045244195850201ac170412986920b044ee4127928e0fea051c0fd117a15e41108835014625ac33d821f0cee086410e8537024e22f42bc8221106a23041f280a312d614dc463825d02520f1c1a483ba8253028c4b5821912ce22ec09688be824f179c463849d118e049c463840912ce1f7c45d8103032a11242b3821702520a0c347814709b1049e1fe834906be259c3ef88bb020606542248567042e04a414188bf0546049a2f3c5e7118e17d43f1872f869224aa24ec169117d04a605a828b062e04a20e5c49d03960a9a094c8c70252129439789168e33230c39d89830e7d14de10f8219118214dc4618715163114de1378329117e087c10c809f164d116e22d80c10a6e298a18bc47b0d4e1e3c35f40a3917a15e4110883511820f9407a80f912a6092c11d8249118a028c38c83170e2a230a18bc23b049623bc34840a384de22fc09d832916620f1c1dd88cf01460c1c18183171649)))) (q (q (ReplayFast.packedGroup 6 0x114459288989853120c5144ad395a6231260bc795090a143a575c0ff072e0de2383c6f716151c0e2618b0086331c0c38341ff878a07fc18c49f7918e139460b42b9857227da0e7caeb06ed066607f81cf03312c9e2678b268e772314338873a9307067c54b426b857e09aa152c2a51305309e32d89069843130c54b4ba9918a155c3dc872a83930a9415581c8826304c414047e18aae1bda0e6c8c50aba201c3f041c9839a07224c1c23905410ac64c18bd881772e8c5d482b101761ede5a988f68c671edc3194c1f93de16c260ec5cd0b65077e0ef85b29837220426547bd8ce621ec5fb865d08fa1ef454541e79602121453a84c903ce16c45018acc89371e5424d4c1990460eea569c885118a2084569433388560cca60bc88b102d3056179874298271e5424285a497b7231c43d8bda8abf231441085570f7e157a541c5dd033a0e045804231918e1c3c541420f8d4e083a025c04b033108be3ca8083045e08c418e41d190460eea0e6c1d1039a0a12608cceb107d1c1e38388d2824b11fc1e6812514510c7e4c8853909922a5a118c231063d26d613789b483a7074c2ee468f8e561a3c3964c0b883a23424c1c9830e2e042437b820e980f10741994c05918a03fc2ee804d06f9300e41283ba8ad715ac2a948ab866a22aa5aac2ab12612c9e1978b2693ff0ca418649ab86920eea4b6c715058a27fa34ec7c30d39114e22f898d08a525365aa845c873f29e453b80e9073d1ff64a68280873f2a541cf89aa8ff31ff44b687f897f3116c5fc4bfd984624125fdc8f70c561502441c541110618ac47b42038ce6080a5fcc7af16092fde33986b88d8719cc3614323864623020f2c8bd0af2046c30a81e50c3909ae1358aa697e3135c30c4bef91822ffc4568b7897db22f444685790b36288408d81e582a207925bac26516e92fa649a8b6c97cf2bcc1698ae097cb015c5eb4be382f22b444894bdf97be29aa448c43314e121ae4608c01055a2eaa3d1c7a3112219344354be180aa0a025efc66d122d07963fd822103ca0a225edc7bd12410e4e3ca83928633104418c40d580c603525e6c31114210c8e2718bcc808b01141914bb5976a254a5c4c2c117b50ffe68a83ff08122efa4d5cb8914f11eb646087ad1355226e44c889b08a12f76123868315b52f6e1968a6697b3274c32e869097af09dc5cd893497ab31b42444bd3948612221a0c34110fd021e0438a9e97a319d46064bcf98de12225d8cbb115c12f3624784a097970d843b18bc9894a29c246bc76311ad2f1e45f812c977b13245de4bb589921d7c3a34ba9980223045fa895f18122fac1568ba294cf108c5334b83917e04b2478c40d10f60ff2319c66b11e10ed61da8633085e22f42bc89889703103443d83f8920315e411044619116240222bc46108ad2c662bc8b188e531ca45294b7f89861cb2547ca8f16d5252e4a583f896e3096c54f4b6181821cc259ccc23160d1bd61608b388843133c21042d78dea0b5a59cc41f07ed2c765f5895e9633224c341898890872c84594884317512b1662e8c7092bf22945d18b3b115a30044534541964211a447b8b25113d0b5e2a082d683971e2c58c895f0e8507260e581c9054d270607b80d914d5195e19486568f231a940658ac48ecf230c3c8876691e7032c2f689c088db23cc23643d187a211b247ac8f311e9168e1e888f488c3168c23049059672241258dcb3918912c1e59c8c468897112c58e408981122c7222ecb7108b922565838b1a885f225421788bc91df23bc46042238446230a4abc43512ad25ce4b988c696272d8446149e793ce231a581cb8111752bfe5c188c28cfb1c3433e49938d4e264a0a3c161028d0d161a28afe95ef0f1c5814a2b95ee23024d9ca2b118d191606380cb136505be3538644810302040b745698b2615a224ec49d1625290e5bf88c2934b124c1b5462180ae188239ec40d08121cf4462487d8a1e269443e446b88120fe2119cc4308d50176119822480ab017402a446b9a2a11aa44fca43113d0e7e1d0839f05092e7e5cf8cda92fb2d5444c449d976a1272235cc5d18e22aac214837f177d114623584508ae300fc06641fb917a224c2b8897d03f618625e2c4b70cf61d5a5e1c001178313ec27e82828de3056c2f346e98de2123c374459982f216625dfcccd118a32ec38f85d4977b1d7c3a14bbb8d32210a3eec25b0fb92ee65dc88be91bf20fc3dd88de977305d42f3474f8e961d3c4c44b3b98422cea5dbc2c111952ed644d8b548123024414446e189c61b825d9ca7901d229da5d2c33517491bae33686eb0d7d2e2653b80eb81d62e224b0c96106792ec616a8af2913718ac59b486d9136227a1d2ccdb19ba197c1d383a510d92ebe43f88a8975b201433c87fc824f231c0ba812694a703f407a80f91469226e5cb889a823f047c28846f396761bcc5294a99953212625d5cc0917452ea6589869716a9247e196891e96df318c63282f385de0bcc468492b9256231a5a4c8c7083e2d22505cb6f08b9140e196809f0866140a17ac2f514152c165828b1a929b09844a64195886606525d3c40508012e96164891e847f129411f82809747307c59d4211842210fa268c8c7111a163c40b44bb89a212ea5d0c7310d310b96016803505c9247e03482e08367247c0d94b9f970e33725cec32d013a140a5cdc09d14e1) (q (ReplayFast.packedGroup 6 0x197241bc935106d1a8e38586a295c72bc45824adf8f1a13ec6104acd971622f2553c58706d62c5a131c26304492a861a7835512d52a2e56d82cb164d243e162872315b506d648781b494370e043a44a0591161c3c4384629833e18a23edc7db118928060ad81f1088d27e61968b088d23230c385869093e32d0c5ac49d197662e3a2b6c56d15bd00d64608bff115a2eaa016c02d006a0b9a0f6c5df03d9270645e842308911fe64a987f88c3b187446349ab900e15bc2fc4375918e292c1fb88bd0af20dd2254c4a9118d264e26186f691d723ac45e45af8b5e22ea4c4c7b51759108621088c68a5b1e5429646458f8619fc32249639042158450d45af890a16ba02ec22700b908d61138234929728ec3d086dc85730ae414c421b935e086a495cbb11745247e5508281094a19561148aa68c3b107c32a41518c3a054430a489184ca224248dc103020215f2489c28913de04742e148d9813e10da44dc99f0c8213344b18c1691230f1c4d547b391761214502475f8b9a122c2e1448d891a173425845d989ae1d7c3ab41ed8bb207b40ab41f983f21eca399c7a90d3e2c2a395c277057e2022361c8bd1126079235ec8f305050f860348ac6866f0cdc46643d787ae0f84468465784de195a357c2c511ba230a347c78b17ed19f612789d08c5f27e414441b38366225a1fac16b07e915960bc820b1329154614a85508ab320f42ca88ba8aa30a4c066413d932622fc09e43f587ea219228dc8c712960fea235c795090a20843614417918e0d2449543cd885e107c35e865086eb10bc20f8988840710bc4498559117905761e6815d159901ee198820280ef01dc03d837487e71c7428d43ef918e0d545a4432b848e1a0c175410b8656042a1d8c41518150d965c4841682ab116c0aa42e5918a278449786f4842711ac463413188662e72046c6970c7222f201cc36106be023433e8465076219f4357873306c20d7c0468349118a19cc43d83ef07ea0fc41f9834f0f161a9434f878311820cbc3ba88d913a60e042a8813111762b4c41085650e561a3c001836510e2084c172888d0c5e00e233ec73307620d841a488c507e20d3c139827904de24d446082a30cfa0a0c2af883d11751cce448828b0ec60d841af808d07ea1cca448c28b00ae1d8a1d8c36106be023421b83b08d5f0fcc1b0835f011a0d241a786af107a22ea357c8c50ce621ec4108a8b0d5e0cb418647fd849e1bdc50088c08faf00fc24a8207019913b627688c08cfb19ac33e444b88962bec044838f15ae2b5448d8afc863b230c3cb831c8d5f0c5448f42b18562230a0f3c1e711751ab6356866d0d5e307a1ffc3ff118d13fe37b84fe88a3226c228479191861e545ef4125824a22ea231c4330ff910f621e84628efb10f457140bb81762302191c0f306451cce00688908d331a7c13983028c5f222c34c425784ae18ba152c2a511811bd657588c48d3b2ef446146218dea231a1c9c3931185186e07c89c0843f1c3410f45298c3622f2288c2c70e650c060bc852885fb1c6c34e415f82be188217cc0c30f21006e00d801702ad05362bd814d0b85072e3eb81bc8257072c46140ab987a22fc137827904ee0c0413980ab11821ea4512867f040e244a055c26f118220d4180827904ee22fc0b889f105f20bf413987ab00da081c5eb85e713aa266c0958381027a22ec0fe803f015620b43c7848515ce144429e85430efa25e2489c1711226111c51f88bb03fa0a8c1a38c2d032206340c188c309f22a0a61ec8bf05fa292c1d840258542009414b4c3980da2b1a48ac915077530de04f88be986b0cc4461872d02d22e0243bc877118d30ce1e383ba90ef163c2ce473986621ce4461486f903e21dc4374ac18aba1642244cac109112e862ae83b282ab05545d049918c7e2642229c453118d21be321886e8dfb1bf416e427b84f60a82618c1fd088d27e62ae89f8985f27bc2d94b8984de230256dc26f16612ac619889c2837706ec45e4919878e0d2448c47e595620a02093c8c70582049a20bc8c10652105a2b2ca8b0aca1f92412c55709a90b8600a800f094a108c17043cb81b203cc3844073904a0f2a023c09f065a0b0445e820715b62e24036802300e6011c14246e191821a7c3704ba195d222ec56a88d51741176e45d847f0b6616bc32185da962b0f9458a434191060d0447b4c2d8a02188c14141b9918e179444684e6807322f429f82850bba00e40dc44b5906a2622116c8c5050a08b425a4ae388c62daa3dec8c30f16231443d882115c62bfc3de4c2b98de2a6a330c15d13dd152608f8580890f139414185490cc1036e4618715090d035606d80d48aa301a42a84b458d3e144a0e4c1c903411fde34f859e8493087412487f68e670d7c401402b806600ac17346ff96521bfc5a28732965715ec2bc8896963320d458c44ff850613fc4c2480981420c0a24ec4331011118e22d88e315e22c145958463093a114248fc79717b121161968433106d19f633e8845048e10cc48f489b88d2226a47cc0db11f1227e59b889e964b0d3c1a488688c5f18bc316497f97d62fba49cc4c9182d0a66460829912720a7a44cc8c30e2e25fa421c8c30aa20e043c6873682af055c46a88ba8a5301bc29480cc8d33223421788bd00da203a154c8bf03e2056c154445188b6238c5788b050e621a644218b2108d2) (ReplayFast.packedGroup 6 0xd34052826f005e18ca03bc239033d00be0ad820701720d2c1a680a5005e1e6c1c08c31090a160a017c20706960d34052837102e20ca41378433061a27e44678347015a30c4041879b00da266c01f83031446084409388c3146e0d241a1834f00a204bc1d78447040e0ccc1a3802f070201b44618127065206340c8818315720edc419883500ee10bc20d835d055e0a1416a8239024614f449c407780da230c19481b7111a0ea42a1853d047227bc14484b105aa182c142897500ed0ede1a38183024e2a9c2e183b7085e08844f7853d12710ede0db888d0c16240440b89ef0f0e14f428a4123851227bc23f81230a8612b211cc56704761d0a03bc23900ee0bb21d4c88d152e1e1c27e8785102e2484268860b0c0a183443c8875076e12c42dc89ef0ed213ca1b8c32900da00ec4cd41e7910e222424284f90c5229d429985350d2a16e4369881d0df9014604f8050834b1214280817280a30f2445d83c7078a0efc4118127065209bc02889f900da081c4cd803f025e0ea44cb863306660c0c3cd8083118628dc0ad8147037e13dc2428c310b5e05bc48d81a5117617fc1e8899d0f0e114a0d2c1a1034a13ec3c2844709ca14b41ae88971501069653a8a83081e03aa0d0c7870f06079a0b9c6f70a5a0a0a093c8c70846049a028c945026a0f2445d832904de0ea44cb863314960c0c3cd864903420f2445d832904de265c1818139002601ac0b983470702014446184f9160207f44ea41a1947e08f4135823511860094198837106da28dc0d0815b0a7e07c42ee8b0f034919261e488bb065209bc4cb83030c661e6c4a28a4b025e125441a869f0c9220b44a083c70d3e20d4411894504de09ac4618331146e1b045ec86ef0dda21e443a861f1459250651f8347070225041e488bb09f22bdc4c14a2d8a32234a511c335040e23a401141a189f2056c0d04a0186860f6c12e8c328343230c44d853f034207f454149c993e60eea48ec8c506860dea44acb9f01ca1a2222dc45b160a225448e862c836b288c0da47e78512254c3f3415791ee055c5cb4897911a225a497cbbb097a1ab448fc69710a90abe4608239055d206e41089c885bb20bc40d82dc920b1fdc4e2805f0db500f601e85bc91f7107c1228ba491c70cc4107489f8ede27ba3d9c6410f65218e3f188ba90bf18b45cb42cb859628fa1d5c4fb0755215659a8b96904b0df449783788f8322f459b8697167e25323d7cb33118503060608b05112a24745b047a9849e2bc444a887315ae2d82397c8bb15aa23545fc43cd91ca0f32395cc25160d1c6e6128b1a8e1b309448246e798462c6a33ac67511f51abe33a8c0e8cb3196447d445d96ae1172356cb5716d5112e2258b2c8cfb112c597400b8896002a044c089165919860448b2e8cab0224005445b88b61eba31bc45b11c5030606087ae80bf208c1f283ba80b3016402f8c34813b027458b4633932e27fa315c6ad1175086e2f0821a8beb032c3d44451819619f212fc25f123d10f621e84508be71f145a444418b26110212dc25b15f913de50088be84b3096432a4337841a0cda26ac2c10d5d10c639788c68647036419142c385862bea1f1c71d07c50fd61a783f4882b1c3431943cd91ce0f321e8c5f50be615f21e6c66107a10b3e13287c0849f03044714177857e263a053c8bd166a18ac4f84045808a0c72014cb0d117e027c45f80a7059e2e2446088bb10aa217c4318715058a0cb4181855f069209e413b893502ee164c4de83ad0812051c094824f117a0f340bc862309aa18dc412810307c200a459d424f868a051c41a81e4822710545d340a7917e28b445d847d0e3a2e24460824f05161c5438d82c51716044c0868b9b09ee232c1968b6d0e5605dc4de849b118a0cb43ca80a7118204e451f8bd700d20e040a388bd106a1594218882d18621b9c287446988d2227a5cdc1390e2a0b141968081106d2e2e45d8b8908ea23025c4c71515a2195a0aec79502b916d62da88ba96b320d45524b498aea110a4f1c11713c5162641a8aef084a0a221a9c3530b11227e5fd889e96870cc43f24b3b970e0df2373c5430a7a2712218c50b086205e44ca4211807a08422c2c8c10b0a125c3734b278b62040c41183768d83208c1e386c08de721ac3798ba2935326a45ec42af91820abc1504b1788662f8210dc2830aaa086a25ac57909692c2e1aa8400914f2e8c59d8a7f114d2bf618a80868c7318e41338af48bbf006c2ef8b8e877322f4325857307710f8e2f783e292f3230427184e9106a123c4bc4afb802600445cd496989ca231a44bc58f10c90736462882103991b6e5778969154918d60fe844687d30f9401f86db07d114561c080570a29142e19680d2888315cc28543ff8c6a071c45e416199d6231c0b08d1508822efc1a483fe870f0e1c44b407b879201ea575cc01118223ec4818b7d0cb12006400845887d3230419483e89587273c0284a2b865a0afc181473984521ce44624297918208f4136829690e72ba446a8ae28cc31bfc50544a78cc216c20aac3d307b2234203dc34900f501960aa8872805b22f4032802d036d0d6e00a800f118e0d6c25348fd91821a0c41a8a2a91f723ec47e8a7f18191ea646087a90cfe28ec36e473186621ada31bc83515850b8619a806d047a0b82316c45b0e61095e37786ed04ae18dc316465d8312))) (q (ReplayFast.packedGroup 6 0x2ed22d6ca0f10ed152e34f8795090a1bac45e87e3142215e444682fd106a161c5108151091e27142c489cd135e16b427d84c30a962c0250cc34101ea252a41fc59302e51c9e55e883f117623cc35e8a3b0e4d221e3398821182520fe45f812c8c1b2ffc30688c08fbf2f5444e46bd8fc61af2343ccc3110e199441f88df0d0e1f7c22b83450dc928462f7858f141f19fc4dc49d1917e04b24dcc4e5136320d411548db997a231466088870cca20fc37288db08ad077e2e481df0b8526062bc8835092a192c2c345b7825e1b6a0f4c8bb0ade17243fa81e90b6d1b8e4848a9d056e1b8a4a5cb2111ee274423441a78c6e069a1c3c8810bca2234287438387060e1a4a2c6e508ad250631486ee927f2f54233889c92771c2c488492995c22de2488c893122109861308a1091cf239c22d486d94921c7c436491b862a098418648e197a22fcc3768c09056e2e8c49280eb11c1244634187a10bb11b9e45686e6879722b45fe42bb87960aea485cbf10511241e457848090db2494436490392122b1445248ed904a22bc2338bcf1139239e50c8ae291cb1cac22b489798ae18145c845d3920e26fc15b85d290db1d7467188e508ad1b8e66086e310da19943d4889691c31d7455588e108ad239641f872a91c326e439548db8d0e2336496887107323332464ccc110d9229e5ff88c1115a240a452c2b7155622764928a490f52338c44bc457107e1b921c2c47318de0e12240cc6d09011b8e3718928910f1b8c66a487194de24a2436ca6f19a920e662e8c72904b316c48547f798b631ca3ddc8e511d9195632a88e68017002c47347a99a2622723b4cd1311c11b9668986e48ebb345444e47479a2a2382395cd150dc906863bb81a0801b00345e4442787b2109a2d8c5b11185082610488c28beb031c2fa43ab8e2e0eaa0d9c1b311790d4e1a988c48e3b209446245678ace175238dc65b12111bbe5f586ee8e23252c460470d84e61a7c18546df91821b7c4c084a08dfb09dc51546f38e2a2a4a213c4271199138e1f384e28d830f1c41186f281cf018c07380d28c7733346278a43115e2a6c6608cd10cca20fc34384570c761eec66f87df19b6337436088c88de71e2c3fb417182e223da377cbf3006903ae62788db01d6316a376cc4f1216316c61d853481d71b9c075871a823b29e42a18a7682172cd445e858d1746042c44180f702391b4e54d8cdb19ba31b4360c815074e2972350ca7914ee2ecc2a18b9486130cb4184469597fe23044568b1e8bab2ffc4608bd10ba9192616082c5124118a65fa8c090de518364568b1e87ff2d341ff8b4a8c17008400f81e68c0b03640798ae08bff03e407e8ae08bbb005c00c81e68bab22b459c445188a20a0a0f7c1ef1535047654a8bb0822f047408b86b68ba72aac68a85d48b63131438884d887d722043878746873b0e741f545af82a20a222d0c8a71885160e40e85b0866f26c419b4421918e0d54210433790720a220a0c8c30e1e0cda085cba30b1a0504085456797a20f4229acbf301c914ce5cc8bba864f0b540f3410b90fe220a072c6af0215033e03180e5064e033a296c8c5072a2472287c817005221c227bc13b117d10ee45e8b370d2e21b21e8cb390d421caa030c697097900c645e806100610f263798b1c876f22ec4108abf13de30a414443a9827622fa1d1cbf5180216346048c430e363174488846718e231cc1b8c761189e315a19bcc1b118506be0538b210dfd00f601f803c835b06b40d780cc85c70b8c49f82e8806300c406b414b8a1e052c29443078a7a131c28742ed8f360c1a016c8bd02ea011c103832d00590bae5fa88a4855f05e4223422f91821f0c33f80c7118600a4228422b911a1682026c88d0969012e026804a80ab02540b38054842310ac19b41bb917a287c0dd42098f2a2c4a0f7cc4f148507b613783db0775079e579893a83532ff4075870c834f116c4398ad6834723545b08b96833b2ba43d4417183da2e5a085cb390e5603ae53f8c08815f01b4011403b807610fa03ec3e5077500be017812d117501e6461871d16fd00be04f802e80a300fc416402f827600bc461812704de28dc49e8051139609ac51f8171068e081c0c9844680a301441ea807d00f209bc319815b015e081c223405184de014401783ba80fb10ac10483df021501e6194826f132e0c0c31988c3055224f40938a3702b601440178079065209bc4cb863311860aa449e815b00a200bc09a8127000208f41358235066212141dd83e507b603ac1c084c9098601f4194826f132e0c0c31988c3127a28dc0ad812d025e07f40eb81eb033a121419482f305d6222c3ad875d13de16c440e8827034613e428c822a8347056c61c843f00da14fc01f8ab90b85067648b840d10f2079c4fc8c39087e020c29f803f11a22a9c0ce816f1502182c08184b3050501f622381a3034e06a40df807d05d903ae0ad882b040e111c6188ae703d6160c17989f900da08440754079947e0a8c1a38381055e07f40eb81eb030606340c8837100f208bc27284fd03dd08be0358a0d08362cac0db888d15960e8c21d8843104901e6461848516262c042c1837706fa026403c822e86e309bc1dd42af82b604e44ea41e7890a140414184e50ba615d40f382210c5108ae5078a748423106c17640b9845609aa017c34b005e0d1c51f402f8696) (q (ReplayFast.packedGroup 6 0xe943eb889d06d620b45ea860f18ae0eac62189b90c5219e404c43d394c618b45ff8b21172e252c3148bf503950e7e20e88bf02d20ec41ae83418402111a184cabd0a9d072e6218a63197a23145908c4f01d6209462b8467039633741d2865f17660234184881519b50c26382869517aa0e520e5c82508ce298c476889d17aa2e543828bb307fe1832057ca4f0c6e2c8404481a716c60f3437f8a0b114e30ec32d88c3006a22ec03580af165223545748ad50c5a24bc5f586ed197a2ffc5e886ef17e603ac2338c43189e315c460869f0f1a12143758ceb115a298c41a8ccd118a22fc04f81cb02d2051c0948b350a9610745cb81790682111c4bf81eb03e604bc4578bd30db6292453d892d037e330412141cb917e293c31b8b210112069c5b183cd0dfe282c4538c3b0cb6230c01a88bb00d602bc59488d515d22b54316892f17d61bb465e8bff17a21bbc5f980eb08ce310c6278c5711821a7c3c684850dd633ac5318835199a231409786db06122cd411681ca84871a1c3328cd111be337c66d8831073e2dbc23741bf94c606fa0e5cb95074a1f7a035c8bf025a23141a188c3006a293c31b8b210112069c5b183cd0dfe282c4538c3b0cb622fc5ff88c116522ba445d8ad511aa18b449785d5039601ac4c088c080d710ec5fa8c090792310c20c83c704ca0eec41a88bd02b623043f188c5048628fc151806b118212542fa81b107a60a0a20cc8c119d61254462878d0e2a32f44bf869f090a1ccc45a83450b2e22844518839072213b44848bd5189e119c1ca43d998622c021e9c17909dd0e5648388da872313e440c8a39107508b6103809f1871072e11688bd006a01b445f88c1013e0cb43eb84ed039508b645d88c1006a230c3c68715117e08b423842f394c6293c4df87f718ae310c1ca8628845b23141e38343013e090c1968265025e0eec41a813b0272265c51f86db07a60f644e7809d129201a45398313061e0e041c88331142e1d0c20682e5045a0f840bc82010e4a283417984b708320b9a1c8c09f118a2474296839107c111c645f809f118a298c67588c1118600d434f878d117612143758c3b1642293c0d38b2911aa2d8c5748ad50c5a24bc3778c4317d62fcc4568bff0c6e022437f8a0b17a232f41e688a70cb622fc1a280af189e1bb40758c5708ce072c59a8b97068225fc5e988af11b612041788309000604745a98384872b1a84234430994f6310c62b88c1115a2fac3168bff16422e5c4a5897f17a622bc0df88da83970cb445f815b040e1eac216806d187204ec4cb849d071a072a0dfc481070a06d65d98b94815f23043f187150f422af448888c10d3e15e4272895b12f226bc141858f0aa5026643f8468806b22fc09688bf013e30ec5278637164202240d386ff16c6282c5948ae915aa18b445d88d5125e17545ff8bd119d631e446283cd114e196c46188c1006a333404c8981117a10ec5fa8c090792310c0a387ad037d026645f8309013222fc09d8139143d02664608035106a333461d8a4f0c6e2c8404481a70dfe2d8c5058b2915d22b5431688bb11aa24bc2ea8ceb117e31e465e88c5079a229c32d88c317d61bbc62186fd065a04bc09d8997147e1b6c4e78a7300aa0e0404c8207028e02bc5ca81b4813322ec46088350db630ec6218a63199a293c31b8b210112069c37f8b6314162ca45748ad50c5a235449785d5197a23141e688a70cb622fc4618b35172e252c5f788b510722aac524839505460bf424287950af220d438785f30a9e276c249847518620264416887c872b1bb431d82b712590c2645e815b0f56081c223813b03e6287c103843313f230e45a38045061106fe65e88c5189e03ac4128c5715560adc45286d311b501160418045008106d65cf8902806b22fc5278637164202240d386ff16c6282c61d83cd114e196c6758b2915d22b5431688bb11aa24bc51688c5068623040df8495006a26044604035917a10ec0ad8035078e09941dd812f07a60f640da41bf917e28b40df8c3b149e33ac4618a0f14c618dc5908089034e1bfc5b18a0b16522ba456a862d1176235449785d5117e31e465e88c5079a229c32d88c117d61bbc62183951642069c5948ae915aa18b445d88d5125e1bbc6218beb17e6298c31b80890dfe282c5ff8bd118f232f446283cd114e196c4608179040e2cd45cb847112de123c17e85791445123e62786ed01d60d1462b82b71556236c2bc8c2b0b7e22bc2478a2a88e32ba456a862d117623545908207166a2e5c0bc81a7165224bc3778c4314c6231431b80890dfe282c2ea8cbd079a229c32d88c10db61c94382894b12122b144bf82b7155622d454e834511b50e5609786db072a2cd45cb894b12fe22d441c8aab08e21d845628aab197a242415b8a63118a18b45908b97129625fc45a8a9d068a236a238cc4f0dda0d1445782b70a9906fe45e8207072906d6216824308e228fc189830f00d606fc0da403597ea00d46218bff17a231e465e88c517d625fc3d688b5189e1bb40758345115e0adc555854c945b20d4460454d9856236a1cac8bf027204ec462834302b6111c37e832d00da30e44cb8a3f013a15341818395032206341d6837c9457252c4bf4a238a1a26ba50fc6fd0261283e45f88cb132d276e2bc81790aca14344ed4791896e1e424e6c78d0e2a1ed443d84610fa2) (ReplayFast.packedGroup 6 0x23b45ea80b116f1055e01988c281632c844f482f10066055a026cb21149e18b45cb8a18806322f45cf8895006202c4199403387fe28bc52e402d805a00cc46081bd009a0fbc58c416196d20a22026cbff149e18dc5908089034e1bfc5b18a0b16522ba40198b8315aa18b445d88d5125e2f441e688a711820f2c46181bd110e00b43b0843b0c521b9c4848ceb0ec2230446388bd009a1c2c45f81691382108c036857b02c218741ad82c9147d058646388bf02d220d43a782c1013e041c4218972809b22fc463816918f2041c61d87ab084208ca016c02d118600cc0de81c51976313c5278637164202240d38b63079a1bfc50588a7118e22fc0b48bff11822ca457482c1170622ec56a88d5110e18b44978bd107960fbc41a85791302298c196809f015630ec2ea882505e6119c67580e3036a0d3c3948a7b02c2231c211804d00da0d8a0b0cb35172e05820dac8c1106a2c840d38b2915d218b449788c705822ffc25483b5166a19e45cb8a7b02c3252c3148c4317a6315c30681b517a9038e666886c805b313c5ff8a4f0c6e2c8404481a70dfe2d8c5058b29166e2cfc45e8697097a2f441e688a711820f2c01988bf118e108c61d85d5104a230c0de81c5197605a457484a905820d3c01688350816125458688bb15aa2354443862d087618a45fa80eb1886119c62b816117aa318c632873b0ee627bc07141c5882e22fa0dec033118e22fc0b48431118906ce4ef85ae83632e1c5224155929a247c22e414d91762b5446a885e81e31e5457f83b681df250462140af98761752026c06d0fae184c3088586806700cc45f812c806b315c49f40339182230c01a88bb110e00cc02640ab8af22d64097404d917e232c4cb4041906a15e42c34033917600d401988c31182221c13288bf11b2013445088a30e4e0102021c1070055010619687e3106a1ed44468579129e1af42c784c315be0e2c46e84d5015614e420f8b850ffd00ce46188c1006a22ec44388bf0f56041c2818035117e027c45d804d117a056c1038c31025e289c461878d0f0e1dec3c1803312f60532019c04d0f061dec461878d006a22fc04f88bb117a056c1038c31025e289c460888704ca236443d80af117e22f40ad809f040e111c0f5812f020e1eac460802b065a01b461c84330a162d1c3eb830d0676020c0208835105a1b74217804313120cac0788289006614f4077414d9182125441a882d0ca62892057cb5d106a1ed42b780ae815715e429c8650809b013445f812c809b22ec46088c3006a221c13288bf015621ec46c81b1117e230446180350156013445d8155041a0804443887b0f6a09944d9864902d20d5420f8b0b12921014203830f029906c65b689ba82ab221c13288bf013e24f419688d910f6041c2138139132e287c4a487e306260c3c0aa892117b60d3c15184c3147e1ce42314155917e04e4083826502d20d5420f8603088e10140f5814d8f6205541dd404d8156230c01a887b117e230402687b5111a19fc28785ef0c92053444386bd1195053609688ba805722fc04f87ab005502ae05588bf0259041e45f813a8157230446180351176221c05588bf013e1eac09d8a1e815723044618035015622ec45f8887117a056c04f82070f56111c618812f027607ac51388bd042a081c3c6871504ca056c43d88350f6a01b421684a303620e0c59581b3038a0eec057838d0f620c9424e40af8d06222c56787fe815702ac09688be815702ac01a87b5118222f445f815b118621ec45d873b029a041c057414d917e22ec4438265117a056c04f82070f562364618812f0276289c50f87b5106a22f443d878d00da2d7c45e820702b608b41968b5b132e0cea083c8c1092a20d445e87150f1a13e45ad897b13de038e45f8449025e0532055c8bf025a23044618035015602be45d8887117e027c3d5813b143d02ae46088c3006a02ac38a8732815722ec4438265117e20d445e815b013e081c3d588d9186204bc09d8a27143e22f4103809f02b601b44e68b5b159a2a62015c20702b610b41968b09045a01b4219802b101e14fc0de810709310266196822d13f22e7c0718894808b1bc445f4035806a22fc0964035918220d446180350f1a22ec022849509f225ec04c882d025d026646088350dc1023e62188b5107232f44628c4f0dda22bc5e988ed08ce2bd446d89e9090101ae1988078808b30ec5748a4f15aa18b45b188bb11aa2c84047843b034e2ca44978bf517fe30241e48c43006a01ac46188c1117a01b445f820702b61a5c59b8a630c6e022437f8a0b0baa2f4441a8ccd197a23141e688a70cb6027c2238c31025e07ac0f9804504ca0cb4116814713f2265c4a487d7061e20b46758099118220d43c687150be61a0c38886df09862b7c29e82228133313c075833b0396315c215811d0d12183447640458276027c10380ab045a2d1c4fc8997008a2522047c8c5015e0f1c460803500d622ec3f18a11117e027c132812f132e2524189830f013210240b48349025208bc4488403073e023c1bd837d0452040c51f84b31645026645d88c100d620d445f8579006a1f8c50888c5015e027c09786db118633ac1968c3b149e18dc5908089034e1bfc5b18a0b165223545748ad50c5a24bc2ea83cd114e196c1848c4f104a32f45ff82f308ce298c5e88ccd07a62cd4116806d172a))))) (q (q (q (ReplayFast.packedGroup 6 0x138a019c6bb13860744198855100d2235a00fc8c500660d341a5834f1642293c0d38b29005a230c19288bf16c62354574809f0132274456a862d125e18dc04486ff1416006c5f58bf30d5e30ec1e686590cb61bb429a8a63065209bc6758077111a0e0c3c68715025e13dc1d78a3f00a2027403482c318020e0460482390162007c58e8ba3016611a200fc8c5173e027c6278ccd1876230c65e8c4301d60a3400f8c5708ce081c30281b4806704bc00d8beb1642293c0d38b29005a230c19288bf16c62354574809f0132274456a862d125e2fcc2428a63065233ac03b838300a230046048033163a2e8c085846913f2071453c40339642293c0d38b2911aa2ba456a862d125e18dc04486ff14162fcc3578c3b079a196432d86ed0a6a298c2bc8c4f199a32f40168c4301d6315c2338033013e09bc103822d13f210fc618801f007e2d3c07980d901ea17342a1805f122612b2019cb35009a00cc00f80190bba2ecc0f38bd3011e236c0468384816708cc5d840b1803200dc14d88fe806714d4666803280a312142bc888d0f1a00b441a87e30156284434f86eb0162139427d83e70bae27142c48051060102c63c684850d3e1bac41a88170fe61e1c36486d50d7620b42e185a902b902665908a4f034e2ca445f815b166a2cfc0b3816b187618dc044802d118a230c1928b63079a1bfc505801b17d6196432d8485013e298c194826f19d601dc1c1878d189e333446a8cbd15d204bc09684f703b628fc56a814d119e08f4135862d009a1ab41988bf5163a14d437686af188603ac62b8467013202c43f18c1309ca074427d85d7027e0e2c2a840b198020f0c019801e8133056c59a816b17d6027c194826f0af222344618715199a30ec65e88c50cee139c3c188a3114221d435f86b900be1fcc0f286c90c8e30041e183cf116e0e94058403381b218145bc808e803f333461d88c3197a23141d28b950069006e016826f118a22fc00d834902d20b044a48403021d006e6278a4f0c6e2c8404481a70dfe00b44618325117e2d8c50583cd1652026459a8b3f013e30ec1c1807703ea27440a686ad0cea2ba453188d515aa01345fa86af03520394412826f111a1e3438a812f0272265c0ca894905460b0c02a8313061e0e04059834f0472006c43587e3066616b40bc878707b1006e6278a4f0c6e2c8404481a70dfe00b446288c3064a22fc5b18a0b079a2ca459f809f13a20534356867515d201dc53188d515aa01345fa86af035230ec072882519d60e0c3c68ccd197a310c0758c5700360b0c1c082a30026230c3c68ccd0fc60ccc4dc86d502f230c451983e1003d006e600828d04020834344803511da318c6328033003622a408e82f4816709bc4cb8949061e0c4c0ca8069054604bc46283c7013e33ac6668cbd07760f7c1ea810f01661a245b7803510d61f8c2a889b90daa1592146c2c30702004c1948c3114660f8404b803f003d00d66278c4301d600d2087c26f078e0eec1ea83df013e043c1a08a0c83eb00b40b38195918a13dc4cb8a3f119e096204cc8bf013e298c016832904de33ac03b888d11860e0c3c68715149e18dc5908089034e1bfc462832516c6282c1e68c4f199a235461d8b2915d2056c103822d008a113c4fc87ab087e041c2238c31025e265c4978ad5007e252433a865b032a0d3c1a583af119e02741518563070208e41468579111a1c5441a87e3015626544d885ad0ca20cac41685c3051219343078609114207d404c428d98020a942b38bd1050a209416a887f08d22fd42c6801e832b0f1c194826f07760964087828d0836065204cc53d09e5007e4628b9f189e30ec4618cbd188603ac62b8467003e0a1416a889d02462f5406c8b9480ef230c1c18715064a22fc6278c3b149e18dc5908089034e1bfc5b18a0b079a2ca459b8b3f117a1a5c25e86750cb62354574804508762fd407288250d5e23140a3802d04de230c3c6809909f225ec675815b199a32f45408207013e041c0978997088e30c44a485310cbe0b4445e806d069e233c2b181830a2a06dc290851f085e12c42e4807685a3043c58e8a75188603ac290851f18ae119c258889d0b9204463828bd4821f09bc1e3830f156a0eea04cc8bd0d2e2d8c5278b21166e113c0a688f715aa01b4103815b150200b419a8ceb034e2ca459f84bd189e230c462826f028e08b404f8107168e26840978139132e111c618803f12920cec0f581f3010610bc215809913e62ad41dd834f119e158c1c0818304722ae44a8810f118a27cc468842f149e18dc5908089034e1bfc5058c3b17ea0394357802d066a0f3433a865b199a23544618cbd15d20a9c0888835180221ac1d188ef05e6310c44e82d118ae318c5ea41118b861fec2e8839c821f0c7460b83210a7a044409182d5021d0e360168adb132d0e0e01688bf06c72b6c4cb435b8b72160c4694333932a1b544dc432786860f6c1378914864b22ec5c14077870201dc28a401f997a007c462401b80362ecc454401f803e0bc45cf87de861307cc153423381ee21fa10ac5ed0771079e5908b790c1617740f38b530429088e59c83d10c1617745a984bc829b2ba40a64045949e18b40228ad480cb2c845278ba3017617fc032887f152a0c9a10aca950899072e5d18a7914ee071654a853d176106f64fe83e90e4906d659a80b1913a) (q (ReplayFast.packedGroup 6 0x293c5bc81e70bfe0b545178bae812f1c844894083805a22fc56d8996806b2fcc01a407796c6159c111892f167e011459a406b997a30ec5278637164202240d386ff0caa008c5f588f516521f0432c865b1186005c3b088bd0d2e2cdc59f802d117e0c94035812d029a25f429a890917e633ac5b188f7163a310c5628467040e056c666809f020e1eac618844700a201dc600803183e607ac04f826f117a081c0ad8cbd118a2a04219822d13f225240188083113a2ad45ea821116f622d203bc70f0be61f8c341845080d722fc1b1802c8047005c03b88c300462af403584e5064a22fc016825d118a0f1c0978579069e0eec1f2875f09fa04e427b878d0e1e0cbc04b817903b6171401e8725086606544a482c300d2043c1c088ff05ee12e454b854510f2211c3d185b8812f027c23c84fd11861e340ca8167058630c4576406b80d604ba047c681045501ae46180170ec2008c2bc8443180230ec5278637164202240d386ff064a2d8c5058b29011e2cd459f88bf005a025c4e8814d0d5a159c5748a6311aa2b54026858d18862b141e68aeb0cb632f45e883a311163334675813909ee05e4197806b1802097453188d5197a23145748433032a252402a8b9f113a2f5445a827f0a8e00fc05f85c714ee17345c788a8812f00b400b8023117e0c9403b88c3157a1c3c083809702ce065204bc09f186204e419788c3086606545398097070200fc045408f91860c9400b8077004622fc55e870f0f56041c0ad8207013e30c4097802d013e081c0ad88c308662d1c0ca8a71007e0e04045cb0102de1e1c3c2821f10ed008e45f88c5078e00b412e88c3002e1d84666832511aa30ec65e8b21149e069c594863701121bfc32a8ae9117a2cdc3e08697167e11b4011834f025a0eec6758ad5029a25f433a865b16c623dc5fa86af01ca022c0368293052a266a011ca4f0c6e2c8404481a70dfe195459487c108da2cdc59f88bd0d2e22fc46180170ec2333419288d5187632f40168ae919d604b456a814d12fa19d432d8b6311ee2fd435780e5011622f401688bf02b6005c41a844308c201b42bd8ab9117a07040e1820702b623141e3832f013e111c0118185030206c40dd408b8b1a0e8c6218ac516c622f4103815b197a2314527809f0f56041c22381eb03e6022c04f832f180222f4103815b0d2e2cdc12e8a63116a22a403689f9150210cc0ca8a79129229c4076827f03062ad40db82db0541022e5ea889d13f208b40184077917e00b456d899680d7097401b82ab0a8d01962428595107d014627d8702806b30046048064804f15e42e6811b0b8605e42b8401780ee223446183830f1a00b44628325117e09bc00b83e3025a13e44bd80350692009c28084e5006604ba01ac8c3064a22fc03b8017025a0e0c1f1888d0e2a00d4192801711860e0c03b888d0e2a22fc00d40358a0213945908a4f034e2ca45b188d515d22b54316892f17d62fcc6278c3b0c6e02241e686ff14162604575865b1802159c4128bd119d626046008c0911861e3427c897b0c9600b41378579199a30ec65e88c5025e13dc4cb848d136e197c4178833003e017c41388cf0722015449580348067121432585790f1a12344db805f034a1a2c144823b0e421ada013c64b0af2223458a812f15ca13944db401f8a02121432585790f1a0694065868b10ee1e0c544401b918a0f1c27c864b005a09bc461878d025e06540b382c307022a5c28f852f13fa0f940cf83bb069e08e200bccbd00362fac5278637164202240d386ff005a23144618325117e2d8c5058c3b079a196432d8b2911aa2ba400f8b8315aa18b449786ed00ee298c0a38b35009a2fd43578b1d01d6119c6278c4318ae05a41a4809f065209bc6758579111a0e0c38a812f09ee04e40198c0100a205e401387c5109a21840a8859b00de005c24285790b9a046c55184b100be2b7c2458172802f01ac00b8037016223fc1f280e90b8a2b7c4f784e50cda090418b4027917e01441008179005a230c192838300ee027c00d801f118a0d245c1814702d204bc27b81390066300465e8beb149e18dc5908089034e1bfc5b18a0b18760f3432c865b165223545748ad50c5a24bc3768a63166a01345fa86af163a03ac2338c4f1886315c094841d0582100c194826f19d615e4446878d0e2a009c2bc85cd023612c44ab83e5007e0b641dd854711fe022c4f9402780d600dc2a382b3004e23fc4e4806f07ca0ef42cd89b7109e275a035cccd1876230c65e88c51642293c1d28b8f172a24945ea8a4919c6237c66f8cd11982120445781e716f222a416a85ff10fd014601688c3064a0e0c03b88bf013e006c00f88c506922e0c0a38169025e13dc09c8033180232f45f58a4f0c6e2c8404481a70dfe2d8c5058c3b079a196432d8b2911aa2ba456a862d125e1bb45318b35009a2fd43578b1d01d6119c094841d0582100c204826f19d615e4446878d189e33342238c3100a2027c194826f07c20f0c11e8a3e80a307ac0f982b500a22d3c292808f1046017c08181d50f8621343af837700d60a0a047c8c50b9a2d3c292882300be074408187fb0b862ad41be803f019e2e1a028cb8f1876310c62b8a63118632f44628b2116f222bc5e981bf14923304496824280670b04242832904de22343c688350fc61a642a58179186200cc36489b903d2) (ReplayFast.packedGroup 6 0x25c0a388bc812f00b445d80970019008e1378022812f0b0404b88f3011d025e56d88be811f230c3a489930935022e65e86e31189020e139869f06050036503800c80ff07ac1844077989e2fac60088c10ba6318c63289e902ae1dcc5d884bd11c101ae60086ad13d602ea032cc570bba2e42026c09b007501160448654808700fc2e3403587c621da019c0c50bda1672018c08f0505009e27e806a803f2c9c2da400d918a003420b88be802f0b34165400d802e231400f800c804704e409d8a8a803f0d1445f401b892e1b6432389ec802f005c462800d068600b41ed8325118609bc193801b0f2a074401183e3004e1c5427c806512f6007a013c0170046192c19288bf005a09bc00683db118a0d0c00d81d1090a230c3ca8329025e04e44cb81bd10120c0c4bd80a5147a1cc41354023864a00b44628017001a0c9c00d826f07b60d0c0e888c3025e0eec0118715004e223c55e803111861c54197826f07b623141a181d1090a1e541228365054200fc0b78173019617b4272887710d21e0c45188a1034221d435d863f063100c624287950d3e1e843f186bb02e61b2434585d90d81009e5908a4f034e2ca4574802d118a005c006832715aa18b419288d500462d8c497863701121bfc5dd815500362fac5f986af117e027c1a1826f07b60eec1df83c5025e33ac1978a631876195423686590cb607444618cbd189e010c3768245132e2cd44ff804d163a310c0758c5708ce009c24288c30f2a2fac56a88d5187600b45908ae9149e1a7c50186bb105229ec36786cd03be1c1443f8bd5089a0e52013cc010542009404c807f17a622bc18e88db0642120415e82f105762e52011c02d117e265c56d401b805a231421c800c802f22f401688c5005e22fa006c02d04de0c94006801b0f8a1f0c1a788c3118a005c1f184e5135e2b941f2805f07760f1c0d28030802f0c9400688bf002e222c461870f117a056c0118c37004d008e45f802d06c5006e45f809f064a003445f802d04de231446180171116008c1f1812f0f2a1c3c096803109f225ec09d85010f4a006c019834b119e273c16180270702085420987af10921c1a018c8bf0719008e011809f117d008e45e88c3064a005c387888b001a22fc0ad8023004f1e5427c897b0f4a081c618812f14ea14c4290851f0a3a12c42e48bc513dd008e01688bf06c5003645f809f00460034426801711861c3c3ca861b004e293c31b8b210112069c37f8655064a235457488bf005a04b456a862d16522eec0aa846d19d621843e287c310b205a446283490812298c3b08ccd187632f4137832f16c624bc33a865b00620b1c1668a3e80632b6c200830d157a13944d786f709fa04f423b816f0d46300432f803f17a2159c0d68b35009a0e8c2c6892518862b1401888c5078e0a1c054810e80632fac04c88b517aa292467188df19be33446608481115e0cfc3a985990199009e45f809f117e00340118017064a00b40b488bd040e30c4096884d118a0d2420488c30e1e09bc197812f027204ec545860300a2139427e847702de1e4401f85c9133616d40d581031505003645f809f005a09bc45f802d002e008c462834902d200d445e8579027213dc2218409065e133c301830d001a0f941dd83c5077e0d2420182db073e01fc14e400d918a0c9400b8023117e00c4016834902d200d427b81390812180c09788bd0af2222c3f982470442133c19788c30f1a23141a484090eaa1d2c16f802700ee0cc428887e5013a00341c08083111622f42bc87fb0442230c3878815170e29ac563884f0089020e4868379109e063415786c280ef230c3c6870f0d3a1a44144884f03f501160bc86c2806b008c0a388c4806300b456d82c7059a28fa011c01711861d84666832511aa30ec0168b21149e069c594863701121bfc32a8ae900462fac47a80350f8633ac45f812d15aa18b45dd81550cb2196c0188077157a2d8c27289af125e13f409e847702de2fcc29a803f0d5e011404f832f040e22ca022cbf3180230245318c3b118632f44628b21149e2cd4085804d18860e8c04c8ac5116a2f5444e88db0cbe0e94240808d0bba011203bc8bf005a0d8a022cbb308e500c665e8c3b149e18dc5908089034e1bfc32a802317d623d419288d515d200d401688bf025a2b543168b291776055432c865b1186005c3b088bd0d2e2cdc0a6897d0a6a24245f9804516c610ec4af8c43158a119c103815b19d6333404f81071862111c3d5805109ca04f4600803080d713ec2724045805a22fc1b14035864a01ac5b180170af2110c45f802317d6298c46a8c3b005a2c8452781a716522ba403b8c43008a2cd40968b3f016200d203bcc3b149e18dc5908089034e1bfc32a802317d623d4192806b16c6282c32c865b1186005c3b08ae9165200b446a85790886300410b8077121233ac45f8a63199a32f44628ac508ce02cc011832500d6020c4618017005a22fc04f88c502b6081c0968c31020e04bc103809f065e09bc55e8579090a1e54445870f116600fc045816f070213241a38a3f119e000413584d10b1e0a0c1988783034215a435f805f012d02ce59a812d15aa013404c88b517aa227446d8cdb19ba120440a8813074e21fc5f3863908e502c60a686ac808b2d8c6008beb14c6293c096804515aa24bc5f9858d1812072c23440999642))) (q (ReplayFast.packedGroup 6 0xae00688c300561c54002816b117e05a40ad88dd117900ae0158a07005900ae00288bf02ca059c138815b117a00340b584d51661008e463809d10c9005e1ed83431229001601188bf000a00b409a4005808e22ec011800d012e005c4638005117a23cc0474005917e027c05880a70046003402388bb012e02a43c78821090a005c4638207015e01b461c803b005630c409780050cde280c29f8a290d6e1e0c55c87b50b9e172c12486fb0116187a058c097008e008c0068017118e13e43c788bb10421214461808f10f6145c3df85570b261a2c60e87e6814f005c4638023001a011c0538096815f22fc103878f11762084242809f025e30c422384a7152213f427d8684815320843348850814f1c8c3c788bb10421214461808f15fe01ec2ab85930eb630ba04ec98b08bd025e0118047012e22ec00688871185025e45f83631181022e3cc886e80f7230c43d8744808f22fc0964025848a0092022c329168100c627280308047011403d806d0046011c460869f0f1e22fc00b88c7011622ec3208485013220d43f186230506121c196809f0cfe1f5c584832309420c1c359857e8117179c022407b808a179c45d889b1185011e0228023117e005c463807b1176022c0238987012e267c4614047802e008c03d88bb013a231c27e8027008d02764cf88c2812f1e3c45d8641090a026431186f700da0cd410380a109fa009c45980d7050604bc01f83070cc627d409184cd1185022e45d889b1185011e02388c680f722fc09640479186036c3338508808b005c463802313a222f43c788bb0c82121404c85e51186036c26688810cda199c23d8a41135e086c0ea89f50eca0cda011c8bf0046027c103807b088d008e4618097117622f40118017118e223c2f28641008a1f0c023833d13ea136c4d74047917a005c04b88bb0116008c46089bd0af2231c3ca85e5111e03340978b59008e0a22045c8bf15b622fc4cb4023917e008c04f87ab0dfa01ec4ea4023989e2d8c5f58a4f0c6e025c39786610caa168c04e8cbd11762354242864115aa33ac0228c790046005c46388bd166a029c2f28a0b0cb2022c45f8adb132d022e4608bff115a085c5fe89bd15d218b45cc8a8f17e61bbc05786ed01d60adc55588db130226340f788c314c625fc3ca888301622a545d9811d15ea2e540458c571876310a04bc8bf025901ee04f86fd132e28fc0c98a70808b22fc0228207013e0cb409c8997088e0c0c0c98bd6808b011446089d11176190400b88c7117a179422089bd1186223444082fd133e21a40a28115135e27d40714045804622fc0178017118e22f444685e5117e230c440886904de2362011c8c5013a274200fc7830ef625e200bc017028e007a00bc045002e231404b812e802f005c011885b008a02a4461807b072502a602280230152231200fc045170622ec2428641018a005c011885310ba216c4258159013a02c4097801f02b2033a00fc9ef1176121432083491396102400f40cf9186133424f40c5918a01145c1809c808f133425b80c4804710c45c18045013a231200bc04501ca22ec320812f13ea008c0728045019e22fc0978017008e027446283491176121432088c1106a230c26687950052220460b84d9093e272c396817f13de18ac144801f06460fb45ee40e59772033e0238045117a1794072899902f22b445f18447025e033a072c0470046230402289bd117e0b045c188bb013e0cb404188c301c7121432088bd111a17943ca86eb016202ac14440cf83fa27d2066c8bd09ae189c29440cb917a17944468961133102a646184cd00d5011e0238417117d011e462804517060272011c0451186032c45d8047133e190445f8795099a02a4440802308f61e140138a05043e17a2054c0cb11860114054837f15a622ea023c045019602a446188bb1136267c050809d118a22fc10384cd0c82305c19a80e70846049c02380cf0199032e5dc80a99186011406588bb133e02a445e80cd019f009c1c340cd933e028432b40cb917e04b2062c66d07d502a60548431118902a605488c3008a03144cf88bb117e04b2062c795099a1e044d140a9858202a205dc52b05fd02ce1ea83bf077502c645e84c70c4e052a054c26f166222fa04ec7b311750266260858a812f258c45d40779426230a035c8c300520822022cb83008901461f28aba808b025c02283550c41011645d800d1186221c460849b013a22ec00688c30936026438f8887012e2d8c6668beb149e18dc590804501122b5422d86ff11ea282c32c8c3b0cb633ac5948b35167e10c465d88c11802085c111807718f230dc6278825117a1e5441084850ce61adc503814d00a215e4356806b18622fcc62180eb025e05e462b8467160604dc08880e2813322ec00688c3110e230424d809d11760034461888711822d8c61d8c0117d6293c31b8b2101122b5422d86ff1416085c5948b35167e088c45e88930ec21e5441084850ce61adc02288f50cb2196c24d88bf012e281c04f814d0af201ac621809918f21dfc028869d186204bc09d813902f22c0c267813712a60a245ae85fd15422e02052c42f1541027645f800d013e081c0118c3100a102666758909158a2aac21480e3086232ea028c8bb1042121402887e10af9025e45f8097001a22ec4618099093609cc5b640999186157c0474097940e) (q (ReplayFast.packedGroup 6 0xc0d288c300d701ac0b488be80d7051c45e857900d62d64097406b828e22f42188b83000a0f1c1a4840900521e340358099117d01ae00684cd0c8202a44e588810bca127c1bb8103066d00ae01588be807b12f42ef80608007000c0b488be8007000c461400b84ca0012001ca07058204bc03589e700ee22fc61d88c1000a002c1ea83df00fe0d3c1fe8139000607641ae819114e603a2001c8bf00ee000c61d806b13ce002c1f2807f069e0ff420388c506ea091c01e809f068100f646083e5066a001412e8507007a0a7a03fc00b075e01dc460800b07be0f544f388bf000600141fe83f7080e10bc09c809503b2064403f835c812b23041f288bf0af20cd4002825d007a151c2838201013e111a03fca7301d100f645f8579118200f40bc809f088d002e45f807711820cd4002825d118a04e4005834f0776051451f82a3021225c2005c8bf027204ec0028077118209740878335054a187466689e7023a2e0c0d2878d118a044c1af876311d20154539828507020b5400581fd03ae06445138c0707f601fc217829d14d220144a98173146614f449c400b917e23a40028077118209740878335054a2d4c08e88d5149e069c574812917062b5431680f100162d8c505846d15d6000c2bc82ad1802231438f8cbb189e27542238b35040208345c684bd0ace041404a800511820a9c20382fa812b24c402180bf0192173453b8a63172a220c04a4113917e04e400280771182097419a89e707fa0fdc20e83bb0782051451f88e914e606442238201022502564df8b930129044e506894280d704bc462887b023a1ed439d800311e622342bc8077118201ac1f283db0456091c1d787b51596201c1ed83e5005221ec0d2878d022604dc0008803066201e44e982830ebe2a1a09bc8bf027204ec19a81a511d20a0409b806902f2210c171844705de2ad2035c1a5118a000c43d80290f6a22345c188bf00ee230419a800504ba1e34152810f00d60d7c1b0835507e223a409d8a3f179601540348ba507020a141738843048e29a439682d5027a1dac3b8822b0f9e1f2c41985da80d7231445f807711820cd4002825d0776051451f8a73070201aa0a2c0051182097411e827b100504de09c878d147e23a4539806910860e04396866b17822a5c5518580823b2e0c45d410f918200dc5aa4109800a2304164825d034a250c13f873f02dd026e3c687e312e2130c24f872d0f92053203bc9bd117e0b040d288c500062e0c04c88bb0fc620d42bc878d000a1874097813b02722d6403b834f0f7225c447883b502120a8c261872d048e09a45a140778c3a333461d8ae9149e2e0c56a862d034e04a445d88d501e2002c5b18a0b08da000c4c08a63034a1f8c41a88c5129e1c7c65d8c4f000a1ca404d8a7b01ee1324382887f0efa19d4613811d164200b42a082ad066a044459c89bf08ce249408784570e5604545248bd518ae2e4409b8b350ce6108c205807714cd047644286410ac2178419b409b906a1ca42bc89ef150a28d44a987f90aba15b42c8802d0c0e1b540f0409991761f8c4a7878d10f600a435e8099054601e401683310a2228fa04acb9108ce315c4928bd5023900ae45d812c8007000c45f81348007230c001802b117a0b8445e806d084622fc10381b7012a0b2451f4095917e108c52583fb06c206144ea402b805a22f40368423117e081c0db802b0316026c04a876307f9000e0d688c5117a0694211806d03561ed443d873b00521e3445f82c1117a01b42118207036e071c595833514da0cec0018145027a254c4f78ac0835721ec45e88c1005a1f8c45f84cd0c8215840d58207095606da0d6c44f117504f60a2813d051106ae11785e8801704a400541a98896002a094c1290cf90476524811c834b00145db88be80c314cc03088550d59068630585dd16a502be4f180af0b85067e07989e3024506564f189268327230c4428abb097106365b9890a830f23043d088fc809b081c026418389fa023a0c0c2eb0b4105fe1a882c704b105ce27c898282c3230c3c684cd0e2e1d0424f8641099a178c0ae855b0c4a18020aec78d09f6152456f40ef97fe03ba0acc0050f1a1e5c3ee415789ea17ac1f94155873233344f2414f905a2564212411d822a0474472414d917627bc5d08288827b04f4461414b8a6605520a2cb11118504f6338876d122d04de21e846917ea0f72019c8c7016e00ca094c63711ce069a093cce5182104866718768823b338c3a3411599c63042088cbf50d5d043e675875c821733ac3d441058cb62092078cb991161010e0bc814f0085006e36b801a81db0d6c45d40eb81e2230a015c02b117d03a6187826080a30f6c02840e79116080a072cc050019038e27e810481b7122c53e40cf910a0266461878d117613343208561018a17843008625167a11fc5138099135d03360b088c2818b230c4428713124501de461878d0e3201dc52b40b18eb21e7c3c982d6815f048450a40a98bca189422240a79862289a04ec8bb0c822204387879513ea132c5a780050d6a0e4a04bc5c10b85023e23c899c8117172c2e7889e805722f40ad81b7030e111a002c005117e05a445f800502b6022c461802b1176267c05088c71102001445e80470dfa22fc4e78106811722fc0964047918e009c0dc403b865e027c180402b800a00ac4638169117d) (ReplayFast.packedGroup 6 0x18ca057c9971291019605780f300c90426163822904c503a60408a3e81cf22ec56a81a2819f1fac2c24065989e30ec46189bf0fee01945ca40c591f608fa057cc3b0a6a27ac61d88c3137e1fdc44b8704813722ec24185cd12ca026a04ec09d118902a65b080608137026c45d40a38b9a1d7c24585c0813b226403b409b8906307204cc3db048a0a7204ac20702ea18d409789f4811f1e8434f878b12761a0c41a86e91389022e32385ba80cf1fdc033407791861c542af86f70f7901b65628371107101ae45e864b1441002e00588c30006231c096812f0139002e00188c300da1c2c3c684cd000a05a4035825d170622ec04c800b0116023c4628409078e0d2458a8a01025e04e403b88bd0af202542b68425102a05e41bd837d0452063c4a34095917a230c25c84b70bee17ec3a1818d06620dea03bc06d00d6002c04780771189023e5c188bb0c82000c461870b0f1a13344428a5f0e6e158430d8acf097227bc2b785910c7a023c419882f08b2207c1c4812e811f230c3c680030e1622145c188bb099a12e45468641011e001412e88c3099a000c41187c912ee064a047c389025d002e036800500d609745c188bb0c82230c3c684cd001622f42bc808f118a2c5409780ae811f230c45d809900061c2c067406b825e01b4001818711822e0c45d88c30f1a20d434187a1099a19040ca808b011e01ac462408f917620d400188c30e161e344428b5d100e186c2b7809b1411022e00188c30e161e3426680e7118a03144428a5f0e6e2d742b088070c3627bc3a6856f0b2217c41d58971050626bc2b5406d800a04e409d850280cf2f540364047900e15b2005c2070f1a22ec32084cd01e6036407a819f023e05cc05084e101ae04bc09d80670eca0a042aa8bc28007281c00188c7118602a445f80e9008e003443d87b5111a023c273816b019222ec04a80050016230445088a30e2a1e342bc83c7066a097404f8787021222fc04f8003118e230c05480e9008e003443d87b5111a023c273816b019222ec04a80050016230450080a31142228c38a878d0af20f1c12e81fd186204bc4cb8179041a022c4a489b713de0c4c1f2895d00860da41b381c91261042618f8a691596043c40583bb025e233c4cb812500d2210c17a82e881d71f4c3e685b2811f002c4608adb132d011e00188c711862204075878d025a011c04788ba81d7002c4608adb132d03a600188c7111a002c46080e90006231c002800b1182097444085e511b2114a074c00d108214ec1628ada815322fc45e8095001600bc46040959186000c46388c50f6a025405489b3019222ec00188c7118a1ed4461887b0e76228445187150f1a1e0c3c381cd0ce62bfc235828914c21c0452886d0819322fc09640a9917e22f400180950152231c46287b5118621ec39d815b040e1c5404f812d186204bc07540a9825a22ea04ac8bf0016230456d899681230d3c1dd406d88ce013652488710129002e45f81351186000c463804d00161e3403688c70e2a04b4431802a80db00344408047011e02a2005c00b15b6265a026c8351186002c00188c7089e22ec08e878d0e2a032400188c71186113c45d800b023a1f8c38a878d106a0424002887b129e280402688a3114204bc04581210f6a22ec41a807902250136461800b117a056c08e8003118e1c545ad8acd11d60244026806c8193003409784cd1102127c3a0812301d1023e04780c88247053c0b94121905a1b544d5408b9176230c07c84c913a61f5439b87d901160eca03cc8c310f622ec26180790faa127c3ec8af880db081c036809f0f561262048c109000a002c00188c7089e056c08e8a010f6a20d4103806d0e2a2d6c5958a53092a024208ec99715b5044e1418575154a28d2084c10900062314461812d11760014005825d118e236408381390a061f8c0154109940e22f44618109106a081c036815b0006231409688bb118e21ec0058335000a097404f88d9168e24f43eb8c31025e265c1488a27105a04f41744109892a20d400188c7118a1ed443d812d11761cec0058091840e056c45d8005013e1eac0838c31025e265c281882d144e2dc427c809081e3182c2ff81a102e100ae463894f1565002e07888c3001600ac3c68003118e22042668715093e1d0405487e3019203a2078ca07005903a6320802b0006231c44084cd000a09940978135132e2524196809f0fc6000c46387150f1a20d400288bd02b608b4036820713f20cec3eb842f105a057409184e50a7a1f1c3c388668193230c46388810372058427240a9917604b2015c0051196265a005c0c9092a230c41a8003118e133444080e90f1a1c54005802b0bea127c3a088a10152190431187e302e6022c141856f02ae16fc09a40e9800a265c46540c9805a04d2054c8bb025902663c68182812b0454090894480ff1934275402b91121462005c8c711021c5437984530d561aa42f440039186000c0b488be800706940028003001623040bf83c7069210242188029117e01fc002800b118209740018349078e10c40d2802b00ee22f445f807d0af2223409780290f1a23c43da812d0776280456589010fa21f4c3e683b313a627ba03fc00d14aa0ddc1a984f7147e065c2528a7280ef22fc1a484090b4e0b24002817f147d00ae45f88bb0259002e00280030056002c48c402b8056)))) (q (q (ReplayFast.packedGroup 6 0x122c3c180e2812b157c141408791861cdc54b84590a7204cc16e4059810222ec461809b001e231c4108a1c801f021c45f8169001e004c3b188c30f1a026c002870b010222ec00a8001094a08f446b825f11e20cc402c8a5f0d22130c4f7874b135e14141ba88a1114629844c882c70f6a230c43d800f00261d8c3c680050212098c198896710021a42043c00b0102003c0098763117e22ec417812f00be094c0b488c30f1a026c3858015010e289c2e681fd0c8618fc1d9845902061cdc1c0819b081a1a4419888d6810f230c0a688f114bd020645f812c805b002c0164055972203c40174029858200a402a8bb7000901560148055001a000c461841502d2027c5038b831176021c0978095186225540bc8207117a15e404085cd154616cc05284b0810304bc04380291706003445d809512aa2c0c00188c30e16026c0028265013e0c140b48080814b2b7c2ab8b50812b04bc04380291706000c461870b01360014132809f060a05a40068b4f157e02064a98080810f00a45c188bb10420032040c0a510f62d72014c0e7118a0b040b4809f16ea03e408788c30ce60254460832f136a0c6c0408b7501ce231407c88210582025446089b5118619cc087809f065e0c6c10786a5005210343bf80870e7a2ea42618282810302e45c0835f010228fa014c2c1118600a40b483f906be03a204ac10f013e119446180e7118a2dd433980f90f161a7c4e18095081a02e646288210fb62ea42ae82b0812b230c0148135025e039c46282c102d2027c28d83f907f60d7c217883501f622f456e836b0d8e12d2014c0e7118a03e4410867310f600a404a80b909061ac44e98a1c817302e45ba82c1013e025407388c50ce6043c07c8821026a04bc0b481f101ee230419780fd0636173408b809d096103f643d8673065e26d418d8775046e1d2207bc70d126e169205cc0f701ce231443d80f9104203f4079862e812b00a407388c510f62dd408780f910420b0404a87b50171025641080950615043e13b80e881f7057c51f40f9978e22ea07ac9c501ea167c144805f0b6d039e1608169013e0d240ff89dd09e20804073826f010e0c4405983b081cf2f1c45d809f028e22f416081690692084c09a8add118208bc073858f09260102073c147117a04d45e388bb025e027c56e88c113f604e416081690692084c4468b750102028c5f488c3023e15e40a84095890a1a3a02ac8bf001604e409d8135099e00b456d809b117e04e409d84cf001604d40168adb0efe1e144618159065e04b445d812f001a000c002827300aa002c016832f117e027c54f88bb02d2003400280f5144e17346188179040e162425888bd007e046408d8a9707ca0e043658afb04fa1d8c03e405592a6039c44587b510f6297c5ae814d05aa01444118c0312ee1d8c550809500a9039e45f800b02d204e409d84cf026a00b456d877f11860564006800312a6039c052409b81b2026a073c12d025e03f40a68821117502964618b5d019a10345c0867b014a0fea02ac24700aa296a067c9cf01f60a02054c0c115d2235405440cb91820cd41e18a4d050902e63cd80b9118503165b289c28173231433989a8814709e413b89cf126a10cc02b8a7281132c841278089033a1bfc57488bb15aa23545b0814a813b05e4223400d8016003204dc8c300061c2c3c6800b001a03dc07c80cc812b000c461800b001a20d455d84b70d061e343f180cd0e6e201452986710d36130c2ba86c50a6d002e45f8a07001501fe0bc8207144101a608e88be80cb04540aa8126808f08a40e740458ace29fc59c403b95d2039a01cc75b0d3500c64f58c4f00c9001e1008006805f2e4c0c08b7d1721005e09681131176005c02388c5082e22ec0898017008e23142ad856d0b9201a4461826f01261794446896d11022c94097802f00be04ec09c85b3008a11f405c807e805f22ec00b802f022622342f28069026a1c944168179007e22ac01d833c802f005c45d88c3082e2b4a00bc135022601a446180cb16ea1e54137896d11762db40908039013a0b0431188810af204bc09d813901721ff404a80cb00d2230c5ba803904de2db445d809d0652005c0184095812a09bc51e8ab10189025604d805f012a0a2448980a3134e270a04ac8c3110219b410c80950255026e04d8b768197044c44685e500d2230c440826f12da21a41a78975118a117c45d81350af2024c097813b0272043c09180450f361e0c3c380b90242139408f8477130a0a2401f866d138e08641b2812b00be025612585f880ff1fbc3f482f9043500be0898047118a01a401780ca8063230c44081351176188c089857900d209bc049831b0282026c413881d00be022c051811b0062193422c85b0802f01a4197826f07b6024c00b8343025e074404d81410636230a034c12d117623040348b750582024c1968083025e230c3ca8ad3082e230c08981350af222ec5ac8835012617944468029024227144168095084a0cf401f830080d301fc049813b02720cb44cb86fd106e01a4561407f9176231c4608135022601fc41a8579111a17940978b590116230c440871506b2139c45087770f06048409189c50ada203440880ce82470c5413280ae8243230c440888d0bca189c15489d90a51047e3c5869f1209044e15488bc817304ec15184c5147e233c05c410f84de) (q (ReplayFast.packedGroup 6 0x2ba40d4844b035e23d45058659005a32f400688bd189e00c42338c5717aa019424088af16f223dc01d8a63013600d44634079917e04b2039c8bf117604b2038c8bf117604b2029c10b026d010e06c800d117a05140638054802b233c140827500b900460088015002d008e0b58114801b22fc03c88c2801315dc08e8282800b003404f88c30f160cb400188bd0256003403a8023118a029c19880a1069e001419888bf00d21e3c1078073010e23041ed826f077500162bc840d016e02d437b80bf000a000c23e88bf010a02dc05a86f705a623e452680d50f1e05e403f803f0086270c10785bd040a09442d585a913de209c0614005851622fc00581f11386083c1268073104e02f407080df01ba01c416a80e501fe273c1be80530742012c1cd8b871186024403e8381015a1fd40898005043a291c1eb89130012022c3b740bd8006003445e812b00ea02dc05a86f7014e02fc23e88bf010a02f441388bd0af204ac0bc820b00fe04240a8825100de23fc01f80430b7a172c2d585a9018627ba05ec0bd007e009c4c2409f917a04ac01180a1069e01d4206809f11760a2c06680cf8006009c13584751181033600188bd025601d42068023118a033402b8016819b000c45f89cf03e20b0c06740c390661bec07640bf917e01a2053c0c3016a02dc45f849109fe28c2038c003117e0214462828b03e2021c2578071044e02fc4e78446813f23140808a64810f000c013847480d322ec096400d81c6230a002c003082207e2001c003001a0014461400d917e01a4460812d1176000c092800d0146230c04380d9028604f43c687870f06105404f80cd159e157440d4069918201a204fc16b1176027c00680db020a22f4103812f014d047604d811c80f3026c03c40878136021a02ac09b00a904ae04d812a80ff026c03f88c68057026c01540678136019a026c09b009901de04d8077118d01ae04d806b118d008e04d802280f7026c03d40bb813602ec4634033813600ca094c09b0251049e04d8126824b026c09241238136048a090c09b0241047e04d811e828f026c4fb414581362f6a0a1c09b0461050604d8bed118d046e04d811a827b026c55641198136046209bc09b0b39045e04d81168267026c4ba411581360452089c09b022504c604d8749118d043e04d853a821b026c40b410b8136043a084c09b0219041604d81088207026c08140fd813625a207dc09b01f903e604d80fa81ef026c07c40f3813603da078c09b01e103ae04d80ea81d3026c07440e38136038a051c09b0145036604d8aae8193026c43440a18136219204cc09b014100a604d802880eb026c22f4061842e2c842998061044600c2036c0991181014603688c2807b2c844d6803d00a101c603880750531019665e88c511922334032810a81632c8403080508043008400c86150c2e05ac0e9402d820a1cd438d400f8af226da002c00d013608c445f8135005a036400788bf027604e406480050fc6140a007c0b1054628fc00780688163003445f813b0272001407980b1001a026c45f8135106a00b45568aa909be2abc051868303ba1ffc4038953096e132403487510ead03ce1418001129e04c206cc0b1000a003404d88bf026a00b441a80c9025e2aa455783390f421b64167882d0f2e2d72058c09b09be003405188bf026a1a0c064812f025a289c3218231106a2bbc12a80b10c7e18c44b58aad02d605e4552857b0db61152064c0c91175003e006826d001d02c607980d9016101660b48058821704cc04d810a81df1e2c17640cf8016033a015c0e30055001e0f88006805f00bc07741338266115a00bc8bf147d002e00b800a8267026c372407980f2231a043c087118d015602a88c682572234463407b80f6231a094ca11118d049e50d88c6824b243c46341238c8a231a090c3f5118d047e5a288c6823b0bf4463411b95fe231a08cc513118d045e28688c6822b288446341139056231a087c68d118d04362cd88c68213163c46341038f86231a07ec875118d03ee42388c681f321e446340f790ae231a078c849118d03ae2f688c681d317bc46340e38e2a231a051c7b5118d028645188c6805322844634027855222f445f8029118e009c0b580e3055222f445f80a1004e05ac0f8844702f2078c1d4812f01461de405288bb021a01041b588c104de265c0498123147e233c401805f11c5038e2c78001147e015c16140a38146231c01488be8147029445d80270286038c45f8139132e028c4c740e3862a01da013c027055222f2013c027111a231c01488be804f1e1c3c080e310ca009c46340e7916a1222028c9eb00a1038e01488be8173037452c40a5917e04b2012c8c107b6009204dc029117d024e02b82c280f31c3c0018093086e1c3c03c8002812b235445d812c810f230c43d8a5e80f304e40514059918e05ac0ad8817111a22f202ac88d0b1e117a028cb2100a9003e461870b010222ec000800501361e3400788c7111621ec3da8a5f13de01641a583c7025e0eec03c805116ba11fc0758acb0aea2f04141848b0f0629f202cc08111861c2c00788c710f6297c04d812f076e020400788c711862ab40b588bf117600040fe8059010e02845e0844711e62ada043c081117618fc461809b001e231c385887b14be2284451812f13de1e3400080870986231c46188bb012a) (ReplayFast.packedGroup 6 0x40c0028a63117e002c5908b35007604b2002c8f7000a000c45f81f10016003c45c816b072e33344618b35164228bc3dd8a0715d2112c4f88b63141611b45758c3b1802159c0168cbd003200745cf88c105aa003445e802f00a2119c02680e7004e010425d8beb1251001609b89af0516001402189ce8063000c45f800f003a01a44618b3500162c8451787bb140e2ba422589f116c6282c2368aeb187630040ce89ad097a159c0168cbd00322e7c07f88bd118215e416a8085001a07c4095871d06fa0de40b18beb10460cc456a878b041e2d8401e805108ce00c40b58105009202741c080210e86054c349403180062d8c45f800b001e28bc59a8b2115d2112c4f88a0b033a26b425e8567117a2fac56a8b61007a014401d88f70f16083c65e82d5001a04ac08681370206009c25d8ae116f2039c0268ccd0fe21fb451e800f05aa2b843c5820f145e1adc2418705051200e40184043878e011a020c003117e04ec007800b03e2096c15f8a3f139e00aa01bc167119e04ea01ac2d5001a19743a1402b80ae0122009c003010a0cb4219801b0026246a00ac8bd025600542bc8835015606ca007c003001e099418a88bf015d009600688bd025604cc0b58003004a22f445f808503e2027401588350ab22692012c8bf0269005e3c18042802b04a42498040801f281c4618015001e23044438072802b000c1968015001e23044618107117e021445e812b118a005c012878b0d3e0264014877b002210cc00d8277069608d4257803502f2192c327850b007e01bc294825709d100d600a800f1182230c03988bd006a27ec0974035917a04ac07a857902a1009645f801100c5005600788c1020e01cc00188bf117a004401b400f8006041c03988bf117a003c00a8011006d005600188bf002a059c02b82c2802b000c01a88c301b2005c07c88bf020e01cc042832f04de003c0128011117a233c00a84af009e208c60c805f025e07b414a864f0281013e001800f1186041c03988bf010a0cbc13780ef004a004414088cf04d60cc424285a4806f018c00d8027000211d4082403580e6003c012800d117a04ac5928035000622fc137800f002230640978295051e00dc0b38057058500de00188bf020e09bc4618073010a0cbc077800f004a003445e8281002a0afc11284af01060cc432789fb018900d60838073001e009445e812b001a2c940088035066200dc00188bf02ce015c161403784d60a0201ac8c300e6304c007401585020afc00a40259186221c462400f820e003c0128073117e22f4074801100ee018a012c8c3001e231400688bd025604ca007c003117e021419788c304de03bc00681f1117a04ac00788bf020e00441a5801a801f009406c86730236016c01a816b013a04bc01b810f04de04ac079895d03da003a01bc00303e2002c1b9836f033500d600688bd025604ca012c003117e041c13788c3118a005c0088085065e03bc0ff843300c6006c3c1834b046a08f4135805d09ba0cc40128003117a03a445f8085001a15e40858109022e032c037813f05d208041068c14804b000c45f8085065e230c13780ef020e01cc00d834b04d60cc44e1823d000222f40958025135e02dc075857302a2255c2e489ef147a03f4390402580060cbc0428063003600044d78003004e00041a5823d04d60a0c1988501130a270c01f80248037000c4e780930501005e00188c51186041c03988bf010a22f400d816b01d603a40978011065a10cc3fe806301261e2c0138017119e000414180cf0a02261423a8331009e00fc46089c3004b035415c401b917e041c09c80630006230c006878b004e00943c486a700a6000c45f8085020e231445e812b118604341a7807300f204bc01a826f001a01d407d80f7004e006c01b813908660174627878b004a1e24353800b16422ba40d48beb08962b541c78873035e23d45b18a0b0cb230ec59a89ad1802085c111802d065e32f404a8a6300762d8404380b100c217342e48c5708ce1c145f38bd500ca12040848137115e01bc1518b79017200543db40638006021419686fd0866018c41b89cf17c9018e422800280a7003402988bc80bb000c45e81790c9607dc02e823d019500de00188c3020e01cc097803504de0cbc45e812b021a0d3c46288bf010a01fc0bc864b03ee0afc02e84af0c9e034c01b8063050901fe001800d11861e2c01380250f121a9c03f8579117901fe08b8146804b230c0838073025e00d413788bd025604341a788c500fe2b640018107117e230c03988c500f222f4095800d00ea03ec07b810d069e04bc01a826f00fe002c5908ae903522fac2258ad5071e21cc0d788f516c6282c32c8c3b166a26b4013801b1802085c111802d065e32f404a8c4f0176298c01d8b610162018462b8467010e17342e4870517ce2f540328481115e2de447b8267011a2e3c37c8025199a019a043c8bd025e021c00188c3020e01cc0978035117a04ac006807501f603dc013801b065e0f94258803f052e0332043c5790b8901fe001832f117e021445e81790c9607dc15f805d095e193c069803700c60a1200dc11f00361b5c36c85cf012d00d600180270f1622f4095800d00ea03dc07d88c10d3e047c3ce87a70b7212142cb8b670c8e15e421a403197d62d8c59a88bf00162c8456a838f10e626b425e89eb1722))) (q (ReplayFast.packedGroup 5 0x22f4095816b0192028c462816702ca09d41a783df147e0eec1b6826a800f291c0058201000e03442e88a3f007e170c03e836d04d5002e0018001117e003420688bd025605ac06480a3118a059c0b2840f08220d3c13a80b311a2021400540138216029c07e400b800600264cb8bcc800b22fc09c813b0025000600788bf118600140008025118a008451f8043118622fc096800b026a0004004800f00d222f44c08a6301122d8c5908ad501522ba422580c1079a19d401288c5187628bc59a803b11ee0444022802d05aa02ac3828019003a2e7c65e8ccd17d6023c0c08c4f18ae019a010c8bf001e230c0008025118a00141a58a3e801322fc007800500120d5c09d40098002230c00782d5001a22fc45e812b00d2009446282e513c21bd441186c10662048c3c5820f020a008425f814902da002430c4021917e003c461800100d20094172800d0dea048c45e878b13c2208c198820f020a231434f82d50d8204ac01a874302a614a2002c003001607c40b3802a800322fc461800d117a04ac01480031186003c45f800d001607c445e812b000204cc0b581270091000600188bf0016003c07f8b35164228bc3dd8a0715d2112c4f88b63141611b457588c11802230c00681f1117a04ac65e8c3b000a01c409c800114c606744d684bd0ace00b4018800311862cd445f800b1642003c51787bb140e2ba422589f116c6282c2368aeb187630040008a63033a26b425e8567005a02140028139197a03fc45e88c10af200340f8812b0702015c0408275007623dc017805108ce008409d83c7147e233c023402180461e2c0108179013a05ac09d8a3f119e00cc001806f01ae02b40bb40338c3206243a1833104d50086001800d117e002c45e812b00422764078815080630124025819902d6059c2948037010209d438e837915aa00ec5f5833116c223dc3c5803d00a2119c011814902a61d0a014c8c5026603a441e8139027622ec009807680470b545708cbd003200745cf8c0111822fac5bc80e7009a33341ed806d06861bd43848c1906621e0c4994001800622fc002813900e200a404c800b001e03fc45e88c10af2281c19a800d0256192c085802109a6149c2c3882f0a0203f4011838100ae09d451f8001047a04bc082895700d603244f785cb04a21d9c4694023800622fc0f8800b009206640114005800622fc005800f01fe22f42bc88c3001a04ac01980050c96042c01085230a561bdc08c4005800622fc005800f117a00340f8812b000a04841a5804900ae28fa002c00316c622fc005800f145e2cd45908a0714c606744d684bd118600340f888bd00d200c445c816b00b2) (q (ReplayFast.packedGroup 3 0x111c0bc820b0402083405288bb025e230c3c58013118a103c0058011018a0cc433680150a5a0eb400489f28023000c45f8001001e0b5400280a51176004c462808503e2001c2238201041a103c00888c1000609bc197813b010a265c00d8ac906961372005c00d117a1a9c352800a8027230c3c5800d026201ec410867302fa083c00b400b8f060152003c003117a04ac0068001081a05ac03a80071182029445d802708ea032400782d5003e03f425d88c2800f0cd40978003117e22f4095800d000210340b58a0702ce059404080c90146231445d834f04ea02cc208840f0af205ec0428013000e000445f800d081a) (ReplayFast.packedGroup 1 0x82a90005000645f8001027204ec03140018006003c00e801905aa22fc042800d03e200042068005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000002000040080002000000004000800089000000020080080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000002000040080002000000004000800089000000020080080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000002000040080002000000004000800089000000020080080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 43, 53, 84, 87, 91, 107, 122, 157, 175, 186, 205, 231, 234] 0x48000002000040080002000000004000800089000000020080080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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

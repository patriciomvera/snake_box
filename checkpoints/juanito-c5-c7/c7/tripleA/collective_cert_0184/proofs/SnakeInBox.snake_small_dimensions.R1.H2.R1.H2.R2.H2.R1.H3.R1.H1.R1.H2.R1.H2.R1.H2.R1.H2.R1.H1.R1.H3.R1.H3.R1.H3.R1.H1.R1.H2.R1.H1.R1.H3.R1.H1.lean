import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xcd593242)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x124e42482)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12d8aa)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x1508f0)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xe05b9370)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13f6774ec)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10c611266)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1a626c49883) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xd7da834e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12fe584ae)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1308b0)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x15226444885) (leaf 0x18ff182b0)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xecdd23a2)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x108a0f) (leaf 0x148860)) (leaf 0x2023f47c8c1))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x116e2626c)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1b22644b819) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 33 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 13 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 40 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 11 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 17 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x123816)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12a64d498)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xfb5ef3dc)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1548f8)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xe65c5250)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x14585a)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x111e1c268)) (leaf 0x1c23646a899)) (.fork (leaf 0x13a25442815) (leaf 0x11c808))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xdc5b124a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x134e624c2)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x10760740c)) (leaf 0x1e2384688cd)) (.fork (leaf 0x19a2b446885) (leaf 0x2023fc708df)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xf1ddc256)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14c868)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x11de34466)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x13a2544681d) (leaf 0xc6585308))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 34 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 37 7 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 31 3 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0xd0d9a244)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x128649490)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xf8dea25a)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1528f4)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xe35bf24e)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x145683286)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10e615266)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13a2644a885) (leaf 0xb7567236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xd9dac356)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13e8cc)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1318b2)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x63e)) (leaf 0x15a29446885)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x12b8a6)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x14a864)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x11a62d26e)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1762744d81b) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 20 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 42 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 11 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(finish h)⟩,(cycle h [66, 70, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xd55a3344)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12d653278)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x12f8ae)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x1887092ac)) (leaf 0xda19426845)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xe9dcc252)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x150e9a28c)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0x11462126a)) (leaf 0x1f236464859)) (.fork (leaf 0x16e25c49817) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xde5b524c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x1408d0)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x109e0c416)) (leaf 0x1b635c69853)) (.fork (leaf 0x1a22c44888f) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xf45e13c0)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x14e8ec)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x121e3c272)) (leaf 0x1d2394718c5)) (.fork (leaf 0x17e27c4b88f) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 10 5 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 35 6 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 13 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xcf597242)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x126e46274)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xf7de825a)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x151872)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x12789e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x14267d284)) (leaf 0x1141fb))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10d613266)) (leaf 0x1be35c69897)) (.fork (leaf 0x16a2644a893) (leaf 0xb65652c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xd8daa352)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x130e5a4b2)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x102dfe260)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x15226448889) (leaf 0x2b9)) (leaf 0xf21d434865)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xee5d5254)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x157ea8290)) (leaf 0x2023e4708c1))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x118e2a26c)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1762744d893) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 20 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 41 6 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 11 5 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 23 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(start h 4 (by decide))⟩,(cycle h [50, 52, 58, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0xd45a1340)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12c651278)) (leaf 0x1e234458871))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xfc5f13e0)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1558fa)) (leaf 0xe21a418829)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x129822)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14d69328a)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0x11361f26a)) (leaf 0x1c236464859)) (.fork (leaf 0x16e27c4c897) (leaf 0xbbd70238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xdd5b324a)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x13766727e)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x108e0a412)) (leaf 0x1e238468851)) (.fork (leaf 0x15e27c4780f) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xf35df258)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x14d86a)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x11fe38270)) (leaf 0x1d639471863)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(prev h 10 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 35 4 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 21 6 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [20, 24, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 44 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 12 7 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 38 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 25 3 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 19 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xd259d244)) (leaf 0x15229442825)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12964b494)) (leaf 0x1f23a454869))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xfa5ed25c)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x1538f6)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1288a0)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x1448d8)) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x10fe18268)) (leaf 0x1b235c64899)) (.fork (leaf 0x1aa2644a885) (leaf 0xb8d6a2d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xdb5af24a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x133e604be)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x105e04262)) (leaf 0x1de37c6788f)) (.fork (leaf 0x15a2744888d) (leaf 0x1fe3dc5f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xf0dda256)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x14b866)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x11c63126e)) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xc458123c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 9 6 (by decide))⟩,(up h 82 [84, 66, 18] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 34 5 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 21 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 37 5 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xd65a5348)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13d84a)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xff5f725e)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x18c7112ae)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12a824)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x153ea028e)) (leaf 0x2023fc7c8e1))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xdf5b736c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xda19431825) (leaf 0x13be70280)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x10ae0e41a)) (leaf 0x1ea354698c5)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xf55e33c4)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x14f8ee)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0xba1442684b) (leaf 0x13a844)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1c629c528a3) (leaf 0xcbd90240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(prev h 19 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xce595242)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x125e44274)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xf75e725a)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x173ee02a0)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xe0dba372)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x1428d4)) (leaf 0x10f1fb))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10ce12266)) (leaf 0x1be35c698c7)) (.fork (leaf 0x13a2644a893) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0xd85a9350)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1306594b0)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x101dfc260)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x2b5)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xeddd4254)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x156ea6290)) (leaf 0x2023f4788c1))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x117e2826c)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 8 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 13 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 41 1 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(prev h 11 4 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 23 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(start h 2 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xd3da0246)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x13c8c8)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xfbdf03de)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x181efc2a8)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xe75c7250)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x14c69128a)) (leaf 0x1fe3ec6f87f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1358ba)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1aa2d44a885) (leaf 0xbad6e238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xdcdb224a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13f8ce)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x108609264)) (leaf 0x1c234464891)) (.fork (leaf 0x19a2b44e88d) (leaf 0x2023fc7e8fb)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xf25dd3b8)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x1656c3298)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11ee36270)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 10 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [125, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 25 2 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 31 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xd1d9c244)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xe214426849) (leaf 0x128e4a492)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xf95eb3d4)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x17aeee2a4)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xe45c124e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x146685286)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x134838)) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2744c895) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x12589a)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13365f4bc)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x105603262)) (leaf 0x1be3446788f)) (.fork (leaf 0x15626c4788b) (leaf 0x1622b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xf05d9256)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x15e6b5294)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0xa212423845) (leaf 0x11b62f26e)) (leaf 0x116a2b)) (.fork (leaf 0x17627c4d81b) (leaf 0xc3d8023c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 20 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 42 7 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 37 4 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 40] (by decide)),(inc h 30 5 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xd5da4346)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x12de54278)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xfe5f525e)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x15787e)) (leaf 0xe21a428849)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xeadce252)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x1478de)) (leaf 0x2023fc7e8e1))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x114e2226a)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ae2dc4b887) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xdedb636a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x13ae6e280)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x10a60d418)) (leaf 0x1b634c49853)) (.fork (leaf 0x1a626c4a893) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xf4de23c2)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x16ced229c)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x122e3e272)) (leaf 0x1ea394718a5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 35 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [36, 40, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 16 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 13 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x122894)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13b8c6)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xf85e925a)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x1776e72a2)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xe25bd24e)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x143856)) (leaf 0x2023f47d8f5))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x10de14266)) (leaf 0x1ee35c69897)) (.fork (leaf 0x16a2744a893) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xd95ab354)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x13165b4b4)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x103e00260)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x2bd)) (leaf 0x19231444885)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xeedd63aa)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x15aeae55a)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x1378be)) (leaf 0x1c237c6785f)) (.fork (leaf 0x1762744d88b) (leaf 0xc1d7c23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 20 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 11 6 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 36 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 23 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(start h 6 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xd4da2342)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x12ce52278)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xfcdf23e2)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x18a25446885) (leaf 0x1857032aa)) (leaf 0x820fc1e83b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xe8dca252)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x14fe9828c)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x113e2026a)) (leaf 0x1f23846c859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xbc571238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x12681c)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x10815f) (leaf 0x13866927e)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10960b414)) (leaf 0x1b635469853)) (.fork (leaf 0x1622444788d) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xf3de03be)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x168eca29a)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x120e3a272)) (leaf 0x1ce38c51863)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(prev h 10 4 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 66 [70, 74, 98] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [29, 30, 31, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 16 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 45 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 38 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 19 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 52 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 32 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xd2d9e244)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x129e4c496)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xfadee3da)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x17e6f52a6)) (leaf 0x16e25c1b817)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0xe5dc4250)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x14968b288)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x110e1a268)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2744a885) (leaf 0xb9d6c2d6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xdbdb024a)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1346614c0)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x106e06262)) (leaf 0x1e2384688cf)) (.fork (leaf 0x15a27446885) (leaf 0x1c2364688c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xf15db256)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x161ebc296)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11d633270)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x11519b) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 9 7 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 21 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 31 2 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xd75a7248)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12f65727a)) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1005f925e)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x15226444887) (leaf 0x158880)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xec5d1254)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1546a128e)) (leaf 0x2023fc708c1))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1368bc)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x13225c4a819) (leaf 0xbed7623a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xdfdb836e)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13e6754e8)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1a625c49883) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xf5de43c6)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x1706d929e)) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0x124641274)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1c629451883) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 11 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 36 3 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 22 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 17 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 13 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 19 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 33 2 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xcdd94242)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x125643274)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf6de625a)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1736df2a0)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xe0dba24c)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x142854)) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10c611420)) (leaf 0x1b235c69897)) (.fork (leaf 0x1a62cc4d893) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0xd85a9248)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf216424819) (leaf 0x13065927a)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1015fb260)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x19226444885) (leaf 0x2b3)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xed5d3254)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x1488e0)) (leaf 0x2023f4788e1))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x11762726c)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13225444819) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 20 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 13 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 26 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 23 2 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(start h 1 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x123896)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x13c848)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xfbdf025c)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1816fb2a8)) (leaf 0x820f41081d)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xe6dc6250)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1458da)) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13583a)) (leaf 0x1b235464899)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11c888))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xdc5b1360)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x13f84e)) (leaf 0x2023e474879))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1328b4)) (leaf 0x1e2384688c9)) (.fork (leaf 0x15a2344280d) (leaf 0x2023f47c8f5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xf1ddc3b6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x14c8e8)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11e635270)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xc6d8630a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [14, 16, 30, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 124 [128, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 18 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 31 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0xd159b244)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xe214427849) (leaf 0x128e4a276)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xf8dea3d2)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x17a6ed2a4)) (leaf 0x3205c0a813)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xe3dc024e)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x145e84286)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10e615428)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x16a2744c895) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x12581a)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13365f27c)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x104e02262)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x15623c4688b) (leaf 0x1d232454889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xefdd8256)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x14a8e4)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x11ae2e26e)) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1b62744d81b) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 20 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 42 6 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 37 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 24 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 18 2 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xd5da4246)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12d6534a4)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xfddf425e)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x188f0a2ac)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xea5cd252)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x14785e)) (leaf 0x2023fc7e8f9))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0x114621440)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x16e27c4b817) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xdedb624c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13a66d280)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x10a60d264)) (leaf 0x1ae34c49853)) (.fork (leaf 0x1a625c4a893) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xf4de2258)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x16c6d129c)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12263d272)) (leaf 0x1ea394718c5)) (.fork (leaf 0x1be27c4b88f) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 35 6 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(inc h 22 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 53 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x122814)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13b846)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xf7de83ce)) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x176ee62a2)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xe1dbc24e)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x142e7e284)) (leaf 0x1161fb))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x10d613424)) (leaf 0x1ae34c63897)) (.fork (leaf 0x13a25449885) (leaf 0xb6d662ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0xd95ab248)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x13165b27a)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1035ff260)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x2bb)) (leaf 0x15229444885)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xee5d53a8)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1e21c437869) (leaf 0x157ea854e)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x13783e)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x13a26c4981b) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 20 4 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 14 2 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 41 7 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 11 6 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 23 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(start h 5 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 17 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 52, 120] (by decide)),(prev h 47 7 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xd4da2246)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12c6514a0)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xfcdf225c)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x12a23444885) (leaf 0x184f022aa)) (leaf 0x7a0ec1a833)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1298a2)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1468dc)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x11361f43c)) (leaf 0x1f23846c899)) (.fork (leaf 0x16e2644b887) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xdd5b3364)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x137e6827e)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x10960b264)) (leaf 0x1ae35469853)) (.fork (leaf 0x12223c46889) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14d8ea)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x139842)) (leaf 0x1d639c71863)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 35 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 21 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 28 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 38 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xd259d338)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x129e4c276)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xfadee25c)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x17def42a6)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xe55c3250)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x148e8a288)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x110619268)) (leaf 0x1f23646b899)) (.fork (leaf 0x1aa2d44c895) (leaf 0xb956b2d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xdb5af35c)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13466127c)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x106605262)) (leaf 0x1c2344678c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x1fe3ec5f8bb)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xf0dda3b2)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x14b8e6)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1388c0)) (leaf 0x2023846f8d1)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 34 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 15 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 43 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 12 3 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 37 6 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 18 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x124898)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x13d8ca)) (leaf 0x3e83e07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xffdf825e)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x15222443885) (leaf 0x18c711620)) (leaf 0xe21b42884d)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x12a8a4)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x153ea053e)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x115623444)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13225c4a889) (leaf 0xbe57523a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xdfdb824c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xea19431825) (leaf 0x13be704de)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x133836)) (leaf 0x1ea35469895)) (.fork (leaf 0x1a626c4b893) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xf5de4258)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x16fed829e)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0x13a8c4)) (leaf 0x1d239c718a7)) (.fork (leaf 0x1c62ac528a3) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [38, 40, 54, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xced96242)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x126645274)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0xf75e73cc)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x173ee05be)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x12781e)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x141e7c284)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x10ce12422)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x13225449885) (leaf 0xb5d642c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xd8daa248)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x130e5a27a)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1025fd260)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x15222442809) (leaf 0x2b7)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xeddd43a6)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e21c43786d) (leaf 0x1576a7290)) (leaf 0x2023f4708c1))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x11862926c)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x17627c4e89b) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 41 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 23 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(start h 3 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 17 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 54, 120] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xd45a1246)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12be50278)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xfc5f125c)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x15587a)) (leaf 0x15229c14827)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xe7dc8250)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x14ce9228a)) (leaf 0x1fe3dc6f87f))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x112e1e26a)) (leaf 0x1c236464899)) (.fork (leaf 0x16e2644b893) (leaf 0xbb56f238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xdcdb2362)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x136e6627e)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x108e0a264)) (leaf 0x1c234464851)) (.fork (leaf 0x15a2744680d) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x12c828)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x165ec4298)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11f637270)) (leaf 0x1ce39471863)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 35 3 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 21 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [123, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 28 2 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 38 4 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xd1d9c336)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe214426811) (leaf 0x12964b276)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x12e82c)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x153876)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x128820)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x144858)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10f617268)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16a2644a885) (leaf 0xb85692d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xdadae24a)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x133e6027c)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x105603404)) (leaf 0x1be33c6388f)) (.fork (leaf 0x15a2744688b) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xf05d93b0)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x15eeb6294)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x11be3026e)) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x17626c4581b) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 27 2 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 12 2 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 37 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 24 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 18 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xd65a5246)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12de544a6)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xfedf625e)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1578fe)) (leaf 0xf21a42c849)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xeb5cf252)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x15369f28e)) (leaf 0x2023fc7e8c1))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x114e22442)) (leaf 0x1f636c6989b)) (.fork (leaf 0x16e25c43817) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13b66f280)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x10ae0e264)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1a625449883) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xf55e3258)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x14f86e)) (leaf 0x3205404805))) (.fork (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x12363f272)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 10 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 35 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 32 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xd0599244)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x128649276)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xf85e93d0)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x152874)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xe2dbe24e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x1438d6)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10de14426)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16a25449885) (leaf 0x11b886))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xd9dac248)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x13e84c)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x131832)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x2bf)) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12b826)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x15b6af55c)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x119e2c26e)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xc257d23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 9 2 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 20 5 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 26 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 11 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(start h 7 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 30 2 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0xd55a3246)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12ce524a2)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12f82e)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x15687c)) (leaf 0xfe1ec1f83b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xe95cb252)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x15069928c)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x820f418821) (leaf 0x113e2043e)) (leaf 0x1c23644c859)) (.fork (leaf 0x16e2644b817) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x12689c)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x140850)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x109e0c264)) (leaf 0x1aa34c49853)) (.fork (leaf 0x1a224447889) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xf45e1258)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1696cb29a)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12163b272)) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1be27c4d88f) (leaf 0xc958b240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 10 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [29, 31, 61, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 16] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 52 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xd2d9e33a)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x107151) (leaf 0x12a64d276)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xfb5ef25c)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x154878)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xe5dc4386)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x149e8c288)) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x11161b268)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1aa2744a885) (leaf 0xba56d2d8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xdbdb035e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x134e6227c)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x107607262)) (leaf 0x1c2344668c9)) (.fork (leaf 0x19a27446885) (leaf 0x1f23a46c8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xf15db3b4)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1626bd296)) (leaf 0x70060))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x11de34270)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x13a26c4a88d) (leaf 0xc5d84306))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 34 7 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(prev h 15 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 37 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 18 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 47 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 31 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xd7da8248)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xb215424819) (leaf 0x12fe5827a)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x130830)) (leaf 0x1d2344648c5)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x158900)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xecdd2254)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x1546a1540)) (leaf 0x2023f47c8e1))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x11662526c)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13225c44819) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xe05b924c)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13ee764ea)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10be10266)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1a62cc4b893) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x12d82a)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x1706d95b0)) (leaf 0x6a0940a805))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x124e42274)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c62ac538a3) (leaf 0xccd92242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 29 2 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 26 2 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 33 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18cc0aa4cbf8cea1a4a65ec2b1056a319a65dc06b02a932e65318c7514c931ce4978c7312612d564a7812b12a1329e6518867194e2d52659c08f01221b4463183b918f63192651cc9f194632ca653cca3194e20d264fccb7193e204a651cc9f1946205a65bc80b101a32d603786cf074201d43664cb39062211c4248c991055327e64f8b571005327e64f8c6f0fe5327e64d8c9f0fc5326e6588c9b0fa132c63e487cb195f32bc1b386ce995f01241b186cc995332b465488b6995b22a463c88aa995332a444c88a6995332946548894994b221c6388888995332a46518ca711062214436886f194a205441a8b5510ca32ae429872110a92d565aa884a994b21bc436880b0e322032653cca3194e206a651cca316ae2012651cca318de1fd2651cc9f19461f92654cc9b1951327e64d8c9f0fa5326e64d8c6d0f7d326e64d8ca1192e1ea43d587a10f461e4c3bf87790df61dea654cca9193e328c6538b5718de21ac5aa884b10d2215442987d30fca1fd4402881b106a205440b880b101a200c3f987e30fa21f243e580c907be1b3a5aacca7193631b464f8ca318de2d5c64c8b55193a20643d488330f7e21343e9882f0fca20543fa8804994f329c5ab8806994f329c63787f6994f328c65387e69947327c65187d6993f327c63687c0993f326c64f87ae9937328464d879499431e34635878e993b327441d4ca999522d5c6378ca7194631b464f884f10a220ec64c883316aa206440387f70fce1f5c3e087ad193b1e8438287a296ab20ec40587171019326641d88210e36208a654cca91946329c5ab8c6f18da326c41b88391042208c64c87c10fae1f9c3fb88071032206c40588050fea1f943e987bf16aa1e543d480930f412d563c68b550f1d326664f8c9b0f5a1ebc3d1879517a61e3a654cca916ae31bc6538ca318da327c64d8c97103a207c40588070fee1f9c3ea87d70f921f043d687af0f421e5c00e87790efd328e6368ca30f8531b63db8c6d0f7132a65ab8ca910112d5e3fd8c770ff932a66378ca90ff131be3f58c6f0fd932a66538ca90fd1329e6538ca30fb21f6c3e487c30f6e2d5c3dc4ca99952329c3ee4ca9995232643e34ca9995232743da4ca9995232843cf4ca9995232943c54ca9969e2d343bb4ca79932328c3e24c99993a32643d94c9d994232743ce4ca1994a32843c44ca5969a2d2c3ba4ca39932327c3d84c99993a32643cd4c9d994232743c34ca196962d243b94c9f9932326c3cc4c99993a32643c24c9d96922d1c3b84c9b9932325c3c14c99968e2d143b74c97968a2d0c3b64c9399262c3264acb0b19271b845844c87990e27da648cc8713e9323e64389f2991b321c4f84c8b990e27ba644c9ed190f1b5c4f54c8580121d1c0054c8380121d140054c8180121d0c0054c7f800a1d040034c7d800a1cfc0034c7b800a1cf40034c7980121c940054c77800a1c540034c7580021c440014c7380021c3c0014c7180021c340014c6f80021c2c0014c6d80021c1c0014c6b80021c040014c698dc61b643794c678dc21b5c3784c658db21b8c3774c638dae1b843764c618c3e002a62fc61d0015317630d800a98b717fc0054c598bfa002a62bc5fb001531562fc800a98a717d40054c518be6002a627c5f1001531362f7800a9897002c2f680089893002c2f58008988f002c2f48008988b002c2f38008988716dc0034c418b6a001a61fc5b3000d30f62c680069877162c0034c398b12001a61bc587000d30d62c280069867160c0034c318b02001a617c57f000d30b62bd8006985715e40034c298aee001a613c0070aea0012612c0070ae60012611c0070ae20012610c0070ade001260fc0070ada001260ec0070ad6001260dc559000530662ab8002982f15540014c15890a000a609c483000530462408002981f11fc0014c0d88fa000a605c40300153026200800a980f0ffc0054c0587fa002a601c3fb001530061fc800a97ff0fd40014bfd87e6000a5fdc3f100052fe61f7800297ef0e0c0034bf58702001a5f9c37f000d2fc61be800697df0dec0034bed86f2001a5f5c377000d2fa61ba800697cf0dcc0034be586e2000a5f1c36f00052f861b6800297bf0dac0014bdd80060da40004bdb86aa000a5ecc35300052f5e1a8800297ab0ce40014bd3866e000a5e8c2a700112f3e1528008979b0a8c0044bcb854200225e4c29f00112f1e1428008978b0a0c0044bc3850200225e0c27f00112efe13d8008977b09e40044bbb84ee00225dcc00904ea002a5dbc00904e6002a5dac00904e2002a5d9c00904de002a5d8c25b00092ebe12c8004975b095c0024bab84aa00125d4c25300092e9e1288004974b093c0024ba3849a00125d0c24b00092e7e11b8004973b08d40024b9b846600125ccc23100092e5e1178004972b08b40024b93845600125c8c22900092e3e1138004971b00141128006971700141118006971300141108006970f08440004b85841e00025c1c20d00012e06105800096ff04540004b7d81da00225bdc0eb00112de6074800896ef039c0044b7581ca00225b9c0e300112dc6070800896df037c0044b6d80ba00125b5c05b00092da602c800496cf015c0024b6580aa00125b1c05300092d86028800496bf013c0024b5d809a00125adc0010096000a5acc04100012d5e01f800096ab00ac0004b538052) (q (ReplayFast.packedGroup 6 0x552737cc671b020a2c16c4e6d824e0542735cd811a4139a669986431a39399e4fc851f13f539965058a0d0a7a14c43754e63810a021c3744e61881a112272fc40d1a5d397626486d09cb731fc6324e59962e0bb458c4e57966e2ce272ac2eb0615394e58b8d33163139460c186d29c9f2dac6314e4d919e10ac4684e4b884e1baa724c29905361b9430b86da9c8f0cc43664e438dce37ec7214d1583b61be468a4e4598da32c2721c6af0dcd39064fc852713f538fe5058a0d039e07443744e3d823e056271dc6cf1bb2033403d8e209c730e9c1d68c649c6f1ac43734e358dce1aac3ac86b09c671aac3734e319bb2385603c86cc9c33386470a4e2f8ac61772716c6dd04061bf41044e2b89e613ec369811f0da138a626586d09beb37d404680ac9c4f1b7c2ad85cb0bbd389603181549c470d3430a84489a5f0a5469786da9c4302e405f8c629c3f1b942d58d330cd53876369817f16d6060a701c1030202319a6facdf501561c4c7014e1b823e055a70cc1a509ea1b4a70bc1a1034e1b5470ac4fd0da1384e04080610165384629685351b99383e2cc85a318c938360628d7918c530be36f85df185e1772705c2070e62080a704c6cd066a1d341994dfb9bf619543684e078216319a702c3eb0d9d380e0398c629c0319dc18a86e69bff080436e4b5f96be1be46694dfd8cda1b926fdcd3305e61b925afc6cd16be2da40104df981a61b3a6f4cb8f1bd137de33286e49beb02b437b80b09be705ac3684df186121d241824def860a1b926f6c40d08e137ae0c086d29bd31b740e481fe9bcf0d042244de58922145a6f1c1c103fd3786373819905d634726efc59d0b2231926eec6cf07d21d3c1f34ddb8dbe158c2ee4dd981961b3a6ebc06d00be318a6eacd4b0155374e0cc818f03361b9c36986750d5d37460ec86da9b9f177436f4dcd878e0f343754dcb832a06f26e4c6cf1afa31941e483e89a8f10846a34dc797f2170c3754dc586ae0d643754dc386ca11c26e0c5630ace0b5a6dfc6d50d9612442884dbd8dbe17743b085e29b7706540dd4db98c4a188c6344db7842a0b5a6a7c1191a9d36d636886d30932352423084e69b6706840ca8d7f09321b4a6a4c6d11a92132a6d8c6e50c621afc3324daf8b6236b612386da9b5705a43684ccf8dca1ae46674da9884a121c2274da78d9a1bf46d2c0230d99368e1f186ce9b2f365c5484d959b2a2b726d0cd971525367e6cb8a949b3b365456f4d9b8d9e36661e783e69b2f2a3463e8a8e9b2b2b646418ada9abf11846af4d9383321b440cc819503421b4c24c84c89acf359c5524d919ace2a9a6c7cd671551363657b82bb15f1362e27684f309ea1b4437382eb02d1362637286c10cca361e3188633029d361636783e307ce30b45f48c649b07320413e4d8185660abc6334d7f89ca1b4a6bec38d074631926bdc16f0da12f36373831f179a0acc6334d7987a2031c3694d738c2a18646b986da9aef0b7c39482da9aeb1b5436485109ae708540ef86da9ae3157c2ee4d6f8db6077439a81e09adb08fc11d8c629ad710ac08486d09ad3047c0ac4d67954231fc5514bcd863e2f341914d658cd61b926b1c5c918c9358635686e69abf11646344d1b808a010c3744d59832a063c0cb8d591a352f165e28c669abb0d7c2a94d4b806a0d1c3664d418b2635026acc6df0dce1acc31886d10c863564306866e9ab31b9c31886d10c86164c6a0849d0992105c6ac4d1b832e063c0ca86e70d6618c436886431a36352c338869a9a371b9c36886431a361acc3188d5d18d219c434c4d5d8dce1acc31886d10c8619bc2148d5d0996127436f8d418dce1acc2cf8d409abb1b9c3688c33185e131462c86a89ab70b7439d82d89ab32f9c25a4d57987235565f38c649aa71b4426584c5093a354661c8c649a9f0474206844e9a9b16f46324d4b9a3618146344d499a36351e2148c689a8b01ac3674d43876213226a0cc650b7a34fe33986ac9a7b18143068c689a77063c0d28cd49a73116c2328c689a6f06e439681b69a6b159c36f4d338c9a191436882f70dcd34c6035814e9a5f0a5c14c834d089134b61b286dc9a57106c2048c689a5301c40554d278822101c6344d258da619ec1ec84e49a4716b42d585a5015600ec36d4d21864a1b9a68fcc8318cd347619186e69a371b44210849b0995346628886d49a2f144436a4d1583c61b6a689c6d5023206f2688cb4116a132e665c8a6c9a1f32e45354d0d997229a2685ccb914cd31ce639893c9a1331cc49d4d0798e624e2682cc73126d340e63989349a0331cc4994ca999522332656ccad116933fe65688b299fb32b44584cfb995a22ba67cccad11593296652889299ef32944484cf5994a223a679cca5111933c6652888a994f329c4404cef994e21fa651cca310c533b66518860993f327c4164ceb993e20aa65bccb7102133a665b880e96af2d5c4004ce796ae1ffa637cc6f0fe1339663787ee9937326c3f04cb199621f3a671ccb10f9931b663687bc99c331b43dd4ca199421e4a66fcca10f21325e64b878099bb325c3bf4cdb96861daa66cc6e30d05335e371863a99ab145436a4cd3804e1b32668c16d0da1333e3218666999b1b540c681ba99971b4c1e7867b09c1332636c86cd0dba07342944cc7884610bc6344cc58db615842b486dd198707040ec4cc18c62) (ReplayFast.packedGroup 6 0x365648e8ce599ca240a6cec90719cb33944744e7991da339667288d29daf235c672cce5117933ee67288c099ff228c67f4cfd914233f273bce7719f533e644e8cfa99cb339467c4e7799ca227a67bc87d19ed3b5643d8cf699eb21e467a4cf390ee33d272cce5919e533c64398cf299cb33946784e5990ea33966728856993b339442d4c9f993e3272675cceb19393396672883c9d9b2104672cce5104939166728828994332847224d11967a3442729cb3f1a21337e3b38cde9d971da466f4c9399263b2a64acc951ca5324e6498ecc992b325472c4ed99db23b5273dce7b1ced3b6676c8ed69cf739ec73c4ed99db2367273dce7b1b293b665678ed89cf72b3473d4edf9dbe3b6a770cee11db939f673e8ef69dbf3b7c6c74ee19dc2364273ece7d1acd3b7e76f8a9e9dc33b8454e4e7d9cfa2a6a76fcedf1b3d3b867708da09cfb39f46cb4edf95023b7a770ca7f1dc139f653e8e7c991327746444ee79dce3b42774cee91dc53bae7758ee49dff3bfc77d4f019e0239fa77ccef9134e3bf2781c97f1e0531ce6398ed29a1334247794d079a0e3bd2682cd051e11340e6818f0a9d033a0448c8d0099f3226c67c4cf190e233c264dcc9b196d33966728ce89937326c5ab4ce599ca339a64dcc9b18dd339667287df19c61e946704cdf99be336c3be4e759c0239d27d2ceb30db53e8e12086d11e3a08f4631812305fa37ca7d0cb3b167a344278fc34d1e3d38c61b28e309d47061c7514eb1869a3ac26f6c11d1bd93e7e28886d4998b158c6624f9d86061b92705ce0b0db937c66f886e49b4f369c6694f9b990a0aa27ccc1850da53e5e0bf86d29f2b05ec3694f93863e1b9a7c8c4e90da53e3e28986d498e331c41fb4f8d89c21b4a7c5c4e30da53e2610286dc9f0f0c0c3724f858d521b9a7c1c3e90d9d3e0601086cc9eff13143684f7d8cce1b927bdc4e70da53de626186d09eef13343684f7589961b427b9c4c70da13dc61f286ce9edf178c36f4f6d8bbe1b7a7b5c5e50dbd3da62f086de9ecf31fc2dc4f6598f21012659c08319653d8e63e858e9ec3152436d4f5f86421b9a7aec17d0da53d6e19386e69eb3153436d4f57990217da7aac1b90da93d4e0de86d49ea30c343724f4f860e1b927a6c30b0dc93d2e33486e49e9306dc36a4f4783761b527a2c3e70d9d3d0e1f186ce9e83033c3674f3f81a21b3a79ec2030db93cee2ee86de9e7300943664f37803e1b3279ac54b0db53cce2a386da9e63151436d4c5998ba3162797c3e90d9d3cb609284a70da130263698c071812139a5ddcbbb18cd3cae36f86930d421792794c5530db93c9e0388f25806602aa791c5630c55337636e820103fe085c66e4f218c1e181c6344f1f9a960d1470986cc9e3b02040468c629e3731ec2be4f198db6090c661c2150066330a78bc18f03321b4c33a86e697532e845d48e2c9e2b1b9437382eb1a420b241854f13831e06643698cbf0dcd3c4637282eb1d69316662c8e9c9bf7351c2274d339a6637ea787c6330d7e1a3a786c6c30d1d328665087a69d033a044a14f0b9d022512784ce81128d3c1e4ca89989e0b26544cd4f03932a265a780c9bd13813bfe4de89c29dfb26f44df4e7f9cfe274277dce7f13a53be673f89ce9cfb39f45434ef795562ab273dce7b15a939e673c8ae49cef39dc5764e599cb22c4a729ce53163539ce7398b2a9deb3a044a44ef39d02252a778c99513393bbe4ca899e9ddb26544d04eeb937a2712774c9bd138d3b9e4de89c89dcb39fc4ea4ee39cfe275a770ce7d15113b7e73e8a8a9dbb2aac5574edb95562ac276cce7b15ad3b5e73c8ae69dab39dc5774ed39d022532768ce7f13b13b3e7398b2c995b32b44644ecd9cb22c52765ce5316393b2665688ca995332a44724ec78922124c16b4ec588ce11746344ec381de03dc6334ec1973e2e540584d3385da34cc3724ebf8dca16ac3354ebd857a0afc6334ebb9c42060275cceb30ebe39247574e958dbe1d746ef86df0d6a3a5275bc07b02a93ad618486e49d6716a436f4eb1868a0d3c366806901553abe18186e49c631b3c65783611c613aa665a8ea89d5b0d2419e86ea9d57190c3734ea9895e03fc0a74ea798b231a2752c07718c53a8e0c781bc9d43184430c82d69cdb03cc7364e9f889211443028e9d980e31a274dc65d08913a666a384509d2f0f3c6bf4e958b7a177a749cbef17e635fa748c40f06ba11c2747c0db00d602aa746c06518c53a2e5b28c629d130f241e78c649d0f126425a4e858336141c3684e838dca0a741814cef8da231a46a384a90995329e209840d029d33760f281ed0dd12e0e5c186e8992f116423b4cb18186318a636c11f02561b443218ca59a8e132a64ecc9d108532a66548cad995a329444c88a4993b327464c8ceb1089327664e8ca10f4e31b46588c9b18de2d5c65b8c99104d32866508c9719b61da43b38cdd0ef21bd43bd4ca5994a329c676885510a633bc436872110dd3a064a0848f127d39fe73f86d31d021b544e68197139539fe73f86e7139a14144e54e81939a38644e54e7f939a385c4e54e7d950631ec5424e7b95a232045694e7995c639245704e7795d232145754e73964e2ca47398e758cfa1b4a739cb291c022c9a72ccb0f1cb21b941728b109cb32c3c3198b109ca72c5c58c8e531bf737ec3734e539ca639643724e71823e))) (q (ReplayFast.packedGroup 6 0x417c6a18d4d1ac219c46368e929a87350c368505f8dca400c05886db1b5e1854667505d8daa3c5c3494dfd8dbe1b9c74286e50d323c5c33886d10c8637f46b2505b998e3214703505992d6280c7838f011919405680a87a0a0af1b5408c8f52a01b1b7c80e839f2019415682a8d8700d640ca82ac6d501f203d482886cd092a0d747a4847301b6136c6ee50539c1a0f2c63e8c649d87320c761505181f203d48188470a09f136c239504d8da6312c641846902263b0a825c5231e35412633a8696a08f2acc2e88ab4a08b103c7f98ca6a08732bc23850419e1a1b7a81fc44f18b211da81ecd27089d40ee78b8696a0732f9c7c150378122318a81ac2ab18cd40ce3678cb500e23d0c818c35d0d9940be3688d470dca3dd47bf84a5094631946348c330c0a3df2816c6d501b63332815c6491ee940a630a86daa04f3a1437350258772408e72d8c62a04328ec0f78a38a03f1494798501d87160e7c6324d299ff6112c3668d4b1a51405e80b8c64a03728645168a491de629dc7d58f0b158e33a453a8ed31486291451d8a39145207bc5098c63141a074c5054d519882354280cc51d1e51405e6a686411ac140566a587a2a027318c78e81231be5404633a8694a01f164c2cf8e88a01b164c7f54ebd95f23af457b500b8da6047c6608deb00ee3832702c6cf18ca3a241c58e049a8712ac6a150099e2e1a52803c6e7032a1b4a802c6df0b4a38ba801c0b10e0602ca800ce891bb93ffe74486d318ca047c1e58dea9ffb0f4c1e58c649ff7113c3a5844a9ff3340c4ac4bf39efe2fcc7ba4ff793f2070c4fd4ff58da212a47b98be717de3e0a6fecdfd1a8218343028cee9fe701c43664e4b884a392a749c6e70da21b4c33a8d611a9a12947498e5c9b9f08646e74d159a2a1b6a7f8c6cf06ba3fbe1c88f429fdb1b7c2ae8f3a9fd71b7c6a68f689fd31b9c70b8f929fcf240476288fe9fcb06d468b4fe38142053a7f0caf9197a2bda7eaca3b14723f542a786ea9fbf234408288ce9a9b17146a64e079ad6381a7eecbc318cd3aa67a18ea908e13f6e04c8df29f8311dc64b8fc09fb31b943028f7d18b6113a7ebc8550182214a7eaca3b0aa228e27e9cc2d18ca2fac5f68f649bc7378c36e4d5197de35427e8c6431cb93f3e71c864b1cb93f3623084749f972ddc5e24fc9850e0a3c6334fc786c211c27e2c1cb1b053f0e29c852f0dd53f062308c689f7f287450c8fa7146228b45238a431de63b4c53b8a751f5633a45638f0a9f7b00dc3664fbb85e23ad27a7c23d1e9d326e12285ad0dc937066e08e5984361b6a73bca27148133ee5138a3c9e0b27fc5074c8993fe2852768ced119113be677c8c889b2336447824e7992ce3c12781c9671e0536566ca89549d033a044aa4d8f91d6241273fc8eb1215339645f88d499f322fc46d4cf199e233e2645cc8b19ca39fc768ced11acf359c6c8cd911b1e36566ca8d9d9b3a39e476bced719f639dc64e8e589d473a8c36a4ca19942326a7d6cca11f59327e6508c9e9f5f32847d74c8b9942322a672cca119c939fe6508e7e9da332847684d679942359a6c8cca11b21363e6508d8e9b2b32846ca4d9d9942367273ccca11cf13b5e6508ed699f7328467d4e77994239da72ccca11cb139166508e449d9b32847664c9d994232727d8cca11f6133ae6508cea9f7317542954fb78baa0f727dac62708d53ece343868499470b0410f4c9f993e328a7d7cc9f10b93ec664f8fb099d733ac7d74fad99d63eb2722ce4510b13b3676688589937326c42c4fb19c8a217a7d7cecd10bd3eb664d885e993b326c64e4ecf9d9e2cca649caff19252d5e57e8c929a032bf46804ed99db22bd2785cf0b15e93b7e76f8b569e133c245ab4fab9dbe2af27d4cf09157932e65268cb89deb293477a4fa794963bd266dca211469338650f8a349dcf288451b4c87990e2822776ceed1dcd3bee7768efa9b2f365c77d4ce392c225da637c95f12ed339e4b089789dab257c4bc4c73922a31ca77bc9151ded32a665488fc99ef32a447d4ced99da33da651cca31da93916722883e9937326c41f4ecd99363b3265bcb351671337e3bd8cde9d971dec7654e7b9cf62bca770cee1196d2d5e7708abe99d33b8455c4e7d9cfa2ada65bce7d1575326e64d8826993f326c64f4e4599363912767cb251d9d39ce5918e7299272c1c6494d01960a324a64acb0319293b665658ed89e172b2476c4edf94f63b7a784ca791dbd32e65308cb89deb297c65c4d0f94ba343a779ca5b1a1d343652c8d0c9da7295c6864d0b94aa342a77eca531a15322e6458a1099cb33945004c8b99ca27f2643c9e9190d32464f38c90991f27946474c8d93c6323273fce7f191532264ef8c8a99cb33946444e7f99ca2782773c9bb1dcd3bee4dc8ee69dd326dc7744ee5936a3ba2775c9b31dd53b8e4d88eea9dff26bc77f4f01935a3bfa768ced11e013be64d48f0099cb339477c4ed199ca26aa776c9931dd9365e4c88eec9ddf263c7774da1931a3bba778c98b1de1367e4c48ef09e0b261c7824f07930a3c126b3cd671e0d3c0e4c08f0699cb33947814d679306339667289649b2325a4672cce512a5363e672895698e724ac6394ef7925a31ca684c9291a113b764938d089a0f24946834edb9246341a682c9211a09340e48f8d049b2b36546814e819236340a672cce51d01) (q (ReplayFast.packedGroup 6 0x3a443668af1122e239c4369015193e225c67f8ec921061b4472688e111ee41b46798cfd118e237447989131dba33dc63989a312f6067c7298e571e922dfc4ed8b2f20fe01c4822895d1176370c23b8c9719ce230c36e8a5108c63c846cb88d9211623fc84d844911de321c486823d048609241208d4b12123b6c5608a23153202cc681895b12b225d408d90971b1a25c46d090a31b3e3b947718c91191e281c5028cdb213a18dc316896302aa2c844b58b671d9e3c1c6e98f01191a280c7df8d011bb62c0284ec47708c63f0484e8c8302aa053c5b380f301fa318c6338d8103d60aac7cd509fa12a37f436a8e850d9e245c473886d202a327c44b8cff1d9233dc84f823d048609241208a231e261b44726906d11c233cc47b8cfd18e6231c46e88f312263b7436a8f130da2393465f86d30326418c7a48117023625ec34986710d1e0b944d28e910d9a245c47389db00e22d54822895d1176370c67388c30dba29446cb88d92116428c4778c87121e3b6c4ad89751b423cac3a9860f1d313cae4ed8cbf134a3b946488a0719b61b4c5aa895b00e2394c36a8195196e418c84b86930ce21a3c1728af115322cbc7958b01214a320431b908f12c639b40aa8b2112de3f840b98ecf1b3e340447f8ee31212323c6818a0512b2416483950a5a08a418c6a3844e9e571b7c2b18f2b1e45428e83390a3005a02ca7d5ca1d1462291c7798ef514ee3eac7df8f0b14062b1c6468ce91e0229d47838ed312d6290c4ac8a2d1a06285c4848a0d141614ec7f350a3a042419c850c07f18c53a9e78b818f1d4d427e84a8dfd20c61a3c172909921354276206905ea1373fcc8228448a133392430a8eaea0e71b7c5609072a12f29c469a8a6ea12b37f48318e850d9e1b6c1218e911e4e1b32849c6db052a3c62848c63720bd423e321862d0cdd423650687331415422e4fc81cd13f54226031815916ce02c2843ce891ee142167818ef89fe7352c1a28ff30155420e36a81991e8d42060c78f46a0ff253c7968950a0db3ebc42a885307a641b283ec85507a2214a7fccf0112123fe4783507b91a2416c4674ff99ff225aa83cc1f103ce1ba283bce490c223aba83ac1eb1f35374e5598ab5181309941318c6297e7053c7c3841317e53a9e7538c091ba6316c6345073a08e3efa838c821011e208a836c83b1f5a41b4410506f94761ce451c506d90763eb47d7882310a635e46594e859d0a1b5408c86d501b63d22835c0f5029d406636e8361203141a64fc852513f5419e51d8a3903ea07a4374500b8076402a832c6010c1631a26eac8d1198e233a742c6d501b637f40358e85081a418c34786930c6e3d1c78b8c0d0da2417c6a386db08a2090c6ea50638daa04747a4506189621a3a749cf270db5417e6fd8d4720bb1d4c2284e858daa036c7428f4697e739242244cb3876232ca742ce850daa37f45f9868f01b601ac172814f02aa047482e82430db60904124823d0826417c82186931c9e303474986d31c4204a46a04e93882601ac5b98c970cea3c8437384491a960d1405986cd16ce03f4631900d1b0203545d68bb11eb63cec173821918ce0aac7164d439c423d0282fc6df0dba157c79d4e4fa08611c46e18df91c9e38c282ec14f0826036c0558eaf1a9639242244c0b808e0352667cd1f1d89350680680d49e8337e43848f4097e71b5406d8f48a09b0ec46324e4f974e393a6e3c4510892182c6a34be5825205525f8c2430db53a1603586d501b637f434786330cbe3304742811d208a2fc42248d4b01663d1c316815d0da2351c6068692a017090c0554e858daa036c7a4500d84ba097c6314c0d8cf219c48034c6b832a1b9a5f8cd29089e0c048224ea798123a9a6fecdfd0dca1b545f8868f0c5a18bc63580db0d9e1b7c81986931b0e330407c80f520a21b341ae8ddd1e8611cc6218be9203a136c62f8c0d17b6403463e8593185e1b4c7428cd920163da45f2812b0c961a247d98bf91aa2371c7da850d209a142c63484311ef131ae6fe8f469b5f28ec0f98a3897e31b545f880db0d9e1b94347862d0c6636bc3698e8518d641148198b830d2611dc2388cc118be3a7c0958d47089e197432c8f3b1ed23dcc7ba8c1717fa2f4c6098dc498d737f436a811d1ea536be36a8bf10dbe036c36780dd01b21b94347862d0c6637f465f86e71ea64114819811d022e370c23b8fc108e2361c6608e910dba118c22a8c8316e61b3407e8d8118ce3d7c1558f9b03e22e146d786e91e763da46358c170ba63712742c6d10da6047c8198cc097e337f47a34b838da6047c66080711d221b325acc8210762208a6b7c4d9096936be36786dd1b5e16947b2900f0db61b347a28215038200cc6578f391f1235bc0578b5316b22e0a7b2c6cf201e3772817c6d11e3a37cc17a8c62a0a70f4c829504f81f203d4366835d209e37726fec6e51bfa1a3c317862d0c661b540ca86d303321b4470b90450d2619e433d8d47205e19243258d5f18d231942518f6517e23dda6accd6d0db5406636e855f203137f636f86e50daa37f4347862d0c661b9c65f86d31ab23c4c36886431d0a1a4c3388c6d1a8e33040ab8f7517e601c46a086cd199e10643028c6918160d742394e25824638926fecdfd0dbd31b633a867118da1b4a6fec6cf00d61b9436a8dfd198218bc31680db0dce3a1482e86d10c86) (ReplayFast.packedGroup 6 0x430c8348d909dbf431476f4ed995e23b62672d0c319c93c2e5788f0a9cf72bc473d4fa9a18a3ea2674d0c519d139f68628e7c9da341a48618ed09b2b41a48618d94a1b7430c46150d9a1862312656ccad11c53a9e8138d471d4e1b4286bc2451f4935c66b886dea1ab3cb408f8e2b0da2434e3218e391cb9434631982e50dc934ee70b86e709f613cc3688d3b0da5433e14a8eaea19b047423b50cb8d9e3a247c14bc588be1154375501f8db60d1480f4bcf979e2f12864c6d31f161d5c7c64bfd8a423d5a61ccc3917fa31942dd86eaa18f3bf46858cfba0de33ea676c29705ad32ae33d869299533e0c6a88f689e5b04ac79686d299ef32b467b88e71952233c39388d0993f41a464f886f10da32ac676506f949e41bc52850c5952e431436d8a9919361b7a862ca971d662a62656ccad218722e420988baa0d31e8c83486db069e1e82834c7a3007a1e82654c8e1195133b67d78cec9fef3fdc83486daa0c7122483150c1848637ba85fc341081e112285ec24105c63c4285dc3451c8d42e627985169d7f190c75f50b78e6e3d32839c12320e538562078e15194d42d64fc81c713f542ce0e290b181fa360a75dcebb0da535a609e8d68a15f086c79d4d5384863e1a81cc413081a05626b4c2e1027e04ec73a8d6902b21b4c33a8c80a0e702046f94e9582221b4a5aac4ed0a2d378e6578dd91bc640c25f8c6e51c92181c5f88f869e5702ac0598b9716ce318a735ce6b0dcd427e6c78e80a15701e40a74fb18dba318c80681eb1e7933ae6758c991f61394e3668ce383823cda663ccc7089d3bde18c8dee9d930b6c39a82dc9b83370416b4e6d8b5e169c7c382950db52e0e63c8d809d333cb424c8158a02b40543694e278dca3b0411e8deea02b357c7bd50778c262fc483b50279c2e409a689cd4709463dd2856c1c30db53a867248ea09d530bbc6684ea19d42370636f8dc11e75376e0798ce78242054a82ac4730eaa11d2742c6e50c923df26fec6df0ab6172c7b550958daa425408c8dfc9d07090c7414dfd9bfa3a1484a90550da61a3c172903319ce42a46ed8ea90d9a41ac36a90ad1a25376e85486df0daa171437381951a25339e819868f05ca1b6c1218ce70d9a41ac3188e8299cf1b3c34782e50db640cc662814f20a21a3c1728ce71bb5415636a8f5320aa1b6c8548cbf0dce1a4c33d868f05ca40cc827814f0c72372461c8c83986e364a827d04f0d9d4156367868f05ca1a4c1218ddb20aa3a0a84acdfd1d0a239c84a8c83202a1b3c36a86df0d1e0b9434990a92066411471386e71ea6047469686cd08e211dc1ab835918be3a643698b830da242440a78e6d01fa36047af85cd0ba6392c82e4b8397063c5274cc6cf08ee317c23886e705ca325c26d84551e420fa42598155029e2dcc07e8d811ebe17342e98e989c4f239c74286d5212a37f464186cf0dbe1a3c1729045206640548548693187e389c65f85cf0b8a1b4c6c2835706b23d4c08e8ec90da2392c82e4ec9823e3b2431c81549d931b3c08f8fff02aa12cc1f450158daa1b3c36f90a90d2630fc34782e510da405464f889919fe3b2467b81ab1e2642b436889631c9a41b4819904511c233cc0aa814f117623dc67e8b73118a230c46e88d911e623bc489890f1dee34246718e530dce065470b86d321563cb41ae83650d9a1b7407e909f0ac6159c6c082d905b60a1c81a509f8dbe1b3c79d909f049216946ef8f831d6a2f9c6998e5c9ca71b5436786df215242b434782e5206605540a78b7312c63c4c4bd86d103561a4c61f8af11582037406c8e5313b62cbc7139047197e173c2e2869d0d421a8c3528f2b0da626947548d8515f232dc5908b55032205cc09581291b2e1b341ab836506b23b3c4ae88ff01fa392c36e8a5112e6242448b8f79211636846838d03190e3b944ad8959192225bc4b58a071b3e3c1c7718f01191e32345028a03143a28647738a331dea3a5454c8f3b0ac6159c5808ddb14de34045119073147628e4810906703e632cc0168c67015e090480d4e958dbe167474a8d51207142b63498c3f0d1e18e431b8f13181a1b446a390ad0dce065470b86d31aa630dc6e450ad987e1a743518d52a1571b448548c3f0dbe1b3c7a18f451b0a30b45fc909f1aa20f3426c8c370b8615947258f78a1531b7c7b6875d1ed141660939058a14f1b9c1758d211e2a0b846408d8120b303cc0ac505da0ba113a640c6e705d6048473550a59a420b246f74e9988920cfc6e2507f9e862fa47a24ea98d9e0d746ee8f431882407278ccf431e8a2fa46208dde99073a1436a90951bfa1a3c1728c831e3134b674886ce9e331b547a9811d0d9e1b6c14a8e910d9a3c646968ea8998b1b3c1ae839d1e85320e36d81ab1bb61b6c121868f05ca41dc2468f130d2640cc82284491a9602bc64186cd052a1b7c7c38cc520fd3cae3168c6d1981320e36886cf06ba377423d8f431886136c1ce901d0da605541dc8195032e04ac37386531cb9376e34782e504860a547c3830f0cc23cec819821b1b0e330416b82d916e62ef47eecbc91fb9404e368826504c6404a84ec4991a91428e14682e71bdd426e32d8f74a13f3cec617909e99cf090c14a86291d5e41fe3308f3aa11f1834847509f98523a226dbc2951b6d425636a8dfd20c642547a3909f0dce06543698e850d9e1a4c33c868f05ca)))) (q (q (ReplayFast.packedGroup 6 0x53a8dbc4970a2d314e62987511f81314e23a847118a6357a8d2c415071e46926a2ccaf06ba35146ec51b580e241aa8d9ca131da628bc5214dad9c92197c7c35081a1021b52759ceb31b5946c6363868e9ff31b4c4d191271ff1462672c86ce98931b446249188a35b1b543728ea31ea61b440ca91ad0dcd3ef6657835d1f7a394a8d7c5611e7546b635c8ebe9d57063c0ca8eab0da146ae5b18deaa3531b446688e031c0e113a8d3ccd30df23e028a5cbad1736452a7f2d1691fc9469625084b4a347145c7c79169037d46860d28e170da2141c3734d1981b634625c1ce491a7a2e0c16f4cd5a2fa10340ac4d3b835a45a469d8cd4a09b023c61d904d0da1467e3638692a33b136c82a4e8d8e56054a7b0c5331ec13f1e2078fc69cb30d947a14d359a6a39625cccd811cd62e647af4eb79d6e3a328cdc5af0dbd46666458d810e760b7279acf350ea63d628cbc12702b5465600680130dd1464e06d8f48a3231b7c3618e2f9c5e1b7a8c7c6c71a2d2d76512908d1445350e3398692a02b1b4c6248679202938ee3678e3b201a097c0328d42a31b409c7a34e978da619ec74b4ba7974e324c8c68b8f01552e7e1208f2aa293352c8a48b9f16ba02aa888c07d22213a962249169092e3d225cfcd4b229202ac5cf8ea4a31b324c8c0518b85d23ad2760cec1047a3ad28c4c6491a91461e36883b91cb93e363698d5f1d123e443ad8f8ca30b357c23951839f821b4a8c0c0b3172e452a814c0332052324a709ce131ad9324e0188d4b08913eae7338faaa14f429c3724d2da2d234b273dce7b192532b665688f8a1b332b447b4c9f993e4362659c821104641c465986d0a2ff170c2e386eaa2fb107c07f86cc9cdb16ac7365159a2b21b9a8b6d16d0d9d44b689686e49b7736ec36a50f7882e43da5f8c60517e13fce1a68ff2a06701ac81950a3a1461b92741ce830dc945c620b9170a2630ab489850f5a1ea1b52821d16920853d067a086cea2f71844321866e978f2f1c63351799cea1a628bbc6751afd455e5148a2b22ae289284ed09d0da145d631890d11d6945660d19158a2e70c4463351718a3643da8b7ca17142628b45148a49212d358e2e08d62a2db0e748b1c35f1e85399e8458e670db93b1e16b8ec722c545ae8688e750d2d45a62499163823a1b528b2d0d11cea45948b182fb1ac9459e37286151bed45966998e750d3e458a808c18720221b4a8b1c6e71c2e34728b0c6d509f63e3a75fcebf0dc9457e7a6816102a5457624981191a2d456e4a78f2d12a1350e367818b1a852e5e0558b970165355661e8d551eed45661758d209e7f3cfc3674bb5976a0a4c6454d77855e0aac6bb5157944642347825097948a343c8a79096a2ab32bc23851539a8e446a84bd0f9212e29d48874cb1817632c28a8cd0f221e29d48a7ced31a1a41bc51f4c0781ea03fc2274c019802301c23b514d9c723dda79fcf3f0e3e376268fc1111a3d3f467e886d09c771b3c0c58e3aa1af1b9486b8f869abb1b7428e8d5ca1f743ec372514b96c6318a860d0c10dc9433e3728243219d30f67ba8c3d1eed45266a580ac972b3e1c5ca8f4ca28f0d3474ece9d20b9451669981631ee5450e5b28f38a2830b943188f4ca27f2f345d58e6a9db31b9c1758123024232046318b9317993b7e10a829505bd3e9e7d38a471de629dc5218ed314ea3b7c51f8efd14e63b8476c8ac1158d44f65d48c62a2772154429907d1c1a1b4a89ccc67050e0b9c7a64d1f9fce442c68f509f9e023bfc4d28f03224e427a6bcc8551af2214a64acc95226f2b1489ace7b15f544ce3668cdf00323b2a86dc8210106208a67eccfd21b544c614782e1216144be06d8f449def3bdc16f50b1839642c2896c28f05c23d32640c1210dce0bac6408bab1799407e798901f2257073436651298ab63dba860c2952181449e480846311fd36ee0c38dbaa21f29dc76f8ce9221d446688c8a0ca24b0d041a69123a1261b32890c39518c9447e0948158a23b316c693511b88961d5422651198a76282a88bc5930b3e319288ac5a50dbd444e07a90aa9fef048466850878d9e4074843508ba1163fdc366511180ce318a887cac71e1544360c386d2a217240447f910988c6044c36951078da6192c3248e891abe4322676c11919d944163688f770eb23dca881cd4720b93c5637381991e29440614382ef1e9943fe0cc86b50dcd43f620690f0a1f70a5c7c350f99602363468050f78c1e18dc7ab4c11941a14dc5054e9d889211dc307860718be3a72607cc0f182211da87acf530e463d52879c6930d1e303431b8ea6a1e3047408c8448a1df063c0df50ed8da6126469250eb978a4152874cd470899439e0c486d2a1cb434434750e3830e32ac36950e1996a104c257814ea1bf13b427986e71e221b4286ec4ed09e61b4417586e699ff322c143828f18ce360415582da98e71b44090815916de3342645c2d905ae0ab46c04bcf96ea2f3a7dfcd9b0d9e40747a14df5806637d2836c071016941a6834906ca18b2bc48628fbe9f5743145788faaa0374314578901a9dc3431477050c3a18641a46454d67a18641a46b34d9da0d2430c6ce4ed7a18641a476b4cf799ee31ca650d06919413eb68348fac9c8b41a47224ecda0d23b3264ed069193933ae8348cea99f3430c67c4c9f993e33fa7d7d0691f5d3c268628f089b23) (q (ReplayFast.packedGroup 6 0x4032695c74d22563cda7d9c50919b23ecc2864e338dce35347194cb18222319a7c2d00d18ee3faa7a7c2f11e9d38ce3738e331f0a19cc3298c64a26b08f41208e20a04b20844118b5921b64092876cdd318ee47228b2d1651df1350e7408f02a2cb47a4781514d99fa33cc67a886f20fa3282905ced323652e1e6788ce4a41f483c37286310d1e483c37286bf0dbd31be8e98c64a41f483c3738c6f07360e245c3520fa41e482c0ca86d303321b4424c8c6f073645343494c6fa41e482c1cb8c6f0dba0e4c1cd8389196a1b7c35f86b50dce459406d81950da6066436884990d9a011c6a190271bb23d0412f90ed18ca38e463e91351b2640346588d331b6630346958f4922d2046469791471e9a2da436d5165831a483a6a1c6c70dbd483e907920b0daa38647c7520f8daa1b1c36f520ba4161b7c35f86310d1d48463398698a417482c06d920b072e1b3463786dd008e0e4c65a9211031a3762908d21107360e245c38c6f0dba1034908920f24160e4c65a8d4322d234bc66691690dce1b7c12f81b11e82468c5aa86d31c420ba45ca91411bde466c34a8b9322c9350e87a81bf091206245aa86d2a423482c06d920b0dbe1b1c0c68f46970f1b7c7f585951cda319486886730d29483e65a839718de482c36886df241e2e1c36686dd008e0e4c1cd838901b6103490886e71a9a350c6328c7d24123cfc3698675209218dc85c90f522d243347e0864f1c6e316462a8d4ea173122485c5211999a397c7d3868e970f103436686dd008e1b1c35a90f50dce45a408d811705d634bc8a086911cea451c36d8ccd01ae2e1a904c25d04be1a4c65f8e750da60624904520fa41e482a5c8cf4d172237ba907c11901b606340df520d91de3eaa901ca510dba2ee46d78ebd24053bae77591f4a31f463c36a520b8daa1b7c36384891a2d3aee0e58f369f2b33dc7d78cf319fa327c47991e11dba47744b98efb190e28747738ca119e233e44778ce51cfe340c8f3896b1e0e3c0464691e51432443c5198a3b147248040f48ef919be3c0c6ce8e8096ef2ddc7ca52098da6482475d50b98d7a42e2904c12f18c52e7636d8239173a37ba8cdd19b0b5637ba5bdcf9716f637aa903cc8d23ca28649005205a3ce245c6815203a21e340266fc6cd1d96337c00780150dd148066448a2f1cce47f652491fca397472c3664fcf8da23f3c63251ffa3ca23bc8ad8c8ca3fb32e48a84c95958e32528fdc2950dc947e677e91e2a3a3474472b4fab9dc647d47d551f79dc647d664791da9c831b6c5118e651c81474e36d8a231822474a8f9c8551962214a720ca2d1c81469e64691a6a3e3340c8f351ef9dc63c046478c8d23b6469a8f6cca119e1347e4808d1f11fd3d461738f50a3d70bec7ad4b6982962da28cace6b05ce319a8abcc8d23c9397e2448e5e98df1b7c63786c70daa06342599156a34f4794887515787120e6c63786df0d22455c36d86b50dce1afc36386d5234e40b25c3c6e50dce1b341758de11e2a34848968b87029646546c051a787363c5c80386d11c72364c69990c0a2af1b7c35a86e70d8e1b542af915701b63d1a8cad195234d3f5e7eb8852a3d3363c7405157a00e455a637c4b30d1d35566a38d549f4f0bac8a051a7a34e1b3289ac6d11c72195c72e4e7b991228bc7338a43229e28fc8d98efd19d2478c5638e7d158a39ec6c691349ff306643688c411ff1455e36f8c6522ae16547b7515783321b446328e3919053fe661f8db2a2b7456c7fc4e679cce455a67ec89919f9470e8e18fa6a13f456c84f4faba2b6470c7d5501ba386406a861d15b1132399c8614d67a2b622646b34d9d9132367276bc8991dad33c644c8cf09e0b399c7824f09a3863c22644ce67191136468ad88991b213ea68e18fa89da3456c44c8ed0990f399c6434d959132456c6ca4e81a2b63a0267bccf722b631ba76ad15b19ee3b528f3d15b12b147967338a02a3c7470c5394cad995a244264fcc9f11bd47866568912a3bf456c4ad51dda2b625728edce67140947667338a06a367470c53a4d15a38629da5afcc9f11b9471e07880fb18cd42de85b8eb49faf21547eb91c6a39f30fc8e74b698d9a2da45af4b9d973a34525b8cb7116e63942862c41d081631a2887d1c3143a28645198a471de632e488790c514ea2d748d951d785d633428b3d1670b4a1b9275bceb702a932ee08f8cbaa16b208438e88229c83284c5149151a3864542863ce77218d45465229150a1b33f0433c8d269c7732bc1b08e3b0db9422e3618692994b329436851bf8a1e46fa67bccad122e33da656cc9f195a237484586d121b23f7c473508b993e32b472688dc9ccf399c36d908b1c821b7264fc899193d390672090b50d99475678d8e38a3a728b45098a49145232e484b51d1a1f23b3a8bbc6d30a0645da8e7cc3718c9473633c8692a29b1b4481390f3200e45328e5ccdf00363b2a8e4cab31ac62ad28e3c3d90da543a679090e8a11b28745188a331446423450b513799d239f456391369fc31b7c2d38d70a00f19ec3399006a37332d48dc512b8a4a44aa72cce590d9d32de5dc8bb3196e3b3c7f08d00a38b18d434751c394e234d453751c1867e11228dfd0271ea946f67a481bf0912409c28b4d899efa362425c917d089d4476224911d223546ee868868e99db34d467651b98726053a830d17d20c2) (ReplayFast.packedGroup 6 0x2dc606d8119031606fc8778e9b0d9a2dc41a186db0d1e439467d8e8296e3062c08c81bf032a1b9c74d86cd16e20f141d38feb0232062c0df8e9b0d9a43bc14b868f21a233ec6158b9520c238ec7234b71870e0e647f54e9b8316439483551df80d6477c3728e9b0daa1b4c0c591790b562dc4368811f031e33040aa81591aca387c5df8f6918e61a6473a869d1cd540f66a3903c96e31b4c0c58e9b23be1b948bc8b71023e1b5475f86e701b636ea75fc6e50daa062c75f902d19f706548d08d0296e31b9436a86d3198205540ac8ebf1c3e2efc37381950d3239d45b88e6aa2f3062c84a9179205a05dc6604e858dca18147424d0d9a1a3c245638ee123f233ec68551df9d361b54369818b23be45a406d8f489b8337047ee82d8a3bf3a6c36a86d3031640b40c781952342477c5ef868f1a071b9c36886430c5e33046a68d0297bf40b40c5909502ee33048bc51df9d361b4c0c591df17be090c36d868f21a21a4c653914697bf3a6c369818b23be43945ef51dfa05a062c84a817702aa43448bc4e9b80d63a6a7cfc4891f3d3a6e74d91df0dca1b4c7d284890316090c89a823d16d21b6c3478d7121a21b740aa8ca7025245546a04fa58912062c7d28bdf21a21a3a5efc6e51f0e329c6974ec59a6a3cea74dd1df00d6122464d86e50da63e9473690d10d1d3e9668b818b1d1e352c8728bf29937326c7d251dfa3be2da424485ab00d6169436d85ad01563c9c6a586cd081e3a6c34750f9981231dc6b151df8912477c87c86d29b134344316865f194e113c6a3847718be1a4a87cc68f236601ac0c590d10c5a197c653844f1a8e11dc62f8692a3bf46cc24490b90912477c8d986d303161b9c34790d10c5a345c03590f90a2e065408b811b036a13dc27c8cc1194e36247968fd9219a11c4349865917b2317c74f8ec517be39d46a38f971ee602f405b8bd30dd631d43748d4b077e022c0594ea1832a06fa87cc6d30316122437291b30a2e01ac87c86db0c2a362287cd1b30d1e1b9c2448d170a2e409c03586e50da6062c85790f91efa3a8467e8bc90d2639d46c38b71177a477287cc48900d6145c0c586e50cb23622901d1cd18d133f6724861505b242bc36d51dd9b02477463351dfa366477c2448b54a3bf1b4c0c5811f0dca01ac660868ea36712248d951dd85120b628d9c06b2365478e6318dd31f4146ce8d991e29db31b4437382eb20e63ad48968d091db2318c0a98cd116de44fa8d9d18f0a2e063434790d1194e11dc76ec4d10d25342612082e31d69478e36886d3023e062c0aa90d10d1d338e67186cc9e174344724865f1e993c267848f0a9f533ea47854d0b9a16478a8f0d1e11a1132b66568edc9a2b478476e4c9f993e23d267ccc9f11e52d7e5af88f299e333c467c4d0f9a1e3452686cd0d2365342668491dc9dbb3b748ee4d079a0e477a76dcedb23bd33d667a8cfc9c9f45a47274bb39766480a8d1d1a31e8d35a609b8d68a26f1b2c89b4b9d973a1b925cccb990dcd3ece61f8fb29d2716ac7494e3b86ba38ea624cc451891404635a9010a02b311c80a50bda17a1b92847c6b3211d3bce69a821ca16f42dc3724dada1a236b279acf350db5335e8688cd6a3cb25ac47791e497eb2fd41f6517b8b5645ea8f3ca31211a2892682cd0523cd3b4e5218ed32366291c7798d151b1a2c0487c4c5998be351a69fc25d0db9353637383a71c72353469f4ca59e5a057c65251d99de63452648cc9123b147f651491fca26f124485c50c79b5e443a754c6df0b4e4642701c6d11c063aa4633514fa29e431c89b4e3795662ad42e985cd0dd5314e8688c531f821b348be90aaa17313ec28b4ec388ee1b4c08f818f20de3b0c7284ecd80f203d48244c99970e363a722ce4519323b32837cfc10da6063c08f8ce588ee3f0467251dba3b647627dccfb90c7932e6077812702b1412e2ce904a9deb3bd465c906f148d3e8636e8a511f4141260c58e3c9e7f2d646328fd590420ee44114ce59d8a39428f2c90923e13bf66448e67145e291451f914f1dfa44de8d991e3226d323623a875108ed3a4e75985a51d25340e7968fd0a3b73b946484c8f8ce21a4a679ccad1dba47744b98cf71b423bb46438b5f1f5e33cc67e88d911ea243476d91df12de367c7718c8f23b6287477388ef1212340c8f3896b1e0e3c0464691e51432443c51992011df23c0c7408d8f19ca33c4650882110460ecc1db8fd4a41319c434c4b69891234626a1ccf1191a33948f28d8f1432350a7acc345089132ee0c58cba99c700cc6715073a0e61b42739c6750d3532562ca8feaa2f31b540c6917921292fb636e8a5120ce443a80dca511dea3af468086dd1ba6406a73eccf319f93e86810910ea1f3470c51f90f91dfa3b3c8f18fa11cae3b8459890471cf93b0e0898ec297d32fa45f68f909a87350c9004e418db6268c5af88f323c21b4c893890d1a1247744b98da11dca32448ec8fad19e633f446c88ef1212341c8ef896f1b3e3b8c64791db211a33dc6cb8c871446336c8ad8c8d23ca28649008a2d1df229247818cb91d02363c6728cf11942215442983d707aa390280dd2032036319a73ece7d192a39ca8f6d1ed19c939ee78088ef1e0e24248f8896aa2cb459473d4d439a863be2812c821104602448124d2b8db63ccc6958f589f67317c2688c1317fe1a8c7d94b6396c6))) (q (ReplayFast.packedGroup 6 0x11da7c0d16b0d7e1b9436386d50d6a1b9c17080db15821b0c8608a230db6276c6dd89a3031a420c4bd8963122e1b4c8938cad12e636847728c910da239348c9811911ce2d7c4868edb12de367c86886910cf201ac713902d05c634445908b2f23a2328c8be840f080e40e47908f811b020c74559920c9f031b348b586c30d7e1b9436386d521821b6c35a86e701b637bc64d90d10d2239d40c690830da23934171806b1c4e47cc7d791930232239c4bd8917205a067c08d8b7f1b7620ec4ed8d1116422cbc8e889631eb60b7c8a68267174234d46048f2b1e6231dc5b6802d1ac6346c28c8f81203e1b72826c06b01621b4436d8ca322fa10442038e992112351c790900d1ef23ccc79886dd0a324132651c449192e3c82906c96319ee365c6438ee323ea287477391f31f5e0464473818d081e104481c91cb025a3914631900d19ea2e8c52788d9147248328a6cac1156a268c3699127195a25cc6d08ee5192233dc6cb8c8716be243476d896f1b3e3b8c8fa8a1d1dce3d6c16f8b81174209ac81b826d229a328c46c8ef311de07ec0fc915b14a228e48d34ec599363b128c9d1930da946be30786071f813b0676086e4a227103c1b084709a271b446898c6898a7338c36e50379042208c86d90369a8b103c6a284709a5f34d46de516ba2d634bc629818d22261b348d791b30912323476e851698a746cc2448d169ccf122468b4c899912399a673c0ef19cd45ae8d990d1236146ce36a80db1a5e1b540c681191e9134be69791b31a5e12245aa91ae9a5f1b5406d8d2f22d61b42697cd2f0dca46bc36a868f0c5a0634035902d1982314c8138f2d02be10a481551d1a3a21b9a629c6d5031a3d248b48c52a2d71b543498f17199934be69791b30daa063469786d1235e036c8418cbf0dcd34be69784891a5e45a436a818d01b63d22697d1af1a5e13b428b51bb974e3c8436d4d2f9a5e1b540c691bb212a01ac8b5814ea37746bc0c691bb21563854366847708c242fa697c6d5031a34bc84a8e750d2534be8be86d5235e32ac23b8461217e1b3403c8d2f2376036c36a818d02aa3cb4666902702be1a3c8db8f4d1a66329472e86351c7146de3168d47213542fe1a090bf08a2351c626868ea0ef28ec0fb8a38a35f46bc36886d320ee46dc65d90d1236141de8d786d120ee2dc4369818b1c023b3403586e50b561b4c08f8e711c7a33048be8dbf22d637dc24886091d853b3670090770da646bc3688ecd0d9a2dc40c5806b0da21b4c08f8cb91ce243441708dbf22d6124481d8e51191a044c7014e01a35e1b44369818b0daa036c84051af8da646bc0358e0116e2125c3699077235e01ac700818b1a2e145c68c91a1023206fa8d7cb7120ee46bc2d586e51936169c36d829d1f0e434478651af96e246bc24886d3031646bc8b486d501b63d228d7d1af0da641dc5b891371b7e1b9c08c8ea0a35f41dc5b891af0dba1b54369818b1d4a434488986cd00d6036c8cd4ea59e1a2dc28dbc06b1c01466e0c58f49199a0434748815902ea3d0283bcb7120ee125c8cd86d3031646dc8c780db037d46de5b890771c3246da83bd19b0da6062c36a80db1e91316621e862aa33701ac369818b23361b4408f815521a21a3a8cdc06b0da62dc48b4919b0dca18440c5868f21a218b43499061089e316423b519ba33645a468b519b8da6466c7008b71031606d434790d1029e41dc8be8ea51a963a3c64d82431c5e1b6a700c18b0daa425406d8e01199a05dc0aa90d10d31466e8b4918f16e20b4c8cd8d0322d22dc4369818b0d1e43440a7917d236e11c48668d8909ee13e45ec8f871d5a326c7f6519b8da6062c8cd814f21a21a3a8cdcd03036a2dc4369818b22fa3a9434790d120ed340e369818b16e2340c0a790d11e19340e8b4917d1a5e45f436a8b710da6340c64d85ab23363e1c69990d11a9a036c6664d4d8b4e1b6c2ca85a1193645a40c7819523421b9c6a692111efe1a646328421085230346778dc720ca0d047ab86cd038e00e416a8dd09a0745f436a916916e21b4c0c580db210236ec66691a11a0648241a0834d0d9a45f48b48b710da60b5475b8b9d1c4148268d092089a071b9c681917a9d6f011c8d786dc9c43062c7108df901aa3c346e190d10dba0554094900c9c43062c05f81751c420b8c75b52098dce371c7528621241230347218f0a96e301ac3698b710da2477c0c58e7121a246c475151dfa3be1b4c5b886d1021a41227aec72f1eb93a860c580db1d412dc63698b71201646b4372917921de122468b50ef8dca46b48bc818b01b606fc3498ea1236238643738cc10c5a31b28d6d1ad21de12248c750ef8dca46b406d818b037e43bc67d91b0a35b1b940c586d51d4643d467d91aca017477c08c915d0da92dc65b886d323be402c74d86d509123462805d00b0db63a6c65e86d5031632e414b90e520d634c436680f72032466437384fb1f1d32f68ae86d49d370a5c06d900b0db63a6c2d290e521ad3a6e0c5811901b63a840df818b1e923a6c3668e1919720a5c80c90e52362356c0aa8d3120c205d407b8f41197a0d746e78e3307162fd47044dcf8c5e373c6e08f4c96e32dc471d86d51d0639b271dd1df16e21b548ae86d31c7645843734e3b831632e414b8e83029e03dc6c08ec505b13a0e86891b09f3f3e7c36a4b71a3be1b4c5b890e51cd9) (q (ReplayFast.packedGroup 6 0x3f0433d84d7189e39741de91d49f8f103c8b48e910daa063403580db1c4e400c8218fc71a8a37e45b186dc9c9f45ac36386d50d6a1b9c368819920593b068b59169081e1b1c36a86b50dce460436d83450892183c3038fc10da606548165181a2d61b1c36a818d0232464a686cc63024e2e6273bce771a1942268b586c70daa06348449169232542268b586c70daa06348c9908922d61afc3729181052a1b6c14b8e490d8e1b540c68e151d820d342244ec18daa06343728e1505a20a5436d82971c9201ac06d814f02aa3b045b990431f9211246a58eb1016609045b38e4f1f6142268b586c70daa06348449169232542268b586bf23021b1c36a818d0d6a464c37282f905fe0b8c86882950db60a5c72486d50dce0b2484486d301b636ea844c117031a1b9c3488e750cf242947ad819f033206ac3688eb117621124747917d081e01ac84486cd016200b45cd914b18c62e841308d1b9a3603528c0d16b0d7e1b1c35a86e70d8646047a690f522d245ac35a86e70d8e1b5483a86d301b636ea83ad16b0d8e1afc37286b50dce46047a68f87172a41d412186daa0eb1b540c68e1508ee1184231811905d61b441738bb11946352c1a2806b01b640b412086cd029e055418c831701fa03cc7958e4f18ce41d436e5181a2d61b1c36a818d2302036c8315181a2d61b1c36a818d232646045bf916b21a21b1c36a86b50dce2e0480f86d301b636ea80fd16b0d7e1b9435a86e705d61b4436386d50d860464348867917621b6c80f80790d9a3f1c06d86dd199a0c6476f501fa2d61b1c36a86c302321afc37286b50dce0bac368867917621b6c699818d203e409c0d583191dbe1b7471884710822329481c501fa2d61b1c8164b81a2d61afc3728def16fe2e0412186da970343448b586c70daa1afc0c686b50dce0d345c05181a2d61b1c35a86e70d86460480f90f5a1ea0c6416e501fa2d61ad437386c70daa407c36980db1b753bde48088ff221632c280fd16b0d7e1b9435a86e723020ba480f916b0d8e1b5406d916b0d8e276c35f86e50d6a1b9c8c082eb12f6258c3688e4d0daa1b0c08c88e716be245c68a89731b42449c4868edb12de367c7748c9119ee3bb46438b7f21a21a4433c8bb1144a336c36d811b022e0b8c17491f31f5e0bec6888b21165e47446dd8ccd1346067c18c831b1dee3b8c76f8ab3042647d436e8a4f158228748898a310d9a337c77a8e4519ea2364477915b22ae28648878a2d147229245d1915118c628a45098a0b1c7e075c0ea804300223ce25d8c34d1bbd46068b586c70daa06348c9916b0d7e37bc5bf9181069a1b6c8b586bf04861b928c0d16b0d8e1b5435f8def16fe43440c686b517021b9a66ecb7b1cd5407e03c80650d9a40347e386dc9bbf3e046514b818daa046405390c11b76420c36d86d30da21a448a386791f0310442038d471e42446a5bfd16b0d8e1b5435f86e505c643440c686c30d6a1b9c03580db232640b47138dbb210604645bf9027033e1b4c36886910cf219ec7c08d450d9a2e0469982fb1d1e3bdc0588f271a9600b469a86db194645f420884071d3242246a38f2118c63de41dc83b11bbe319479885190dba011c80f8cdc970345ac36386d5031a1afc37282e10d6a1b9c06d8dbb0da61b0c7c08d4513b6268c841897b12c6245c8938cad12e636847728c9119ee365c64386d11c9a464c08c88e716be243476d896f1b3e3b8c8fa8a1d1dce434434886791cea0b8c0358e2723e63ebc816819f02362dfc6888b21165e474486086db14462b048468ef51702352c05991812072349c7958b672232374c50b8a2d149245445148a1322ae456c47788d919ea39148e58cdf1b0209847ad518180d602cc23890431c6203548c08bb122963cf41668f5a970345ac36389db0d7e1b9436a86b50dce036c6dd89a3031a420c4bd89630d86245c3699127195a25cc6d08ee5192233dc6cb8c870da239348c9811911ce2d7c4868edb12de367c77191f5143a3b9c86086db211a3bd45608a231f02351486886910cf20b8c0358e2723e63ebc816819f02362dfc6888b21165e474465184072072349c7909119142e28b45248b81056e0c7466f8ab31c8a454467a8a2911b247fc5094b81a2d61b1c4ed86bf0dca1b5435a86e71b76268c0c6908312f6258c36189170da6449c65689731b423b9464886d11c9a2d7c4868edb12de367c77191f50db642345118a17145a292467b8d97190e28747738ef51bde2b0464d86cd21a21a4473a8faf05c62cbc5908d111cae3b3c7ad82df170234d466f8f311c8a33d446c88ef22b6455c5098a29212e43b46e9851916d6302c36e4f81a2d61b1c35f86e50daa1ad437380db1b761b4c86886910cf619e4361902d204e06348c98119210601ac7138f811a660bec18c8e8f1dee352c69a904d1dbe00cc36e91130d99413603580b10da21b6c8268ca31bbe104425283b11a8e3de27c0d16b0d8e276c35f86e50daa1ad437380db1b76268c0c6908312f6258c361891705c21b4c8938cad12e636847728c910da239348c9811911ce2d7c4868edb12de367c86886911cea0b8c0358e2723e63ebc816819f023634445908b2f23a2430436d8a2315823e046a5833f06960d14366914d1b020c740798ab302b248347278d3f1e554536369891710763d6c8a685d30b9a2e845e28f2b19aa) (ReplayFast.packedGroup 6 0x36146218ddca18f1b7452890c69c1721547fe8852a23f018c88f4d7b8c5e1a3a6ebc62f0d293e160e480731e6d47f650d8a13146247f26b8ca2f145a2d745094c2f985e432a89ac6df0b3a38ba7ddc6e5047a3eea7dbc6cf196a01c47db5051a2d61b3c8199051029d33b68f98ced1e753956369907d224e350a7a7c6d11e9e395435f86de9e9f3d3c14b86e49e9f1afc36f4e559caa1b927cecf2d02ad481e36d8a23223245ba8f6cfaf1cfa33e44868edb11b223bc48491f112e2367c778897b12da3a0483891ec9a87268c7d78e7d19f2464c4868edb12ea2364477890923e225c47778ee519223b5477d8c8712d63bc477191f5143a3b9c8f386d112fa41c48ad8ca11a853f367e68d2708e1470e8e191d09dff3be477f9206a2430e148904ccf987e1a4a85cc6bb21713a5674a8cce99af335c367515d9e5a12640a94cd79d123d12746ce8d029d3ee67dc8cd697bb13cc35b8516a2a710448a94f998dfe05528b1d1630d9d3ed67da86c70dbd3d767ae8f989f6f1b341ae8f42a13b1b340388cd4a2e345c484e4d999b321b3a8ebc6d11e2e475a825c39f20953ed6868868e99b302546f94fef8d9e0d7c7f74c03a0b6300c6e14c218d9e3084612838521952f6e62f86cf20fe3d1462184db17b61b4c66c8e0d0d121a2c7da8fb708d22f741ed4ccfa212333a82dc36508e93fa63698e8918ca19ec7c54d0da16a328274ac4631d29479e50e91e6a3af475c3684e1d8da6394470e8d0c9cbf061c8224fe58daa061c84a4d538dca0a746a94d3b8dce474487692009dc30a5c72a51f981ea043a8f6d1ed1b1d3c265218d8f24163a047848f03158e3be48fc8ee0a30332248c04cf392122e1c4784ebb8d9a03ec75d4cb1a21232c25b4d16b0dbe1b1c5b486e50c621a3a8fcd1f9191228fa792c2431e492da636f8b690d8e1a3a5b4c6df0d8e2da48b4851722d610345b491690c6e43446798e49052a0a5c22486db068a1b3469d84ed1bf61b4c6428fc900d2062c8cbc0f3232d34ee67982950db62da48b4916b081a0a5c7248449068a1b340348d4b089e18dc164828f0dbe1b1c69d8fe51cbe1b447f4905b01561b4c17e811f19a133ce8b5840d0dbe1b1c5b491690c6218dc8688cf31a2e457486786db20be433462f869299e745ac67986d3081a1b7c3638b691a763f948b486310c7218dc86886d11f3a3d3c08f91411936090c89a82eb0db61b9c68b915d1ae206c482e86dd1bd63e1482186d101aa02546eb8ec51af62ebc705905a9fd318dc86e84f322ea3fa46908241047a2eac78e8c631b163c7c82d844a96d31b7c363848916d2145c68b8e19031a06fa6fecdfd0dd5355633c867b1aa9397e36f86c722d6397c64d85a70db60a54816868e9cbf45ac72f86df23621b7c8b5920f0d8e434431c8631199a3e7c8b4915d231e145c75781b1219e103467980a30db61b4c1a68fe120ba44d41e286dd182a2f545fd8f411e763da42ad8d5121093e7e8b58ccd0dbe1b1c2448f9f0a2e33cc87391bc999b029c8164cf3a1ba45027d9ce751f6532667838e7912fa3a047268c989f5728ec7d54fc581f60ab47e250359642474273dd15711b239ea5d9c6e71cae43b45d98ece977b428c63350859b8a0fb2846c6dd204229448f889711b3e3ba46488cdb12d63c1c771909f23ea455c8468fa11432291c5ab91d91d024212816d0d10c623e1a8f9c6c50dbe158c79d4ba78d9a37e45d38dd8a2d745ac36f4f519ea2319a5e0cf8717823ad2688cd3321ba3df28e8d1d11a213b4e7698d10996f32dc6884e579cae344270ac4b7202a351a86ac6730cea435277ecd330d3e39aa842d0851df9435686a86d2a11347648c0ca451ced464e48691e09c4f236464f518b847a462a8b5d16b0d8e1b540c68e27232544e689c86e49c4f389c8b586c70daa06346888b2f0d861ad435f8b2123a21b94373918111ce42248b482cf1e9a0bac70a86d11c9a47cc36a818d00d640b48678155204e065436d8f2d0da640545d851f38dca1b547a682eb12f61b441738b951f0e06344ed8963107601ac8168241029e05540ca831b158247cc5de8b730da6268c559903519e5389e8b586c70daa06348c9916b0d8e1b5406d8e269bbf377c760c6790d21389e7138ec10d9a45ac8b486bf21a21b1c36a818d0d6a1b9c8c08dbb199a420c36990270da21a4433c8bb10db61b443728033048643048368d33075e3dfc72e842909ae349c8664e279d821b348b586c70daa1afc37280db1c4e090c7934e27a2d61b1c36a86b50dce40b40ca86d32112434435f86e501b61a4433c8e7503321b441678ec10d9a01e4713819f204e045c162916905c606348c086db1bbe40348f58eb0a01b352c05986d10d9a40348a586dd228645f466a84331d323cac7bb8ba104c2022c68d5143a2d2370c8218df8a01b1b3402380b32296035480681fd228533ce52786dd122e449c65689731b423b946488dc308e211dc437835b08aa33ca760d08922d61b1c16791690d7e1b9486886b50dce46047608c9b1bde34cc1758fc70daa40b41e09027032a3974369869109ae32327e3c6d5081e45a47e38e8f205a1b6c6a58195089246bc3694ec1a11245ac8b4840f0d8e0b3c86886b50d7e1b9c8c08ec11c9e3f1c1a08de708a210a462751d58cf61a42627c6d5205a43048138195033234cc3698691191a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d547898c09030e40cc34986d3197e1b9c868904f02a6385c7968ec500621b341ae8d8b0c96461a762c63122d61b7c3b190510daa04647aa8f130c5a3fbc36e8c09030e40cc34986d3197e1b9c868904f02a6473470b8f2d1a4602ac7628dd91aee31e46348d4721363a126ecc7631bb2401436d4dd98ec618c47f786dd20a2302436a818722d61b3c81986930da6413c7de8f4509b6123423a4e179c2e399e36a81191ea94146604876320a2061c73350518c6245ac81987630912145c70c8c091fde1b7431690d10da62d5427986d119ce1b7c82881b31bb21a4c8868e7521b23d143028ebb1a2239aa828c7631ccd302660484890c6243448284c098ec6425473a87630d253fbe7f7863122d61b3c3b18c0922fa370c24486931cea413c7f286d2981318c43b190d122d61b3c60486cd06be37748b18cb51d1a1b4c34984db20a930268b586cf00e23a3436983650d263d1426d90549fdf18c48b586cf0ec643447f786cd01ea0d9472c8f45196a3a34369869309b64152800c6cf007600c436d86cd0b2e4002737cd07224e24225cfcb9f01553aee8b586cf195e0d74366807100623aea86ec6b521b93bfe4788e4d170d3bc636f855f1b793b5e8b484891ea9325e2038c96993f32b47d78e7d194233c464f890d1db625d476b88f1121247c44b88eef1dca324476a8efb190e363c740896d1de23b8c8fa8a1d1dce479c8f28eff1acf3b5c6c78e811e06359c726897ca3831b1c36f4c8d996a1b9c1758489031a1b3c0c386d30366145c27784f1176a45f4257815302461a4c73a867909a2378482d8475191a1b7465786cd0d1e30b478586df238239bc7b48c171ac630246e283851f0a09040188d29085a349a5dac47709a21a4a64ecc9d170e363c7408f03176936ae6d58fcb1be5468e65f86d2a0533c5c7a34fd9837e37e47a34e6d8dbe43447364df99bf21b1c36f4df99bf245a40da8b690d9e370c36e8fb5023206b40d88fd920521b7c7f88e6d0d9a468c849502996d240a486786db2346326c75c8ff30891468e82e8b690d9e1b7c8d18c1521522ffc737855b08e2371419f8e9d0d2540a636790292066468c0558c9b206211c27eccdf922d206d47da8119035a06c436f847116d21b3c8d186e51b861b741ae835906ae1b347498fd91c4640cc81480ab1d8a37a4156847723621a4c6bd8c130c5a33046c38e7518be3cb471580f31dfa41bc74f8c691cd63df4368843d228a3da47fa8bd29bd302cc5cb80ab0dca1b347498caf1bd22e8c36d91670c2a33046c38f7d1e5638ac0798d3301fa44fa5d1c6cd195e1b740e08ba31bc5388e7ec835d0d9a1b946e186dd1c461b6c8578bc70d1e339473a869299cb1b947ec8ce508ed435614890b099cb18b4317869320de339462f86d121aa40f43738e4921622e0a5e3cdc30dba388c36d81c105560ab423b91b10d2635ec3168e7518be33948378e9f18d24354368803918f239ac81e8bc71ae5470664d8e931d6940c65b486cf06ba1b346e186dd06b20d5c79d8f6917fe305c81886eb212618548e05031982611da814d029206211c27b6c6df0aba18ac60d8f6c9bf306c47da90449bb31b3c691900f196a3e0a8c6c199032a31228f9d20f096931265b486d5031a2da436a8c4901b63d22624cb690daa04648b4916b0da231248f986d320864334230918d21a2424486786daa31b45a45b486d523e61b4c64b8471023245ac3688c490dca126425a8cb5241e0f8406d918d1bb237e46928f250d9a0cac8d283a51946319436d90c1200634cc8c34f259e4a46ea624cb690daa47cc8b586d10da6126431884b5031a32d490780db231a3d248b48c491f8211c4821860d1eae0cb41f08ba6a3e710348b54d6b919e35ac4684d71943235c28c6c4ed2319342668486e49faf307c7eb4ced96d20fa436750dd8cea1a4a80dd1e7203535566aa86d09db33b643724fb780d63eda6aecd5b1ab939ce35a8e72970718445c14e15897238528cad1950dcd3e167c286cc96ab12245aa4f5d9eba1b4a733ce670da93f5e6118fd69d171b941218eae97a72f4c61c4f099c9a389a680cd01221636bc7844ba39f123ce45d18e8a9e5f0ef47c14fd79fae382c3674e97a04e065474b520f8726483c3674c6d948a343a64dcc9b0dbd33ce6cf8ef112fa25ac7268cf323e13c960348f24a11f423c63651e599e2479464c51738dce3e4c7af82e722e53f1636a81991ea535868ea8e38a35710348be840f0d9a1b7c0388f0f02a543161ae90c508e52d9e5b391aa9d67122475985170d8e1b7a759ceb31ac22da42878fc50dca1b7c797910d89121a4c787910c9d6735842878fc50dca18c43474d619f8a1b9424486c11a2d2d965b280ae9f8b12247e28d170d8e1b7a7e2cfb51c322da472c86dd0a1e0464367829709123d0c797835d0d9a00c48498fc51ac23e1c5ca8f4d1d66090486e8ced23e61b4c155868f1ab61a4c72f902d1c1a18dc5e18e7508ee471c6338e9516ee043a6b0c4890d1e18c48868692991f323c6344be988da2fa2737c6df0d8e3cea5dacef91da241f44d24e7b944633dc6cb8c8719f2464c4b98da11dca324466d890d1db625bc6cf8ee323ea479c77a8c691baa39ec9034d779aee2ed47374c419882310c6b04d5d85b234d46ae510d8a2e345c82884d5221940b681980f51d19405e80b86e69b17) (q (ReplayFast.packedGroup 6 0x3f147518f5502861b4c7bd80a51e6e432c25e84bf039a38447b185db1e6937ee2368dfb190a118489c86d301e6049c0c3815aa32712cc72c86dd238a18c43728cc50d9a44c45288b2f16421b7c35a8e571d9e1b1c4ed91d10dce2b0472688e7201212c47c186370c7243447c38dad1e2225ec8198fa908da3a5448b8dfb11fe464c6428187232e44e27d4c6e5198a3934473890108ee47264ed9169122e372c8c9cb5f2326243476d89751daa36847768c87052a288c36d86d3134641f486590fd1dca3ebc60891c9192239f46708a1b11b228c44778ef5121247c44b88d9f1dc647d48b78a1722ae28b47808a491e0e47644b68fa91d022b1c6c78ce9170e482c7228a43239636bc7e451c58d861b7a6f2c15702aa1bfc68886cc993b3b143664f0d8dbe1b0c7868f131fb141868198e7120c21b4c2688476992b1b7c6128c949e1b1b7c7868c9d0c5e18b4368908b1cea1b0c7ec9027181a401c6f290951a5238e436690051d4e3dda64ecc9d204e3f6264ec6df211639d478690d10d86379484a8ea91a521b6c3668c9d238a401436890b71fb234cc6068d471c51327636f908b1cea1b0c6f290951a521b3475486db0da23c3486890b71fb234cc60690071c7232748028d471ef1401686884ad1f39327669486cd21a218dc72e8f9d9f3a3cb47cc4dcb830e372a6bbcd77193a40125b4cb69200937f66fe8f42993f35dc64f4d679aee359a801cdfd20053e0e6fe8f829dff35dc77f51e59aee4792797cdfd1e5d4316862900499e735dc6794e979d2e40126aecd5d20093ff67fe9004a2434484802504ba0964012610cdfd1841458e6fe91629807300c802505ba0b640126f4cdfd1f05335e6fe8cd69b3337f46cc4c2f9bfa30ba5edcdfd17b547b66bb91ec9fd33fa48024e559aee39548024d439aee350a705ce0b200932666bb8c98970f35dc5c34cf19aee33c273ecd771cf939066bb8e409f2b35dc7ca4e599bfa39628dcd1b920093ef67de9004a31337f48c44e239bfa3d0a818cdfd1e853e367c69004a2db37f48b64d799af240127f8cdfd1fe1441e8839004a27744ec80250879bfa421a7dfcdfd1f7d432e6fe90ca995337f46544fcb9bfa3d0a834d069200941f683e90049e3337f478c507f9bfa41fa829d05320093a467489004a09f37f48274f659bfa3d92696cdfd1a5938166fe8e049fff3ffc802501da03a4012694cdfd1fe1403e8079004a18735dc8614d9d9aee36726c8cd771b213b466bb8ed09b2b35dc6ca4d119d224012744ce892009384670890049c1b38348024ddd9bfa37726e4cdfd1b9137366e690049b8b37148024dc39b8640126cdcdfd1b3536166fe8d849afb35f48024ebb86b24012886c35720093a166fe8f829997332c8024f719bfa3dc26ecc3652009461e1af90049d8b0d748024f61872a40126c5c3a32009399e1c690049c2f0e148024ce7873e4012734c3912009394e1ce9004a0030f1c8024d2387be4012828c3cf200943f61e490049e8b37f47a250099bfa3d0a87fd0ff20113ac656190c6a22b326c88a8eb4998b37f46624da39bfa368a71ac4d509b23972721c1ab0632356a629d005195e0d9462951f9823247e25f7d1c90dbd341668291271b1d3fde1a28d4b1e6d2dd63688b751fed2fde5fb8bef1fa131763688f1d1b55330e66186daa1231ad436f4d779bfa21b2802cdfd0d9d34e67808d8f1e0e3a044b6516b8c1a45ac69c86eaa2d7115c2298d3ca1070eac7bf4c59886e31628c6d169081a046482e4d518da212647b98c9b1bfa1b3c36f8e891aa20ed412186db1ede2da62b2855b1b993126396831b0da632fc3734dfd9bfa1a446fe8c4916d21b548c686e70eca1a3a624cb690daa06347a38b6901b61b526fecb690daa37f4624818921062da436a80db22d618c48689005219e1b6a802c6df16d21b548b59005096243346bb8dfd0da2424422b8c5d18be18c43728c491b761b9c0c48f47204e37b45ec86b51c8638d478585cf1d6243f2802cb690daa37f462481890232420e8418f489aef2da436a8dfd189206248b48f4916d2036c36a508396d2036c36a502d9cea1a4a6fecb690daa37f481680db210540b6373902d0d6a1b7a816cb690daa036c6fe8b690daa3d1c78b86929bfb2da40c686d49d633ac419f834b193637f27dbcfb7029d386e0c38e1b0dfe39c27f7c6d322d61b3c865912121c646e25eec48917b930266048fef0dba18c48b586cf0ec6434436f85ab1fe240cc79d86cd1a6a03d4018902d02a6369c3698b7d0d2632fc3738d77200a1b6c7de8f4509b641526bbcd7722d2046468b4c099fde1b74318916b0d9e18bc3b18c0920a21b540c386d30dbe40cc349904f1a46400480791151eca3d1436d8caf1ca5348e318916b0d9e40cc868905118121b540c38d23035e1b4c3b18693209e054c7968cbf0dce39d465581a90c5a47347f786dd0c5e3cec7b48d35200639a46738d77200a1b6c7de8f4509b6123423a4e698da61b447348d471ee539a636786491cd2192c8e78d5f218a09941318d8518ee1b346318caf00623e12801cf691aae32a2691c63122d61b7c8198d2320a2302436a81870da61d8c8e68693197e1b9c8018e170da2066473350038d9e02cc8018d4b00621b6c366835d1b1637747a184db08e6431419786031ec1385e318916b0d9e1d8c82886d50232) (ReplayFast.packedGroup 6 0x61c3698c9722523edc37291cd1a7944a6626868e9f6f061c36990cf0c0a197c86c86969cdb11c430a86db1d8a1b346ec86dd1d7642a4302860d1cda30047de8fb708a2326c89483c3067a3da479d8e85182e2fe48b58476a25344a40c38fc10da544a684a8e751ae9300621c8c0122521b9471c86d10dbe315c72491b1189a3c2c1758f830dcd46c636886e50d1e1a448d886b51cea1b5437390ff05d63d3469082af1ad244b470391d69c7344a471c8439086a10f421f8e490d2643947458e9d0db538e689486e51bf2276c71c843f11ce39345af90691cfa2364477890f23c23b5462b8421084e10945978b21087210d421e86df15821ad436186e723a236b412186db1446183c7908fe71d3a24243488d071f663c2c4ba896305d625bc4bd8eef1b3e3bb47748c871922336c48b8dc308e211dc7e08a51221a3aec63089a51c6e3eaa6d6c43f087244a43728435087a36b43488dc30dba3a4474e91229c7344a42108c571c7239247878e8b0db61b7c3078f838d6a323a787d0d11e1d38e621a84392252315c21e843f0dce38e47c18dc30db93e0e73486cd241e32d43728f830c1e440c64291311d3a451c34880f321a23a348c14e39886a10e489486e5087a10fc72c8d2920661b743668f830c1e440c6429131228e03cc74e869121a238e46d6906182a602a45be5147a27243448a38690977b1b343728c53048603cc5de4f83a1261b92787d0e50eca1a425f2cc6322222f9283dce4d20f544a636f86bf087210d43498c011a7a317c23b4c398dbe10947258c39225147ce24c8e3923e5305608b819d1ea937366d48dcc9aeb1a443b18692995747543b18caa9c3341447b84fcf9c2e3d847e74dcb9b961b52850c089214138ae55a8ab304c61b7c82386e6a03b3774621901c96ab0cfc225507ba0f61b42682ce7f1a0947a67818e4523d14276207909c980b268c48b8dd50da641f46508b87224e363c7408f031df2430c7828ecb223231a46028470a3d32e1c8f450a9a15237e43728fb30d821a3a854cdf90dca1b0485486d30dbe2d543688e2b1c3237e437284891aea305468886cd00e23c3c34786931f0618b46ed8e7521b219e426886dd20c2181423a8477036632bc8be8e9319c63df436d8efd223a072c7fb4f839f061a4a854c6df182a122468886cd21523ddc8be84711bb21b7423b80f301fa01c46fc86e51aea38ac70d81871c32134c3688155217204a434786930dce18b473a8c5f1d2a351c6c08f97180e41747af8bad1ab23eda7bbcdf90dca3c3c36f50a980e237e43728e8d1e1e1b7a60acdf90dca305436f4e77958239da60acc09236142e66fc90b89c0b3b147024e2b8912145a7dbce4919853ca636e8dd91e5142e63728489217133b68f28f00991b1b9c17590a49d6710346e14bdd9b1e39145c34df98dbe1b1c6fc4b7d96fa369a7dac4491cc245f47464f8389a2416a6fccdf90912145a6fccdf91f0639b47da818717ba1b4c2768eb30da232346764df9a2d237e468b4f839f6a40cc7c18fb702aa45f45b98e2b182a1b748549093193a3dda854c6e70dbe122470c8fb521522ffc7178c9b1e323ae42d290fb1f0e437c7888ebb221a113c14786d30da2360472585cd22e538be79d8e2f1a6a33fa60acdd91eef3ed47c18fb722fa12242384f839f061a3a5eecfb5091240cc7368bdd0a2e1b4c715818702aa3e0c3474fb39f0618c43724e399f0618c43724fbd9d8a1b3403880f51f793e3631f86411f193e0e2598e850c6e18e431884b31f0639b425690d11c72061c36990cb239a1a4c65f8e7509aa3ecc3688d4718793ece37386df1bc23c442e48c9b1ed13ace244851709aa1a4a71cc6370c72331436684b320123aec88686df23121b747c18e390912145c70c8eb32262424c7d98f7721521b4460a84fb084e351c5aa917f190a40b47fe8b7b23293ece2448f830a2e386466286cd0966462436e84b11d66424c7bb90a909761a4c7d984769c7318e47c18e6d1c723c4c3498e751886425464a8ffe9eef18c425890d1089e41747248e8b0db538e67c186930da218dc31c8f831cda12c473a8c43212a38e47bb90f31a8e3d4c62f90cc9eef3e0c73684ad1eee3dcc8138d331fb2029c8ba4e6d8daa122468b4c95984a1b7c64a8e6d1bc2358c7b44f839f061b5436386de9f0718c437284b3095a12c486886390c6e1a347c191c5232643ec14b81190dbe3d3472c8eb30d6a34cc36e86e71ab60bac7a783191aa2415c0c38db4a327471425984b11f0618dc31c8b2f0c621b9459090d111ce464c368897d1cb2331436e8a510d9a44c483d8dfb0dce395c8e881991e220bac7d391c11d9e3c2c36f8ac11f4644fc6408bb916ea46a447f91c89bf71ad436f5193965e18c459086df0d6a395c76791c523a21b9c3638ac10966402425684b11f061a3431b86390dca434472c8cc50dba29443669131232637ec7d38f4d172a34cc6a8846d1d2a36d426e81870dca44c4849824120be38346428f5d024e44e26dac6d3099e36d26a8c6df0d6a1b9c3638d511c22409c0ca8f7a9c2343347a94d51993633143668e590dba402475d86df195e3e0c0c38143028e1b4c7bd90cd08ee432c27f91bf18a6424c6a880a51c22109c21c8b691a5537ee64d86e5198a1b3489890091d7632bc7c18e49052a36a436d90331bf63ea44bd8199219a))) (q (ReplayFast.packedGroup 6 0x348436682c5059201c46ed8e6b226242cc07e8d830dba1b6c28f855f1e513fee8a08ffb1c8e446c84d844f23563cb46a586d10d1e196c3178f73077e02cc5cf83b90762396a84dd1411bf21b543688e472236352c7fd8ed7204e1a3c84d865b0c5e12947bf83bf016602ac5cb83b9010609048114e478da21084214868f0c5a47346344ffb8da232d403886cd1ff610a468886cd1d8a103c21b8e470d1e31448c24ffba28237e436a86d100e21b34762840f196a3fec2268d371dae0d041a28d4b204e1a3c36d8c270cb6090c3178f7f015a0ee484351418cbe198c34751599ca61afc36f4f838daa3d4c7e290271cb938668a586d0a1d737148754f1b9e363192613c6d3184e308c60f8e1908da3fa278dc6350a423c6a828c6d320a23e0a770cee10dc9409683890250da1345e33a908a9f7f3b147df4fbd9bb23ef436e51638cf61a428a5d14b22c619ec7d9869096b71b34098801702e22dbc6d3514ba2961b948b186310d1e1afc36f514ba2c6452c7d9869097db3ebc73e8cf91a2a3b544b98efb190e243476d896f1dde3b946488ee7194233c46798ee323ea327c5f68b5b19bd452e8a586d509121b7c3638d16a297458c36986730dce39d48a5915905d630fc36f914122ea1b1c1648ea2a2eb1a3c8ba8c9b1ed145068a08f4d0d7e1a3a8a5c6d30ce639d48ac8de10dce458c36981a305d6052409f82e305c239448a58deaa2c742a436a91631b36467c0918cab0da6061c0c78c9d21a20b847878b671cea1a425b3c6e705d61b4c7288b6722b1327636a8e1b193a468a655c67b1956422c36f4cab99562c8485489db12c6245c8938cad12e633dc36a8d9b233e048c828867b0d2243448b6818713463bec6438fd71f5e39f45c58df502a63c7c6ee86cd01ea239c67c91331c8a33c47ef890f1cde25bc7778ee519223b9c6798ee323ea35fc780915701fa376c0d79163165e335c36e8c27183e2fbc580910118ce0aac6db86db1d620bac6c0911505b61b7c5608d2f17653ac659786e7196e46c47584f1f9e3e32ac7854f1f8cf6422c36f4f0b9582335c6cd919f024642a436a867b0d2243445c58df502a641446ee86cd01fa376c8b1910118ce2c0459089db22da061c4d18963122e449c65689731fae3ebc73e80f511ce33e48998e4519e23f7c4878e6f12de3bbc7728c9119e63b8c8fa8d7f1e02455c67b8efb190e3b9c8be8b2f184e307c5f790c7196e0bac0cc8f0b216e3b5c36d8f1f089137d663f8cb5222232746fa4d9ba152458c1718d9b0d9a3b148d18d990da5468e36a81871ce232d48044d9ba2c60b8c85486d51c361b4c6cd8cd70dba458c36f90a90daa0b8c70d86d30cf644c4828807d1bb6072460f8c27195e468c80e86e705d62f347358d631ece32ac36e91391e222f2c0f98b8f1bfd407685486d522c60b8c70d86df0da619ec8d851a383321b9c35a91a2a33f42a436a8c7f18c6467c366901d0332063c37390912345467e85486d51d8a467c36981871bba40246218cb51b461a4280ed16305e242a436a901d0da6061c08f8e1b21a20b8478786911cea39446f58de122b2452e8a58bcea33f41447a2501d8cf61a448688cab1f75458e85486d522c61b4c36f901d21a21b9435f868ea03b061c8198e70a19b42a486686d4a2c732ac372516d82aa055c65a86ff193a3dc28c3c6b30d1d40d659786c30d7e1ad481a4df5a0a23dc2709c0331c2637d2729c6310d1d335e6118cd70da6394c36691870daa45b48b18cb5203a061c3488da3a1a239c28c3d1870dbe308c6d1901d233d394e72990a90da9394e66b86d30dbe394c6d98dd91992310c34890d11bda386a729d19f188633226d9ccd71d461b4a66bcc23183e335a6bfc8e723c93f7e47788f111ce3f7c5c34d49a17a318a8ebc4991906409c8eb8d490332063c37386751afd475e23091d69a93352424c8c83204e36cc729867518d63e426d9cc831b661b9c31b8e730dbd394e2068b611ca61b3465a84991906409c26f9007187a300431b917721521b9c7ab8f490dbe3fe462686dd225e44ac657846d19263cdc07a8e61186636c47b78541212530ce6198c311b25401e5b08c83200e35f26a4c40d16c2362c24c8c83204e35246a38c3d19b6357c32886e71aaa36ca5b0c49916c1336e24c902709d63e440ca86e70ca21a046348d7d19b5475e81384eb1f2219fc6354c83a1523d4a7fccd8b1ff2355c6418d7c9c0f3ecc4b14d698da6118433c90c8999337647a24fb998a23ee46644f838cf6366423690c8a3631ad43494c5788a2300473050838da2392c84186eaa2d730042284b5d91de243a66dc40d093e2d867d984b49a6f45a42448d3696db2db45b08da696cf2d9c5e7cbcf02e13b9e7738cdb16ba286a8b2d1e71ae2292452891d90dba28648858daf218e459271ccc931a9638e42284fb79a8e46061a6911a9adf35bc7424ed1a3da3b8c8fa8d711c56374c65991331da2430c8c04e87881a35f474350818daa061c84050ad9d8a103c6ee84db08f13cfe79f90710da144ae89590ac991711047364cd79bb2335a6adc97d02c625ea7e6cdd91f992fc641d8c9e989b37647a25129830e1b4c89491690eaa1234724868f0d26313433c86750dce2fc4862cd5f18d246148628c791bb21b3436e8d5b1916466416190b0a253061c3698c9722521b6c8e68f20a253) (q (ReplayFast.packedGroup 6 0x305c347862f20123a14654910d17f20f148228ead1916121c6078cea98131b7c35f8c090d1d434e86991fb1f0d322e2218c8aa1a7434c73e4de9a24237a2869d0d30da6326c6fe86cd199e1b9c8c38cbf0d6619d43168c8f1ef637e47688d331f1a18fc7448f2d1abe3df47c5809d204e37ca7bdc62d225218147368d5f22d23dec8ac4c8f8dce1b4c20391870c5a1acc8e68c8f1a7a18fc6fc4ccf8dbe434c3698ccf0d7e3fbc89490451cd93fbe6fe86cd21a61b4c35f90130dba0704347862d199e326c6fc8fef0066331c5be844f18b63f02663c68f0c5a1b4c8e68c09198d3fbe35f868f0c5e1b4c8e68e5322fa349c3238fee998f34cc2278cc71c2a3a9c2388cd1190632bc09981351e6d333e64d9169091a1d5436f86bf1ed230848e6868f199e18bc31691c318ca30dc6fc51c39c9218148624dfd9cd23b146fe50d3a1a639a47628dfca1a7434c36f8e53219d434e366823b21a63f4411f8be4a1a7386c7e88f9d18fe39f405386d11fa236ec7a386e7204e32fc869516ba2d20d348b54dcb9d96327a5ddc48d1a212f067c38bc117753e6688d8d371be53dee8138fb3200a3dec0bc8f9902ad3b462cd86411bf13d467678e569f9f3f3c7a85105a20a3b428b2d10522c92fb68828beca3af475c7a84ded9bda3d42894d1291ea142a68548dca9dc73b8c8e14c05a20a30127aad0a91ea930567a890a918293d4e8548f529e1b3c347a851f9a3f23d4287fd0ff1ea1390e7218f509aef44146bb50299ea242a48144fef9fde3d4264fd105193d31266248f509c37386c7a84e979d2e3d4273dd1051cf53f168548fc49fcb42a47f24e55a20a39526a1d1051a85397e72f8f509a773b8c69d508da20a42328e8cee323a1455e88291569da73b8c7694e41a20a39027cad1051f2932de7718cb6a37f46fc7a85011a0223d426ddd0a91b753c5678a8f50a25f44bc7a850e3a1c63d42753cea71ea1409e8138f50981b30347a85095a152425278bcf171ea1430e88290c29d9f3b8c7674ef9a20a3be27fdcded1ea137960ce8f50a02f06547a84dd782363d42847c1171ea12fde06e8f50988303647a84fb5835e3d427e8c1871ea145b60d58f509d57067c7a8508183523d4269bc1991ea135d68548f54a2b342a47a94f49a1523d227a3d0a91e8d2df608c8f50a2d745ac2244ef1993639f477886da9efb190c6fccdf91ef93d2e6fc8f4a9c5f0b8c372509385c21b926e6c2ef0dc9377617386e4a2830ba43724be3847a1b9288dc2eb0dc947a614b86e49c1709043724e7d84861b92643c28f0dc930ee61d86d097b739d45ed4c8d991a1b9271cc0311c71440688086e4a1ab0ab486a4fb998563ee2629cec518a53bb68828eed190d3bee8828efb190d365e8828d97190d3eb67d68e7c9f5f3ebc73e4ee9a20a3ba28edd10523b53bae8828eeaa3ef44148fb4ba58d861a3a680c6bf21a21a3a75ed1051d7a34046334b55884e2d52716cba91c5a2e941944bdd8dbe1ad47f54c2f8dbe158c89a8c2ea1d739d43494f979ea21b4c0ca8313018e3e5a61dc6db090e122c21d8445088e30f47b98501076a30ec799855b21d546166ec9184a1773b1485d4fd7a20a3be46bb8f031e7e3a047eb8bdc97e309847af4ee5a20a39343728ee512f642d47888241014e44ec5f84de1881a378262bc40d18ad47be88291eea31b3d44600918ca317462c3724d499f7638946a44ceba08a113a8fac62f21953b8e58f8df916413e867158fa0992341cc6314ee5a20a32b44b98da11dca32445af890d1db625bc6cf8ee323ea479c67b8d97190e3b9c6758e7d11b223bc48491f112d63c1c78091571ae228648fe920118223be470591e89fbf33c47ef4e538d7e394a882d0a913b53d4685486d49ccf362c7338bee9f931b947e48f50997f18bc8c34f838d7e302434751258d7e302434750f18d66394a801cbef23a540b633a91b09dd33ba46484b5d99f234544b98da11dde25f44b78e4d1db623645ae4ca79fe21b326f0c44f08523f026fcc6df1bf21afc36a8e530d1e434432d865f0cc218bc3168c09206637840aa8ca71e5a3614373902d0da6404c36e90030da23f1434990f11cea449484a50038da647346a3844f22d241448018f82a05b1b546e5916921e2370c36e9125205a42526c2cf2d0dbe3cec7b48c170d1e173c2e285bd1b0a400c8868ebb197e1b4c08f86d11c9644126f0c6df0d7e37e436a81870da632fc36f86bf1bf21b540c386d3239a1a3c60486611e763da460b862d0cbe37846a3911b17c64504366840f1bba0cec6e651418dbe1afc34791411812197c7298df90daa061c36991cd0c5a37846a3911b1a961b9c80986dd035e40cc86890931c5e0d140798b7d02a5404e6ec8c4d20aa136c3494e2f8dbe1afc34786611c5e424a6f0c6e70dbe1afc7298df90daa061c3699141035240cc34786611ed218bc86886d122960bac3498e751bc234842e49013055e381412086cd061e376c7e44fcfa04e066474b8fcea2831b7c8a086bf18121a3a8a0c6df0d7e45048ac8df90daa35d436981871a6e42046dd8f470dce409c755868f21a245b47428f2d02ee32d47e88fb507764252755ceab204e1b9c0c386df18822fdc88b908f1bae405a847c6d10cde43448478de49aeb35d46fc86d50d1e434436f8ffb22b239d433a8f170dce3b5c7aa82eb1a22) (ReplayFast.packedGroup 6 0x2e1c6c78e8112da3c1c780915714322fa4612900297d31b4c74490cb18ca2fa47a24def9fa21b4c33a86df0d6a1a4a648c6d1217a446c6484b918d1e1d943484fe39fc61b445c88def1e8e45646948e1b0d1e1a4473a87650dce446c05390a49c371b345c88f471fc61b448688fb31c36434436986df205a1b9c0538f109bdf3f8c36886df23633c5c69b91b10dcd373663391011b9a434434786911cea1d9478b8e6a9fc73f8c86986da9fc72e44653834d1fc637bc61086d3081e3e04822909d081a1b346429093027a049c63386df19931a3c35a86910dce39d46ee8cc89bdf43448224c219fc6329c1a68f810cf21a427f1cfe30d1e329c5c8916b22b2409c7a490d3014e1b7c87f86b50dce42a43698c211c92183c3038def1a663b046894c218dbe1b4c61085a7069a11242268427084a3f2c7b083bd16d2176c7998c19186a44847f48d990b7e2f645f086ea96d31b7c2d38f6f0ab62da47a28c711b893f2e21284270dbe169c1a68fcb1d0a0f145f0900117ae2da426090831d523dba7f1cb91194e45ac8ac90271e920d348688fb31fc6029c05086df21323ad40aa8bf30b4e113469981631e5a2dcc2138e5d17820ef479783a9074e388c6428bd717c2351c31a8c389d5330647994b9197221b444bd8ea921a61b6c1a68a231fa21b4c5978ca70dbe3d5486890930d22404433c86e71cae385c6ef8ecf0dba45a43aa8c4721d23edc63c8e4923313d5636f8b9112f61b4475490d314461b6c7e886d3165e329c7aa86e71cae3b3c62391811c92181c6af90551bb21b747f88bb11a4e45a48624ff19fe21b348588e491f0e028c7aa86e71fa21b4c642867922721a440798fb320c146067f890d30db6169c5c886d1069a3f443698ca72302109c21484251a8e357c33c8d6920aa1a445b48dd91f663ee2623c6d318422b044d18917224e32b476a88e720fa3ebc67c890d1db625d477d8da123b63b9c72688d911de24248f889711b3e47dc8f38ef5188e10445d891f320a2258c707915b183a30448ab8bef22dd3d567e8902d0da52e467e886d3172240b436f50b1990e0ab48584b918dce446c8968d371722434c36d834d194e1a447f890d11f661b348808f111e9a39240538f5505923c547c98bab172644446ed8c67190a3b648a9916a9723434c36d8fd10da6329c73a86750cf23c5c373911b225a39ac63c81211e422e447ed8099230210ac0b84b919fa21b4c33a8f171cea1b9c88d912d1cd63fc436690d30db62ee46908d1d0cf2329c76b8f5505923c5416682c51722434472c8ba917623172754d0d31d521b6a7dccfb91e61329e653909321a21b7c8f48b7c987b42740ac84b5187a35f25bec68f0d222df435a86e721521b4c82790330d1e2e945be86b50dce42a43698d530d9a00c48fc8da71c2e1b726d3cda716f246626a9c6911d8a483a653cb7d194e1b7c56089171fa21b4c8938cad1daa41f47d789a3165e354c36d8a2323d243ec86b8f4d172a382c7a98d5d2102029c052809f012e20ec4108ca119e23b847628fbf198a41fc60e8c1112c62f745f789730dce474476c8efb22363c2477f8ce112f62434737915b1b4225bc8ab91db1b3e47f48fb8d709dc33f44369907d1f5e33c46a991e91e9a34cc5ca90d7122e449c6568ed513462cbc36680f523f23b84368897b1eea3c248ae8eff1b2e140c4868e6f12121b9c8e8897523e236844b891db1b3e3b9c8fb8c3b12c6054c8ad915716da376462684cf20a92db636e8b6d23c530ee7d9840d22c61a4425a84d11afa30ec23b4ee1a3d23b848af86e71f6640427bac6cd23f203d436986d122ba10ac7ba4d5d9fa23d546ae8f1b0d99357636d86df1fa21b4c6ae831921ba1b9a78dcf55204e34cc36980f500e200c48fc81650da245742158f749ea7354c36d91e921ae4642653c6df16fa329c8f490fb219e3d247a98f4d0db6029c8138d331e361b9c69b90a90632390c3698d5d0dba1b348da8fb31d8245c278dc6b5212a39d43494ca7a1162e943618e751f6642548da8ca69c1f44847078f1a9f2f32c47cb50319e02455a843cec5210d434e86990d120622e9436f5031a1a6434434790310d7e1b7a818ce7d206133263738fd1202e41647354e598dbe1a4473a868f0d6a1b9c72c8cc91ec2385c3698fd1202e414c66e5031a0621b7a70bcdd90d22483e7b89054a06347ec818920f1bde258c67b90d3212638bc70b8f6117de39a43668cb521a21a3c35a90350dce428c88d91410da225ec89d8e4d1f5e389c46c89170d2234544b98da11dda358436989a51fa242a477b91db20b245a45be890d1dce319c4738edb11de25bc4848d9f158247c48fb896b1e0e3c048ab90c720b6300c6ec910917b5358686990d1206247ec6f78d330d1e1ad4373911b0da21a448498e690d9a3d8465a8d610cf238d47a28c4d0dba08547de8cc3177a2ec41558ec6a063434c868868f0dbe1ad4373903123f6462469490930dba1b3410a8071177a0aac15782dea39f3bac84f91571f4130268998c9e9ee3136c7a2519da33a3dc2869d0d30dbe1afc347862d0c5e16ac7b48c091fa244a43698df9184230dc8e78c65220e3862604c6df21a61afc2d5868f0c5e34a43668c091ed2401479d8e17237243847f58d6301fa03cc3738d811f9e3e4c8ac8d3322d239b46fc4f3b8dbe16ac35f8f3b1ed2)))) (q (q (ReplayFast.packedGroup 6 0x25d477d8e0716ba476c773883b1e2239348f68c991dd6479c7809157143242dc68486df15821b6c896913f1a6e3ad48948fb316de05c404a809702a6376c76b917d1eb21b3289fc6e71a6e452c8768b2f1cae3b3c735913f1cea318c8458c7718dd2dbe8df868f21a23ecc5b7903302a53c466f786e721a2462c7d986d1223634dc7888f4d1922321c89f8ed9024233628dfcdef0dce3f44369912720fa245c7f1883b194e239c36f86c3206a2c0456091bf1d221b348408a2322921b4485e911b21da44b47ef8411081a41ec4b18d429fbf37bc37386d11a6e3f8c88d9073225a42f47488b2f1cae3b3c48b8fd11076329c47384711b8632bc7ef8963027205246698df301363c427efc9a312fa1b4c893907d1f5e33e44868edb0da241c46508fdf121247c44b88d9f23ee32b476a89751df636848ed8ee71caa456c6b5905099a737bc37386d11a6e446c839912d217a1b3403881430272334c8178cd116f244fa8a4d1bf1d221b3484086db00e23f443698ca72292258c7038143081a3acc34884710dba3a7465787531fee378487bd12b21ed45268a491631fa2268c48b86d3224e32b476a8ca711ce41f47d78cf9121a3b6c4ba8efb1c9a2364477890923e225c477791db1dce3f8c41d91ed23ee479c77a86df0d8646fc74886cd21021b6c64b8ac1206a2cbc6f78e571d9e1b9c64c8f0122ae28648e992071d123f346b48f211a4e11247f98e0b17c6409460491e2a293458c36f91bf1d221b3484086db1bde1b9c7e886d31fc6329c5598ab51c562fbc87685cd0bb2176c2e985c921fa41fc2528e2f1a12382c85e90cb1ad2443475d8d33229242645f38e4b19463ccc7bc8d2709fe3f0a8b1cfd11346245c3699127195a3b5465388e720fa3ebc67c890d1db625d477d8e4d11b223bc48491f112e23bbc8ed8ee71fc620ec8f691f723ce3bd436f86c3237e3a44366908115822cbc6f78e571d9e1b9c8b18e0719323c048ab8ee5189a3f3487e8bef240d3b967e889a30da6449c48b8ca711ce3f8c41d907d1c9a47b48fb8cad1f5e33e44868edb12ea2364477890923e225c477791db23ce458c7038c991e02455c6b88a4921a23b5477d8ee71dea1b7c36191bf1d221b348408a230db62b045809035165e37bc72b8ecf0dce1b7452890b11dca2fbc87691d916b241fc68490bd194245746ee897b170e03cc75e4c999f5e393446c88ef121247c44b58f07193234344bd515d8dbe1b0c8b190d1237e3a4436686dd21621a347038fd11346245c3699127195a3b5465388e720fa3ebc67c890d1db625d477d8e4d11b223bc48491f112e23bbc8ed8ee71fc620ec8f691f723ce3bd48408a230db601c45609035165e37bc72b8ecf0dce45746a5846f2192332c74490fd1e7e30445f78ca122de47948184d4b9d76443465786dd122e449c6568ed511ce41f47d78cf9121a3b6c4ba8efb1c9a2364477890923e225c477791db1dce47b48fb847708aa1184651833f1a9638dc7c28ee5204a455c6508ceca2c746fc74886cd21021b6c0388fd10da6325c65386911c2e19e490786dd1e4232bc8b189630286103482f8ca31eae44ac7fb51638dbe3f443698e170dba46fc74886cd1c9a458c79f8c252162245c8938ca711ce41f47f1883b19422e1c6c78e8114a2268c6568ed51f5e33e44868edb12ea3bec46c88ef121247c44b88eef23b63b9c8f691f723ce3bd48408a230db62b0481a8def0dce479478091571ae229248ec8ee515662ad45f790ed0b9242f4865897b17d63c0c7658ef9218632245228e769dcb462c77290c7239644e2612cfd10da641f47f1883b1942268c48b9127195a3b5465388e71f5e33e44868edb12ea3bec46c88ef121247c44b88eef23b63b9c8f691f70dbe1b0c8df8e910d9a42045118ac1160240d45978def1cae3b3c3738e2f212605248768963193e47948e591331e0241468ab901aa10301c47e886d3219e43440a0869118a6483a8dfcfd10da646fc86790d1028a05043488c53241d46fe56086df0d8640d45978def1cae3b3c3738fd11346245c3699127195a3b5465388e720fa3ebc67c890d1db625d477d8fe310761b6c51191bf210241446128c2318fa30445f78f3f19c2328467888ef121247c44b88eef23b6286c5188ef51b9639348f68b8723ee363c7ea916f1d0225ec8ab896d22363c048968e791b22258c7038cc50d22472c73a8e6a9b9742046f786e71fa21b4c893907d122e3f8c41d8ca711ce1b44648911b225a44fc6b581211a8637cc4b1809702923ad2828cca71fc620ec7e88def0dce2cbc72b8ecf0dbe2b048df8a230db640d4369912720fa268c48b88e71d123efc865912f189a443452890510da2452c83890bd18ca35f48768beb12c6372a828c6d32196121c24589a3224e32b476a907d1f5e33e44868edb12ea3bec726905123da3cfc5f48c651afa47dc650850117d6258c8f28e651d962d747808ce1142e359c8ed9157145a3be48f38a4919123c1477a9088a37f45a436189a3122e1b4c89388e720fa3b5c8df8d370da225ec72691ed23ee400a7eacfaf11b223bc48491f1195a3b5467c890d1db625d477d8da123b63b9c8f38ef514461b6c6088fd522de32848ab8b871a71400e369912720fa3ebc46c88ef121247c44d18cad19f2243476d89751b42476c8f38ed51df63b9c8288f3f1942) (q (ReplayFast.packedGroup 6 0x42a436886d323ae2d84691920e9f773ecc34786df0d221ad43738dc31bb245a482a90a91ee21b4a85ad0cf0db5427684e90cf216a1b6a84ed09d0dce43445c850b5a13a1b9c65388e712fa39345af8fe3107625ec85a8fad11b223bc4878def1f76440448b8d151db63b544ba90bd12c638944b78b5d1dda392465a81551ce2356c09086d31346342475a8f4d225a41f489391db0dbe2b046318ef105a6319c6508cf319323b9c8238a51160241dc8f78b2f196d32d66f790bd1c9245a4822909d0dce329c65a807121761b341a284491d7214fc6de4e4992f625f47a4915902ce057c75a809f02a942f684e86e71f662e4284ec97b213a42f436d509da236430285ecdef12f634dc7e2911b217a1b4c08f909d225a39248688691172239d469090cd1ca20acc65850bd9bde25ec69b90331e8e3f148b4911b217a44b472490d11f7e1a445c88c7d1cea42b470b8c8d1a3a348473586cd0dba029404b82cd058a2d6c89e4e499bde25ec7e291691a6e446c65390451e9a370c72482c905a20b3c22483450d9a38b46a48fb30d222e4473a8f149c5b38b45d48baf06513efe6f7897b1a6e3efc36690331f8a452c4be8691172239d474390a69bdf3f8c41d8ca711ce3f4459789170da6268c83e91271f5e32b467c8ed5121a3b6c4ba8efb1bde1b9c72b8ecf237e31ec8ce86db144646243488e750cf22b047038dd523da2364477890923e247dc4b886df1dde2e9482591db0d9a3b9c8f380711dea307c4be897b216a446c69b912d1a3a39ac6908c792396048415c8c691b2a44644b68a171b2228b47809157240e284c55a8e2b1ba628a41348f1d1c2e05c436e8a51020e2d6c769802f20cd307e8c491bf1fa21b4c6c591890d1e1b7c81a91bf233a1b6c8258ba51fa2268c3699127122e329c4738fe3107641f434886791c0e37548f691f71f5e23644778ac1144631ec60f8b2f1bde395c76786e722b6455c86d8c4b17c637c286dd1ed23ee32b47d78cf9121a3b6c4ba88d911de24248f889711dde476c8f38d7114923b5477d8ee71dea436c8998c9f1aee44146448c6c9be3462434786df206a2e947e889a30da6449c48b8ca711ce3f8c41d907d0d2219e48df919d0db6381c6ea91ed23ee2b0463d8b2f1bde395c76786e71be245046254d8b8d22258c2068d8b1add312e6e989a3122e1b4c8938cad1daa41f47d78cf9121a3b6c4ba8efb1baa2364477890923e225c477791db1dce456c73d91571896101c8c291e29be337bc37391bf18f6374c7e889a3122e1b4c8938cad1daa329c473907d1f5e33e44868edb12ea3bec8c486910cf2467436d8e071baa2364477890923e225c477791db1dce1b7c5d28b011fc620ec8f691f71582288c5978e571d9e3ad46f8814912c6456c73d9157189631e420391852035381e307841117f9462656091bf185a467436d8def165e1b7c8c48e0723a240d489a4e07a33a1b6c7e889a30da641f47d78917194e239c7038b5d23b6449c7f1883b1e2239348f68c991dd6479c78091571ae232b476a8cf9121a3b6c4ba8efb1dce46fc6168c2b217601c46f786e721a2462c6148fb3144631ec60f8c1d0dba29447d091e3216232cc52491d90dbe449c6568ed520fa3ebc67c890d1db625d477d8b5d23b63b9c77a8b2f23223efc8998c9f1ace441477c897b1912376c7698daf1b9942ee366840f217546768df8fd10da6433c868814502821a44629919d2102339c36651bf8dbe2b048df868f21a23f8c8678def0dce42dc88d897b1fa21b4c8938917194e239c41d907d1e2239348f68e0719323bac4d18f0122ae28646b88cad1daa3ebc67c890d1db625d477d8b5d23b63b9c8f38b2f1b1a474490090e31e7d48065118a491dea381c893907d19422e1c6c78e811e063be46449201148a2acc55a8bef1a1e39dc2e085c92186421c7658beb219536368df868f21a23f8c65388e710762cbc7e886d3134637bc70386e723163c44726907d1f5e245c5ae91db224e47b464c8eeb23ce3c048ab8d71143242dc88d897b1b1a433c36d8a23204a382c7578c871a6644a472b8ecf091a2eec79182d321c63cfc5ab8ab3156a2fbc62485d3183643f42528d75225e30bc8868ebb1aae392c7b94b57a0fa3ebc48b8b5d23b6479c6b88a49224e32845c38d8f1d023c0c77c8c89148a343c6c68a19195a3b5467c890d1db625d477d8ee724022d5c8a78f05218644648e58fcd22ca3f22812ca49224e41f47d788d911de242448b8cad1daa33e44868edb12ea3bec5ae91db1dce395c76786e7204a43b46508b871b1e3a047818ef91912480469d8a4516ae12345dd8d0f229e3c14861911922663f348468c62a16f3f443699127122e329c4738fe3107641f48df868f1e2239348f68e0719323bac4d18f0122ae28647d78b5d23b6479c6568ed519f2243476d89751df63b9c8688def0dce2cbc85b8d091d6a3d3436d90250dbe2b0464d8ca1170e363c740913f12f63c0c77c8d3b2116158c1658e751ed643e47ad513f9fc646fc34790d10dbe42dc8968ac11a123f443699127122e329c473883b20fa3c4472691ed1c0e326477589a31e02455c50c8faf16ba476c8f38cad1daa33e44868edb12ea3bec7738def0dce462c89f81211bde1b9c7f191bf0d1e43448c58fd11346245c3699127195a3b5465388e720fa3ebc67c890d1db6) (ReplayFast.packedGroup 6 0x370c82d8c5f1a4d472e8e58cdf1b022fc27eac8e71af23ebc67c89171a2a393446c88ef121e3b6c4ba8ed51b423bb48ed8ee715822e4459791d11cae3b3c7158c7f224e385c8f68fd50dba294481091ef1932258c6c58dc89e8f3ecc8688b91165e2e948e88e571d9e1a4448b90371c5635e45c68b8918fe38bc84e8def1fc620ec65388e71e8e3d246dd9029181a45a436989a30da2449c64b8e4d23da47dc7938ac11f5e33e448b8d151daa268c6cb86d3224e243476d89751b42476c7738e4d11b223bc8b48fd51d0e258c8ad8e7b22ae31147e691e29e4f3f8c73e8f26974b3ecc8688ba50dbd40de84e8ca711ce3f8c41d8fb31c5e40dc7d68bb7027e434434786df0d6a1b9c78e8e4d11b223bc67c890f1d6639bc83e8ca1170e34144b88d9f23aa405c4d191f709323a5c87f90271bde33143668b2f1cae3b3c5d28ac1029a052c48b840d224e30f480a8b611f7630046a38e671afa1b747ab8c7d1faa44ac6318e7d00662d946d251d5a0fa39347d98b2f21a21a3c36f86b51cae3b3c3738ba5158205340a5909d1bde3f8c41d8ca711ce4564206891716c21a448ea91271cce35f46f690cd18a6137c4d191f71fa93ace6f78fb321a22edc36f8e2f027e1a3c35a86e71e3a3314366814d0296424c3699017215245a420686911d6611dc71c8e751bda410c36e8e1d18a63cdc74a90f70db53c763688f1d1f312ede7d990d1212638bc6f78b910d221b9c73a8bb70da6405c85486df1c3a45a48198e910d9a41646648b991962318c866917d223d2ede7d990d1176e385c36e4bb79f66434470b8bb712c63f8c41d8fb31c5e40dc7d68ca711ce245c5ae909d19f2449c4868edb12de367c774907d1942479477591e71a2a25cc67b8eed1dce33c44778b2f21a22e4437386911bde29448208f471e9240a460a8dbb1d5645a46eb86d11346456c7488e4d22ae1b345c38d7100e2363c7408f031df2322485090671e19428601690a1016541065288963194e239c7f1883b1f5a33e448b8d1512e633dc5ae8eed213a449c4868edb12de367c7748ee720fa32848f28eeb23ce3bd47d990d123aa2e443738691165e424c7178def18822fdc820920f20661b7c56091d11d8a2ef43668a231bca423c78b86d11c9a2e1c84f9157220a268c82c8cc918cd44168f38d71149247648828f949bcb329c4738fe310763eb483e8ca119e223bc8938fb321a247545c886e7122e38bc84e8def22b242a47e28de51346456c36891571c9a2fb486d8dd2976f258c65388e71fc620ec7d98e2f206e3eb467c89171a2a25cc67b8b5d1dda4274893890d1db625bc6cf8ee91dce41f465091e51dd6479c77a8cf111de2cbc8688b911cae3b3c37390931bde2edc5dc913321523f148208ac11346456c3688e171602455c72686dd14a235c45c38a4923b23af2899c963194e239c7f1883b1f6638bc81b8fad19f2245c68a897319ee2d74776909d224e243476d896f1b3e3ba4773907d1942479477591e71dea43443488679172239d4373868f212637bc8b48dd7211e3a4436680711e2e1b447268b871b1e427c74091571e0635c452491331d56405c8b689a31df232245228d0f1f361b746e18dd919aa104479580330db6288c6028e77206a1b7a7cdcc891d221b3437382af165e36bc1558f9b14a23c367868ee29f37370c82d8cd508c63cac7cd802d20f144ce48b90371f5a41f4650912723ca33e44868edb12de367c7758b87213e455c6b88bb916ba3ba48f38d1512e633dc7768ee7165e2e648208e1718c61b7452891331b5e35dc6448ee29e2f39d478b90a69f6737bc7f186df1f661b9c35a90ea9f673f8c6f790eb165e1b7c5608fb30d6a3d427d9cfe31bde3ecc83f86cd219e288c038814f01e603f489c90eb206a1b0c4b18917194e239c8c590170da641f47d78b5d1a6e1b44726883b224e47b47748c991dd6479c4d18f0122ae35c45248cf7213a365c7738ef51f3a3a5c813917d216a415423b8dd914a2431c80191d918f6441285ad07f0d9a3ecc6f78fe300e2053c07980fd216a44e486790eb206a258c67b909d2316405c4d18d97122e329c47386d320fa3ebc5ae8d370da2393441d912723da3ba47738c991dd6409c7ce901522fa40246e18a511d7540263618e4d0da642747f1883b194e239c23690091ee2400c61686909d77245c47386d320fa3ebc5ae8ee9224e370c75d8daf0db9462e83f86cd1f6637bc7f18071029e03f4079917d122e258c67b90b5213a20ec65388e722b23d1c8b48c4117ee370c36f8ac10dba29448479043219a43ac35a90350dce462c6c091391db2321488582ab1b5e44247268cad16be25cc4868da11db63bb44b78d9f1dd23b9c75d83111ebe3e6c0f58b8503e22f943748e0b039200b40578b531e713aee2388ebb221a245c47386d3134641f422a8ca319320cfc71b91eea0ff37bc83f8d2d22b141fe6538fe31bde2b0436f8ec5219e245c7d98963213a20ec4738d1122d2122c2439009206641fc673815517de3cb48d886d11c9a43ac35a90350dce3a5c8548f3f1c8143ae87590949f673ecc8228e750d2141167d9868f0dbe1a446f790450d6a42d465391d722d23fec78a90cd221a3aec3688c5f20be463462b8bfd1eae36a45aa85430a823dbc61f917f18ca35f424e84b4a3af3ecc34786df0d221ad43738def1f8a))) (q (ReplayFast.packedGroup 5 0x29148ec8a3b147240846d78e7703d207d470951079f661b7c35f868f0c5e42a46fc864b0c9218b47b491f51cbe441c8e68e151a4e357c61f8fd318d1480e90191290da1480e6fc8fb30dbe1afc347862d21521924901848d192d44a68948d110d9944a65d28d371bf234cc8948fb30dbe1afc347862d21a242a472980711bb6345c246908b1cea325c6dc8d209bf344a46fc8fb29b732e946dc8f2305960b1c6c090b30db5384e5118e131ada00cc85790d517ee02bc8ee908f1cc544a67d986df0d7e1a3c868861522521b6c86990ea9bf337e43b18f4a9a2312346884e539f66394c36f50a98dbe1b4c72fce5f1fa33ecc35f8fd121d5397e7d986bf0d1e434472f8ba5224a434c854916b0db52e967d986e7174a39d436f86b9197e43c468086750da63f447f285ab1b0a40cc0aa4ba58dbe1b9c7d986b90d253ece7d990d1174a2e443734ba59f6643443488ba51a223b148b490a9241e1b4a5d2cfb321a22e445978ba523a2329c47390371af23ebc67c89171a2a3b543488e75171a2e248498e2f213a37bc3668f4718822fdc5608fc51c9a2364477890f1db625d46d08eed1dd6395c73e90a323f645a4847916d239639145c38e7f23e225c46cf8ee91dce3f8c36989a51dee363c740896d1e0e3c048ab91e320b63e5c6264fe3994e239c81b8d791f5e33e448b8d151c9a2364477890f1db625d476a909d1b423bb473f91f112e2367c7748ee71f6643447f1883b224e385c8ea89631932473a8fdcba50d9a3d1c7e28eeb1cae47ec8608fb321a237bc8ac90a91c861b4c70b86dc9dd71b347a38fc51c9a245c81b8d791fc620ec65388e71dd642a436989a3224e47b48fb4eeb922e329c47390371af23ebc67c86cd1e8e3f1472688d911de243c76d8bf718823ecc86886911cea2e44849909d211e45b48e58e45170e39fc8f889711b3e47dc77589a51e0e47544b1896a9f8b3ecc86886911cea2e448498def0da234dc7e2911b191a39ac6908097177236aa72bcfe30d9a3d1c5608bf718823ecc8688b91165e2e948e88ca711ce40dc6bc8faf19f2245c68a8ed50d2239d4849909d1076393446c88ef121e3b6c4ba8da11dda395c4d289a3224e385c80b90a923da423c77491d523963b9c7d089631c8a455c64c8b87213d395e65388e7206e35e47d78cf9122e345472688d911de243c76d89751daa42746d08eed0db63f8c3668f4715822fdc6208fb321a22e445978ba523a2395c76786911cea38ac5c68b8918fe424c717883b23b63b9c7ea86d3202e42a48b4908f239639145c392071cfe48148ab8f011e0e25b47408d8f1b3a347c7038f3ea40f479c77a91e3240e) (q (ReplayFast.packedGroup 3 0x18b42d286db0b26326c5d28071224a3f44369900f23ea404c7a28caf18a645f407980fd198612348458449180e19ec86c8f6d207e2ed4607842d18b2445c6e285d717ce31c2661c6db0dba070466182151b020a2463382ab1d923e247da8bd12129394e729896319ee2cbc5d28fb3215241f47d786df0d7e1a3c868862d0c5e37e46999203220e1b444be914b1a6e41c483989171cbe449c8e68cad134637544b98efb1c4e23646d0890d23b63b6c773896f1b3e47dc8f38ef51ed23e0c8099033186e1a9c47386dd14a23a246328e0523ea47444778de90d9a2fac8ad883b1bb63b2c8ab8fd7218635c46448a491dc6) (ReplayFast.packedGroup 1 0xdbe394c7d98c9b1d261b346dd8f650da536ee64d8dbb1749326e7298fb30b56326c3668f651fa21b4a64dcfb31ca616ac35f868f0cba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000100010000000110022010000000110020001000000000120100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000100010000000110022010000000110020001000000000120100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000100010000000110022010000000110020001000000000120100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 53, 56, 96, 113, 124, 128, 160, 169, 173, 184, 188, 220, 236, 253] 0x2000100010000000110022010000000110020001000000000120100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

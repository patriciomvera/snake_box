import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744c895) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b23544c859)) (.fork (leaf 0x20220438841) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xde19c27847)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14227c4d897) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12581a)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1d439855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xcb58f240)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239462865)) (.fork (leaf 0x13e2444788b) (leaf 0x115623444))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844e899) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1288a0)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61d439863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x6704e)) (.fork (leaf 0x1d22e454889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1422644b889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23746a89d)) (.fork (leaf 0x19623445883) (leaf 0x110619430))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457831) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdfdb836e)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43b875) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2744d81d) (leaf 0x140850))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1de3a473867)) (.fork (leaf 0x1a228448889) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb355f2bc)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12a824)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x85)) (.fork (leaf 0x1622a453889) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc05792f0)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15224444809) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56831) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2844f81f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xdcdb2362)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b44682d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xcf597242)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1762dc59893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16629451883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc838e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc758730c)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e22c456831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e891) (leaf 0x146685286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe2dbe37a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021f43683d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2744681d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd65a5348)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11b806)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ca2d452825) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12b826)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c69893)) (.fork (leaf 0x1de1bc2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2dc53827) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2644b893) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11d80a)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14624c41803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2844f88f) (leaf 0x142854))) (.fork (.fork (leaf 0xea19422825) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda1341680d)) (.fork (leaf 0x1622b45588d) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10915f) (leaf 0xcd593242)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da39452865)) (.fork (leaf 0x15e27c4780f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844e891) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61cc31853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2b45588b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1b22644a889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11f88e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19626c45883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c456891) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe0dba372)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43a839) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2c45788f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd4da2246)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c63867)) (.fork (leaf 0x16625449883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5563234)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0xeddd4254)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba35469855)) (.fork (leaf 0x1021c428831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x5702e)) (.fork (leaf 0x1722a452889) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11e88c)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1922a444809) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xdedb624c)) (leaf 0x1101bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0x131832))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd159b244)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14224446889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb155b2b4)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x112a23)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xe9dcc252)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x120890)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2444680d) (leaf 0x114621440))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822844f899) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe3dc037e)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3b85f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1418d2))) (.fork (.fork (leaf 0x101163) (leaf 0xd85a9248)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 6] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 94] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c698c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x17a1f41e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbd5732e4)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63746d85b)) (.fork (leaf 0x14622c41803) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba16c2684b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2844f897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d439855) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x121812)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da394628a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744c821) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xe65c5250)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 62, 94] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61dc39863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6b056)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1b22644b889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc4d82302)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15623c45883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xe05b9370)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43b839) (leaf 0x106605408))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2844e895) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe619431823) (leaf 0x123896)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3a473867)) (.fork (leaf 0x340580a012223846010) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb4561234)) (leaf 0x1ea2f45a8b3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xecdd2254)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021c437831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x87)) (.fork (leaf 0x1d22a453889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc157b2f4)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15226444809) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1d239434865)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4d897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xdd5b3364)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ee1dc39837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x122894)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16224447889) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16629c51883) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1298a2)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f63bc758cb)) (.fork (leaf 0x13e2744d88b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc8589310)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2023846f8d9)) (.fork (leaf 0x13a2344580d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x10e1b1) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x144858))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe35bf37c)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e29c4782f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x124898)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce31c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb8569236)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xf05d9256)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635c69893)) (.fork (leaf 0x108a0f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10a13d) (leaf 0x20238460881)) (.fork (leaf 0x1111a7) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbf57723a)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f636c6985b)) (.fork (leaf 0x18628c41803) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4781f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c69897)) (.fork (leaf 0xf21dc33837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xba1540e815)) (.fork (leaf 0x15a2ac5288d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xce595242)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10d18f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1e62d459893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe75c738c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3746a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2b45582b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b22844c889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc6d8623e)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e22c456891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe25bd24e)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23646b899)) (.fork (leaf 0x102a03) (leaf 0x132834))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd5da4246)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1a626c49883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6565234)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xee5d53a8)) (leaf 0x3a0380688ce19832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 17 6 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa34c62855)) (.fork (leaf 0xee1d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5b036)) (.fork (leaf 0x1722c454889) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13623445883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c457891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xdf5b736c)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x106a0b) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a224446889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb255d2b8)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023e4748d9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xeadce252)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439855) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5588b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762744d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xca58d240)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f891) (leaf 0x148689510))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xe45c1380)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3783f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xd95ab248)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148860))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xf25dd256)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635469893)) (.fork (leaf 0xde19c2782f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125643274))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xbcd722e2)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x12622c41803) (leaf 0x133836))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xa213c2684b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4b88f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12589a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xea1cc32855) (leaf 0x130830))) (.fork (.fork (leaf 0xca12422843) (leaf 0x19222424809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xcbd9031e)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239452865)) (.fork (leaf 0x15e2444788b) (leaf 0x13683c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762d459893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e899) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xe5dc4250)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61d439853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x6a054)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1722644b889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc4581300)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13623c45883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe05b924c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x106605262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc5588f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422744a88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe619431843) (leaf 0x123816)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a22c448889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11a804)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12a8a4)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c69893)) (.fork (leaf 0x1021c437851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7)) (.fork (leaf 0x1722a453889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc0d7a2f2)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19224444809) (leaf 0x10de14426))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c4578a9) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xee1cc33837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2b44682d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x122814)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14224447889) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1be36c6b8d3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15629c51883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x129822)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45588b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13e2744d893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc7d8830e)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15a2744688b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da394568a5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe35bf24e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f42e83d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x124818)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c53867)) (.fork (leaf 0x13a2644a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb7d68236)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x12b8a6)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c698c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10613d) (leaf 0x2023f470881)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c72869)) (.fork (leaf 0x16e2644b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x11d88a)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b634c6585b)) (.fork (leaf 0x18624c41803) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba16c2a853)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2844f88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xdc5b124a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2b4558a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10aa13) (leaf 0xcdd94242)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ca31452865)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x16a2cc51833) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227448821) (leaf 0x1458da))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe75c7250)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1722844c889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc658523e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1962ac45883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822c456831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145683504))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12781e)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2bc558a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1422744681d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd55a3246)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c53867)) (.fork (leaf 0x16625c49883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb5d64234)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xee5d5254)) (leaf 0x3a03c0700d119c33048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 17 6 (by decide))⟩,(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x5a034)) (.fork (leaf 0x1d22a452889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13c848))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x11e23445883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c457831) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xdf5b724c)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1422744d895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd1d9c244)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16224446889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xea5cd252)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc9d8c240)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15a2744680d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1622bc568ab)) (.fork (leaf 0x16e2d459893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c22844f899) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe45c124e)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3785f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63d479873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d673282))) (.fork (.fork (leaf 0x107163) (leaf 0xd8daa248)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb9d6c236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xf1ddc256)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2744a815) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xbdd742e6)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be36c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4b81f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdbdb024a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1d432855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x121892)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1762d459833) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e891) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5388)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b235462855)) (.fork (leaf 0x1e61dc39853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x79072)) (.fork (leaf 0x1762bc568ab) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1722644a889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11f80e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623c45883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b454831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe0dba24c)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e43a859) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5382f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd45a1246)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c638a7)) (.fork (leaf 0x12e25449883) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb4d62234)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xed5d3254)) (leaf 0x394368670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021c436851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5602c)) (.fork (leaf 0x1622a452889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x19226444809) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc54831) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12681c)) (leaf 0x37c3f8600bf1742d85703e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1dc33837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a224447889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb0d5a2b2)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1662ac51883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe95cb252)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x17627c4e89b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x120810)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023846e8d9)) (.fork (leaf 0x15a2744888d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4e821) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe3dc024e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23646b859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141852))) (.fork (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0xd7da8248)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xf0dda256)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c69853)) (.fork (leaf 0x10a16f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x5)) (.fork (leaf 0x15229c52889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbfd782ee)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f636c6585b)) (.fork (leaf 0x13224444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x20238440861)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2c45688d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e26c4581b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xced96242)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15629451883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xe7dc8250)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa3144a855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc758723e)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13a2444688b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b448831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4e899) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe2dbe24e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646b859)) (.fork (leaf 0x1021f43a83d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd5da4346)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c638a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x139842))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb6d66234)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc758db)) (.fork (leaf 0x16a2b452825) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xeedd63aa)) (leaf 0x1121d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 39 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea35469895)) (.fork (leaf 0xea1cc31833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x6604c)) (.fork (leaf 0x1d22c454889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x13225c4a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc357f2fc)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15623445883) (leaf 0x110619268))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc48831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x143856))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdfdb824c)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x108177) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd259d338)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16228448889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb2d5e2ba)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14685c))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0xeb5cf252)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b62744d893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xcad8e240)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x10f18d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e2d459833) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f891) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x128820)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2744c895) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbbd702de)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x12c828)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c42ec4473944a1f24429447190b62b2c42c446f944a271c3fa885288db06b409681e688d70d9c234c4530859115622a89d714391186431846088cf0cb418a8465859e0b4411c4463888a20dc230c8670485117e50e845300f701ec0dc445d8d0a2adc33f445b86ba26d422744599372269c21a444f8f6e241c46844498fe61fdc11d4445944620cc105883688630b1c1618238884309cc1bd42cd859a0b2c11c441985660ae412044179d823b421a6c34d19f510561a68cf888270d3467b4411869a33d2207c34d19e50a8e1518c0a881b0a8c604440b8546301a204c2a31809101e1518c0285b70b6c5fe440585b62fea1fdc2db17f10fde16d8bf687e70b6c5fa42dd85ba2f7a1f8c2dd17b90fbe16e8bda87d30b745ec43df85ba2f5a1d3c00b179d0e8e17a8b7c87430bd45bd439d85ea2de21cbc2f516ed0e5616a8b5a85bf0b7c5a5439385be2d22170c2e116790bee1708b3a85532cb417d82a9163d0e3617d8b1a80fb284c03e43838fea28921bdc32506290de62fd868286ef1a242f3865c86eb16f42df8a3280b7016c11c43519a1a343c1a7c7cb14490d36677800119e10d263028716868f01b4033434593de251a014ca1f050e00a4147433d942e197454f865a86732d4c5aa830d8a0e286a173c51d14490b765e9825d17a90b6e5f88bf30c0d0b065f08a6317c50a966068c0f023b047450b862c85472ffc1308c0085332f045df8a5d172d02fe05f8baa8017002c5dd8bab0542002c17982f517760a645b68b7d171e002c17a82d517760a645de8ba3174a2e5c5c58b7b061a2daa150cb8114b62e0a14ccbab16c629445b2400b86720a8c17a8b7f05e62dc41738b6105be2d4416e82a1054a0b0416d829900163b3c7668ae08017002c577429985322bf216dc2db160d0b061608b14854b0a9459242a185422cd216ec2dd16850a8e17a82f305aa0b7c1708b93172a2e0c5be8b6d16de2d945ae8b4b167a0cf415482a3163a2c7c58c8b0d02062c2a19ecb2d0b262ca219cc2f505e60b545d38ba9172e0c045c78b7d16de0c365ad8b53149e2d52180cb971702295c5c142fb85f62c241298b0a85f70a8c58642f596e6097c5ba42f385aa0b9c5af42d585e60bd416a82a905462cbc5988b29163a2c7c58c8b0d02022c2a17ac2e1167d0bce16f8b4c85cf0b9c17082dd16810b9e16f8b4e85c32cdc0018b3885bf2d1412d8b4685bb0a8416a8b3285430a941508b22854b0b041528b1285830b6c1608b0485b70b6c16e8ecd1d962b7a16ec00b15d90b6e14c8afa85ab0a841548b2085430a941508b10854b0b041528b0285830b0416a8ecb1d922b7216ac00b15d50b0614c8af885530a841518b0e85430a941508b00854b0a941548ec91d8e2b6a154c00b15d10a9614c8af685470a8457f82a3054a3b147618ad6854b002c57242a385322bca150c2a105463b1c7628ad88547002c57342a195ea0a665098af08017283c571400980122a74005429380122a6c005428380122a64005427180122a5c005426380122a3c0054007801229ec0054005800a290c0034261800a2904003425f800a28fc0034003800a28f40034001800228ec001425d800228e4001425b800228dc0014253800228d40014243942a284451742419426283c516423b942228545154239941e284c5144237940e002a11aca01001508ce4fe800a846325dc005422f92ea002a116c973001508ae45b800a845322d400542278fba001a112c7db000d087e3ec800684171f5c00342058faa001a0ffc7d3000d07e63e8800683bb1f3c00341db8f9a001a0ebc7ad000507563d5800283a71e9c00141cd8f3e002a0e3c79d0015070e3108006836f187c00341b18c3a001a0cfc61b000d067630c80068337185c00341998c2a001a0c6c613000d062e3088006830f183c00341798baa000a0bbc5cd000505d6297800682e714b400341718a56001a0b7c527000d05b6292800682d7148c00341698a42001a0b3c51f000d0596277800282c713b4001416189d6000a0afc4e1000d056e26f800682a71374003414789b6001a09fc4d9000d04e626a8006826f134c003413189a2001a091c4ab0005044e25480028213129c0014107894a000a082c4a10005040e24e80028203126c00140ff800e126400240fd800e125c00240fb800e125400240f9800e124c00240f7800e124400240eb800e123c00240e18006123400040df8006122c00040dd8006122400040db8006121c00040d78006121400040cd8006120c00040cb88fa0022064c47b0011031e23b8008818b11cc00440c388c60022054c4610011024e20c800881231054004408f88260022046c34f0011022e1a6800881130984002408784be0012042c23b0001020e11c8000810308d4000407584660002039c22b001101c6114800880cb089c004406382120012030c1030009017e080800480bb0334000405b8196000202cc0c90001015e062800080ab024c0024053811a0012028c08b0009010e04280048083018c000403f80c20002015c05f000100a602b8004804f0154002402580560002011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x287a32dc65b142d195632a8a168cbb197450b46578cae285a3d3c29314090ac61588a20854f0a9c51047a590b228923d0c85314491e7e4c78a268f3b264c513479b8012282239ec98b144d1bce3798a1a8d972654513447f9322289a238c98d144d10be2178a2687df11c4512439d84b613c2170c00908fd0a8612e86cb034a17642ff8a1c807700ec50f409b87de026c5e48bbf0b6e2f0204dc73d073a2eac150839d17561cf404d82e1173a2e141cb85cb06720e4c17d86b5071a2c5c5238b1885432e5c5cd82a105c1026e5c0809b17051e6610b81f28f2f36d42b18db6829f053c50b47958ebe14142bc479198861a44622478d86c208e23bcc00908fd1dc634483788e9311742fa868d04851d0e43d887f14651ad635a8b2a873b0e745d946998d323a5239fc6991d251cf61ce8bb486730ce45ab45cb8b962d9a399c96312991c8e50d87270ded1c7e737896b1ce11c566b082bb1ac51c4e64c872b19351c4650d8a1d0e4a1bec0c3871c8e1f36d44348db6810f287c143808705111c3634f819504861c2e00282408e13335410d8cd28e0f329c6548c991936323453b8c848e0b1c5450e47038626295418d428b8516287a1ffc3ff14411c0650f828f148a0a2a378c0af03e51b9e4d0899b14651b5e18c8a850625011651082690682011236ac86510c228ca367c7f50ff211a62348a26863f0c7c19d831a82230ff408883c68c6318c431b823a8437086c3c88a1c8b0307ec0f4455b83f607a4256c1af035a08e21a1c3410686129628d85a2874f181433d43a192d211e21cac2f910d2288a180c4c9055b0ab451042f58c8a191c11d42f384a612b216ec6410c7608ea16dca1b0df62ad437b42d594362694160c5e50de50a8e50e85fd0e4a1c6205fc4a51439002e16086cf05460b6c16f8bef05ba0e841ca800b05aa0bcc17a8bcf177e2f445c08301017e2e0c5e0855b16a902fe5ad8b6f017e2e0c5e0858116c902fe5be8b6b16f62e445d180bf176d0e561ca8b8b074e0a645cf43a1874e0a641d08ba31772002c5e846cf854a3062160cc2d18561b3c60d82c118391b3e16f8beb080a10341f8c2a5182d0b7e1f886cf073a2ee416f83a117491b3e5e6839d17662eac5e58bc114be2efa1cec2df17422e7c18082e185522e1a16fc2a9072a2e32154c39d0d9e1b5416f82e10d6a0aa236ac33916b11b3e2e58b688d6b2ca42648b268d6733840038ce28d63346c0028d1c8d5b288469482811a551aae6f784d31be11a9e50f86a71cca258473346a7942e39941f58e668d333a442e88e8e8d0b3ac41498eb287473ae40048eba87430e545c883a30b960bcc5b6439587421a1419c83948d0b172c5b541b983722872339ca1b134a19ae2f686f28b972d8c1738b648b8b2efc5e085cb0b8a090a332c4b30ae9198e51389a50d7a264a32cc4b70cbd19262fd86808c43000413786208c5b278c4ad89488c43091c11e461f8df2286a2a7c32f064a153c2bc43b59c860ed4722461d92b2252a30dc535096612b230cc60705ce1c4c0dc461782d2185629985350475184e23c823a8c23286c4d386f48c1f234c56488d48c1b20c4511460b8de2286a304c197146117d633d818b0cfd17be50f83eb0051177e513898b15a2264a0e0c1c1143910ce2198a268bb715442ebc7870b45011651084190482011415745d5944e271c4c545d38cb2285a0cdc187033619f22e8c9b7143505a62d381690b9f16c412145cd815e0d0418b45c9934626522e3c3cb07a628c22e1c32d065e15ea1d8c1a1025a085c0f343af875e0ec412045c1813a028411c45bf86e60dc411c43d5879a0f5451845a1944620dc564883882d3169c0b485a28b3f20cc5114487944a217424388528b3b171c2e48a328b3724244828903120e090c2e085c31465163e721890b1c89162634c8a328b0b087408681ea83a332640e88c9a8ad71ab43548a32890b204c24245678c0208ea2b2c68315421a022b1c87910e6090a2acc8571449153e2808a2285570aac510452f9892317a296c62508f114ae2d985b509a114a651289c71016149e3e4852590ba2aac42b45239076288a290c3b71461147e30088f68a3b271c47c450d9cf209c473d450794e607a2243c16d090d13ce10a849889df1f2447b44ed9c8639144888913048513ae51288ad08e113a618b8a8b0625139e315894a89c736146cd44e19bfa098c6ff44d79d36135a26fc36708591376546843489b71c7c50e44d986ba10ba254c4a91d49135e2548ea289ab24144818a3289a722cc51244818c4a180424044d1938626ec51944cf8f161e1c3ca8499143913362d48aa10b55132e29984f0897f17a412144bd8d82176225cc68b0d1e28ca1d9ce4307663912255c875146512a674f82831d4112963c584a4894f1b6c36c823a894b27243028714892b203424a44a393d22822250c5a3155a169224fc7630a6e15d224ec6351299126e0b1823a893306940f344978c56254224ac80b0475124e3b68a1a892305c40ce8242891f19ec55d867c891b15d45568572891705cc1214489942e195c55d8654890f089c12141c99932072464d446388c6288a242c81104750abe51082af15020aaa157c2af1441120e1368267047107e642981f910b1120612e86c90bc2176223eca270d92269c4c6447b8d461aa423044798c0219ea23bc25d0bc2) (ReplayFast.packedGroup 6 0x1bd62f586f492e31d7431a875689b7143c39384db15721c6a4b7c0a5122d25ae483890904851e3631a895912a104ae13980a30255088e1af878c8427084c1118a30927b09143d8493b805e028c08787a8925f1d5c0d28785143924ae2168927835606a411c40ef81de0d4a492c36f06da08e20c0c17d0302090248fca1f049e0f94143491d86ca246e2218438922f08540fd810d03e504ae018812b0f51244e2a3839c92231af450d485583aa23da41ac2bb143d172e72385ca9067387c71c48319c3e38ca208ce0f1bca1042417cdbb1b9d209e6c78daa9043363c6d248199ace35f2409cd3d1aa11ace69e8d568d5b1acc3564811993e32ca3fecc9f19711fae6398c888fd331cc64743f387e6317a04ec09d18751f9e6108c3a8f83027461a4709984230d2355c6ab0e1220d470846ab8d563882384c6b1082220cc6f346b1881e20c46e8440f87ee20bc6de43f78726209c6d34393872620846c8439386a220646bf435186a21c246b4435186a21ac46a9435186a20e4c1fb840f1a090d461a88d3e87271c341c9881319951c36353881119691a9e34c87fd19411a6620387eb1915101e20387e918e9101e1f987e718c10fce1a3840718950d1e04e83f3186d0a9612d8013059a0d1a04ec3df054a308a016c00f001a094c02584830059019e12d809d00da068c03346858d2e064438644bd8c72097430085e50979132e40684f904b61b3428b84ca869727643e0407f869601fa154c2a910a90ce61548baf06721a9c5e343df85520f7c3428bb08a1b143434c483b90761a62420c50d1081242e41d884091e3390472a48ed9c7e3952466ce411ca5232671f8e52918f385c71648c59c2e38aa461cddb082922fe6d88dc8917336cc6e348b79b62371a45acd851b3922ce6ae8d72913b357c6b948979abe35d2444c40b1a910d3665f834c910333041a6487d992e32aa438cc951955217664b8cac90b731a463f485998d63202005c00b18ad215e0058c5490ab2ebc1ef42a990aa0aa45c44855970a2e721d1cea90745103675383a2880b3aa475643f19d4e3ab204dc09b187d0e3604d8c3c8017026c0058c4085bf0e34612409b90aa0fc4206840501360b7c5f64855871a30a2429c38d184d0e8e75583a289533a7425446999d1a1a62420ce8b0d311cfe744873e907f3a1c39f450d9cc6143241dce610a191ad672f86b49073397435a45cb9cb6172a41bce590b951aae41a8e0c882b37b420a44139bd6104a270cde909c21aac6fb44e189c2381241ac833106a378c3558df2906b138470048339b9a20c66dc882f9b46209e6c688219af620666b287099a9e1ac61a88d3a8817342c20544099a1210221fdcd0707f51ab668183f686a3103c35686b11a020d4468846b18d62347a356c6ad1a590d36668834c87d3333c1f44397999a0e5a359ccc90725103e409840f0d66331c3848cd68d671acc67248139962204664e87fd990e1fae63887e998ba1f9e623840798660fce1528c1e87bf2f1419c42a58d4e0a9420383f317ca2f0c1ef42a5854a3042353cbad0d0b2e145cc42fb96320bea20bcb1705f50e8e20b83a30d0a3ada1d1c3a31d7d105e20b86a70d0a3ad2353c3a31d7914362868e770d4e39b2286c50d1d011ad635a8e750d4e39aa35ac50d1cfd172e2e58e730d4e39a22e5c50d1cf9105620a86ab1bf510562708e088827104c3558df888271384703441188221aac6fa441189c2380a205c40b08220d4468c44118d62349a205c6ad1a691026204840b06a2345a205c6b11a4910263568d3287f70fec20483511a2910263588d2287f71ab469843f787ee0fec1a88d1287f71ac469043f78d5a34ba1a6c34d07ee1c2466f43f78d6633b21f4c41507d21c2466e43e98d6633aa1cbc413072e1c2466d43978d6633a21c9c41107261c2466c43938d66339a1c6c38d0816026c5f483fa871b0a9460a4339867210241fb83e917cd0ce61528c1285f70e5c2e5833907260bec1c686b48be317c450d45898bca1b242ec44f790ca21842c4846089e3096c27b84f08c931a2432442938526278c50240cf84ba0d6c06a80ce8cb30cb42a7461b942e1a3432c45c984a6186a2cec5c9144d166e48189050b3a166a11ec001048e0d6411e44a384ba048407880ce8013002425147df84b6132a3eec95512c6252a1bbc377142d11ae2358a268fb715dc552857c8df707a453681ec8df3286c37d8aa70df111d6195829307a611d203ec03f05ce01f2298c50304be1ce443f8530886b10d45134437886e289a0fcc1f914491f6621a8a26885b10b451347d7886e289a38ec71d14391c6638c8a1c8def1bdc50d46f58dea286a3d1c6fb14351c6e38d8a1c8e2f1c5c50e4007800e1e8a32fc65f142d0ba61748a228f5f00043d7427184e225e2141c28313c11f5600287de8fa70a4c23a47d184be14c23e7c83914451f3642d8a248f97215451247bf90ba28923dec83514451ec6000823c8f5b20dc51144e5800613921a9c25d019d0bae1758a2285db0bb451142f185e2288a131c26306a50bbe1778a228c47098431147ab84b6019a143c287143d1ea6129802c850b0a1450f4265800a099220dc2710835055e0ab8a1682a3054450b414d829a285a0aac155142d176612e85d8837706ec50e41bd837a28720dfc1bf14390a3e1478a1e851b0a3450f42898512))) (q (q (ReplayFast.packedGroup 6 0x1e1c4c644d9944e110c26c4b3f8436085c2d44b3d8a7615e259dc0330232053a576c43114552a1e50f8285150e0a32547ca23134e1ee2506ca23151e1ef238fc71f141920ee38f883a8d572bb4705841705f628e43558e3291872bb446144119c162bb420845cb8e3e172a41bc71f106d2ce620b8e0b15da0bec51c86ab1c71138657684e090a7105c42946ad94721ab21fdca3907f51a9e20b82fb0d4e32e2204ca390811222651c8888871b105c1c642df882e0b7a04ec2fb082e027204dc41701350e4e17d8a39082e0e4c6d24699882e0bec34c43f785f628e420b83f686a30bec20b8a3906a235f23e0c2fb082e1f02386c41705f61c3259bc2fb082e1a9c65943f3882e0bec1f94347882e0bec1a343df882e0bec1ef4299882e0bec14c4407882e0bec2038c8e90b7002c42d485980162162485c71f1215143638f850c90831c7c42046b58e3e1ad241cc71f1071231e70588c6918b382c462441395da104a20acaed1bba105259ace0b1c252cce7058e14966314f42a0823a965f03cc1a94b2d8ebe2c62013c14f004e0552595c121024a08e2594c5350c820bca593c12d025e08e2592c6c50d7a287410a81ee963712cc25a8a1707a22c6a591c70718da31da590c95312ae28ca58fc0f9098a05a258aca170c3612dc3468b148e6f1cec39b8242963b286c35b872705b5098e57b826314612c6e08d814e96331e1c31f875690072004401823a962f268c3cf4b159566174a54bc89b152d2c4e50f82b9006a0a32588c9f10df52c3e137827504712c3651386d313961cf239cca1b0a061ce43054b0b822a1602584cbc10b6e2efa583cb810a762e0a582c96b11a92c0e0938b01842a07ba57fc7b704852bf650b84b30eda195a57dc2fb082e0d1c297879095f30a2457bc2b5056e28c2158c41904aa0ac2531ca63144912c626084b105e52bd601c83e502b107c635e86c5143a069c10a81f095e71c546aa8d371a811c5e38b8ac30e091afe35f8a1a95e31d7450d4aeb9346215e3da88ce8017105c42b8af1185e2bbc575800a95e30e340054aef830a306a20bcbe10be22f8a17dcaef05f612ec20b4aef942e287c20b803d05f528e651c8a1e95db378419b8dde95d70b7c04d45158a9214541ce4ae9812e046455d4ae782362b961fa83c6844b1e4460e402f823200ba0eec1dd044a1f32571c20b03b61f32570c127025225222c2c0970b092b7e49088fe95bb27244cb4adb84760b742a6c54d15b3131c1794a81950223f256bca1b09ea1c8a568c23b0bca0b7450d82a104752b26194831c958f15242a6823a941727ac5054abf8476180c23b4a019402287255dc04b005d2ae64f789969563082c0ed87be954f285c11d86310bc228a2017c02f0f512a9609c815b0b49040e08181010b452a8e2d481370b452a7651389cb0f3d0bbe186850505dd2a6e5518576953316cc2da8a328f73288c3dc8a978a0a167a547caa50a452a265448aa30de92a362d7850f0b512a2e28a87de8deb286c39286f49513286c39285eb0c3d2a162d987690af928f612488a48be708ec16e85f314790676379819d0ded229612b87b0866f229419b8a1e914b2294511457380661ea20afc15f02a615ca33ec18d0cf92a060ff88f68b7710ec21c45b98b7616e45194a7b943a27244c84a798a361c82539c453087101a603b8068946f085451b44478d12090a19cc51b0f410aa61f084470fa50a661548299067129060fd8a41143529ae6b58a699a8235520c2cc43030a3112533ca2508c214941f787c70a22090a532c5fb11fa06dc34145258a4a2892531c8670a221e92530ce231c6d284e509865a94bf0fc42064a43874e18145214a5d98861a7c622416d98de31da0b3c16d02ce1eb252dc71b031a1c1252bc2590f41295613f8279047129460d081a30471293e0fd810d03d5292e621869718890eb6124823887570eb41d54a478f7e05b43d04a458c0a25a41d38a4382721a0a4c8ca1d0e4a2642520c5ed142d28fe0cf861e947b08ec2ee85d8947736b46e1406980d21eaa51cccfd04a233fa51bc12703cd28d6026893a84b309643d84a2f83321a0a516c217093128ae19483149453195c0a3865c943325544ad8a32942b18c44a44a139562174a507ce3b1c9d0e561ca8240941b242c41c84a9107e0fc426b840c941725b43cd43ab875628c22c2c1fb0b0928263938242940f0c6454483148c4b1894314823a940b31dc6464a0389fa0e72245ca250a361e940fc848b0b51280639385130e3527fe000823a93fb233c0cf88d693f7079c53581ec93f316b455585a693ef16bc28885a893c30f4408849df8a2e0e721f6c3ed078d27762d8849093b714143b6857493b318ac3218581142d275e0fb820f03d927462258a3093772874302851b13a61c124c5c763131526e630388f6936f057c0a9857682df1bcc0b7861e935316bc27f857893430f5c50b85ed12c2235226dc4db1439153e19685af0a9d267e04f80a3047109463dc82511445265650f83d700720a1a4c9c09f0146249231ec23b0c7a0bca4c8c5fd0e39263e0d2896e931b1d744c5c6270ead26264da8a1a8c7b18f431c823a822f045c11c46338c6618bc11d498382e605d4003435b86b60d6411c497d851229fc14649798a0216bc2bc49778aa2226c28085af0ec615e24bac5eb048525ce46a821f119d) (ReplayFast.packedGroup 6 0x31b43f54b8b94522e2c32e43d987b2287a613c78b0c0a1c82612c9a30d7d2d665ac8a229847111c2f6833c98431b144c64c1f944a11845f2851307dd306610d81ee96b32d6423143a7898e0e9a5f3ca2310c62f9a60bc96b0f8e23fa60ac01700221192609c99718231b24366823a981f2884201804f054d2a7e4b483b9129927061f58959142d1ca61b58a9f12f11c6650e89c10e521c62599ccc50eea330a04dcb33013629c461c409b81363142538cc43188a29c46174c0d943626943794a2b858a28aa1ffc3ff07ea23f2363c51b1545137e35b86c50d8e28745138453058a137a605ca170eba2d022a3c247050d060e2a3854b047505fe0c1817f146113ee27d839c981328cc39489ad0ded301e51287a1159e1f2a55ec94f157a251a5e3ca1b134e1db43648bc6980b12b45ba8352980731343c88c01983a1f9c50b8c4d189e0614617870897ff02940fd85078a0e07aa5fec7ad17f70cbc50f4be184d22f824e7c9cf0f352fe60ce8242879b0f341f6471d943a272435e899114121c725fbc2dd0cf52fd63c285370b511c6e10d82150e352fce4f882f50f0a14dc3ab4bf1944a202c23944ab90da12aa5f7c969088e18ac343448f92d2123a5f6ca170d1217a432e4beb8c0a25a447b4a7794ee0bca5f4c77f0b6616b2407c80f14492f9e3db8a0c97cb289423082430f8e1efa5f1c32b14612f86192831a874f1e2c1d3436b8a0216bc2bd436986d20dac5bc4bdf80ae2de25eec4b30af929de01e8a1e942b256450a487d93560a0a42ec87d10ba326464d8c91190a29dc6414bc5934a233a5d7c7e312912e9650d89a502dd2be64da8a1a918f2eac5838298918b287c2e38af8882b105446343fb882a23121cbc39707f50e361c68c509667026c62948c79666231a5cacb331c511ac62708dbb1ba9102e2088a3905f6105c3584409881228e42058d4a970f10246a34b3588123512270c4e11669104e6ec841296f302c45d747758eea286a497c6c70c6a1d744974b2d81ee2e923e2c7c5170d2c7e06d80cd0fc62de2520c537165928f613c82c3147925b65ca8a1a801325b4004420383f6080c520865c957703dc58f4095812a2aea5b5c1fb0406290432b4a899512286a4ecc63f13b126861e789a092271b0c27e8912854b0034152427b84f62f1206ec0e101b917261b68b6a8a17131c2e443c990120f22017c0a1005d13d635d84f50a160e72154c333055118be36085e10c5e1762284c6c30a1213d4489497d92fa287a508c5d112f610ca3ddc25114221eea3f3c8530fcd2f6e10d878503d52afe35d8abe8e2f1c5c50e4bd9842e28725ebc7e30fc208ea5eac9c70d952b465688a1a87c30f841ed8a3088ff269c23f4bd3811e28c25e8c36906d608e25e7c6c508e12f3651385bf085d2f2e0598314979314a411d4bc78bc21bca58bca270fea271c58b4bc586d222925e1cdd708252f064b485f4977f04945dec04d0f512eee50f8a3107ba1f925dcc23b05ba17fc35c8ba0976f2b3439e4bb39766289a5dac9a30d952ece3fa89a7153b1af454e4bb1923a02cc5034baf816608e25d6ca27140e10bc0598b74975312ec1434ba7867e0c6a5d2c96b0bd623425d1ca1709662d025d0c5e50bb112d659484b5050d2ca62638b2891f3241c3e388f8973f17b450d4b9d9502090a5c2c7f30f922e12517c5eb119e234449081b7145d2e6e4d987a6948b1f1c52282429733086c4fd4b958bba1c943d14a73834a29ca5c9c0dd04752dd61b183650471247648d891d06c608e25b6ca1b16ea1bca55fc4fd16d9230e1a0831c8f5702c43d546178476086c10b8215098e0b742fa861681bb037406b86b9157d029e05380ab04710afe46188c4857b0af415f8a3097230d1c1f9852f030a30ba17fc2ff144a1c3c5114b8f9b7e2e3659a8dd309c120b62bc8a9f0af5111e34684468fcb287c3f2828f15ee2882415c82b105a233a5c5c1b704850bfe6da82ff1b6d0d264e98348935f26bc3d34b898a36289215fcd61057e358a5c3c7b30f5d2e163da87ae857b358c6b082bd14410afe15f8a20905f20bc2084b838fc20bd25c0c89b1129055e50b8157149205525bfc63b12d225325bec53f09f21aec5b64b7b822a046411c4b7992d20b744a34b778bda25644674b759586182a140c28114412dce50e8c830e262a5e6468ca283a32a5c51140098f2600220e4c1d1039228c25b8c5e9119d2dbe402880904752db6404851907392dae1658b69848a099c4524b67934a2c1213bc12f001a09dc01885c096cb00c4143470799521c1c6418c8c96c707bc52981e696c325ac47e4629938e16722e0c2390b821ea22e4c6290b9114867218e45076a14825afcc990e6e326a5aeca1703f6054253eca1f051629f41444b5b9666389a4dcc9b906a50bb653e82ec96b314041214b5785ce1e825aac69108b92d4e1ff83f5138e23fa128c251143d293651182f1149a0baa382c7850e092ade47f8ab711f12d463af8a1a969f1d7c2828574969b1b144d389969567234455988d696971f243d74b498546090a5a3c9a5132d121624289968937126c50d4b458f8e156235fc9c7132d126e362867283af044c0eb849a8a930ca41648a06879315244ef41a78d7e069c50e419587920fb20c8cc43188a06440ca82408b9f16bc2e74b43943e092c1474b41942e17b44ac8656931b)) (q (ReplayFast.packedGroup 6 0x12a226bccc709ad33966628d8098cf31646334c6398b2318a66fccc51b05327e6548653029d16764e3859c83ab287c0ea828e94eb0a3c19b8a01943e265464f828a8faf14143af85f5027e15d22faca1f0ebe1e5467287da81bf289406f87d71441037e5128a21144e0efc06f82d302b6286c282875f0ba2280451380df05a60efc0d3842d08aa286c3f98c5f0fee0bd41e08995077e0ee408883c315ca25a465c85f494030674388c3c1077e0ee41e18ae5132a289c1df83b9078225a467381a50f8e10b422a890711fd037e06f8a25143614143888a208faf286c282871082bf057c2308243040a1f3a388ca1d14361adc3af83bf07720f041e1811115ca18fc3c189d30e2228045228bea82b7289c3eb8a75085d037e1e08995144a0efc1dc83c3144204445728a1b01be2b2c3e3863f07720f044b4878714ca339a06fc0df02b6289c0d28a2519be2882677c19d08c533a6181828699bf0f041df83b90c7e0f0c572896919e1336e3c38a59898e2fda414c31514b20c6a0eac337193d056e50d875f144a289c0ad87c703aa037c5108a1b07820efc1dc81110c7e26544b485f518bd07560d28a1b0a0a0f041df83b9132a10bc2e8819d19cd056e4148cdb144e06941df842f0ba2289454889d507820ee451081110c7e26541e1896903aa056c1138cde8beb1e1c26385f519cd1246222849099bb0d04057831299b7289c1df81a508d120a65128cef01be28844148acb14360f041df83b9022225044a28969132a290462f8cf5021233e2414c53714362504520896907860f041dc83bf01be28946778a2119ee289c50d894119b62654282875f0d861b0462f8bd704a6041466e84650aea0354414835319d2181c10f88fa93a3286c50f85f102861bcc1438459064211444e84cf98bf61a040db8aa499e717ec4848aa499e3265451382c5143614143af8111136a12f466b8be7166233c423280d506a6181c67988fa99ef33bc1e083bf0772289c4b48995034a286c282875f152210bc4ea85d119ae33d665c8ce699e723040e8815a99e3287c4ca8033050e173c6394cef87ea2882676c033050d037e51080df170a2892504c725141133ae019802c99d3286c282875f19ae339e282875f143e14dc2e7857d0f2a33966548ce3866e0a1a66fca1b0a0a1d7c512842f152217444ea8cd719bd338606a835299bf14dc2e7852510461e520eac89b13ea1514456889481bf037c0708bd7128207540e98a2519bb0f044ca83bf0772044431f83c315ca25a450d875f19b626d40adca1b0a0a335c0ad4cdb834e29020adca1f144e32fc2cf8a0d066e11841478287053600f4019831b062e119429d80d506a61f6c303813702b61a02024c03300910396072835299af17ec66b88fb033e182a66cc9f50a8a1d5a66bc18d038623ea4caca1f065a265266ac7750a0d0d4662c8cc5160e35341a8496f94a225ba669c4c50d3e30f2668c5f111a11ff63fe8396979f289c4d28bce850b2a0c142423f943e090420c823f0519333e50b80d507ca053a666c95918b9332e3c286b712e1039e20c897c81a3039c06883529993287c1f28284998f289474b89d51d3133166bb8cc51aee28943fc8d78998b288c1648d7890b3316463388588e0f324c3834a3f944e27c43ce472b838628fa376c72b039e2872248c6ed0f2a15d409f8490998704140808a1f14ee0f941454cc181aa03ba62dca230fe2226c3d64c5998b2069c62d4b23943a32146488b22997f289c22182c5085d31ae052832d0629136651382c509b10cbe50f8a2306360cbc6354a91944e2a442164cb981fa03e451287c712d62ada65ac29b051d32ce01b82b914f932c65ad8e3a995b32a41434b65866a2d9208fc90711ad045e08f8116907b226c41e4cab90221ab20bcc179047532a625d803d142d32860fe82a8993f00f42ba4c9d849e0a3a64bc9071565325664c81cb19352a5e0e78c6d193631dc54b4c8f842e02bc4fd4227944a1f1c55b82270a49322e1a08099062d282e4578a0a95a728942ac8ad30f95322611d8b6f0f5d321e169831298ff2c1c5d58b09068d0f7e58383de98eb31e46468c2898e70cdc2bc4c71966a3562635c5050c193196221835d09b229d43eb4c618e9e32ba548ca910865317e36086c304750f7e58483de908711844218847154531764a68acd1295315e4b4894a8947249425145d98c8a1762552c8fb159623f21d0c4c50742117411d851715490c8e19d8323062d315650e878b1375314e2bd8579105a00f43ba814e97c70c845f14c51872e328c65b4c4b885607a2624c05903713106620873c97f3181448047238e462fe2029c2e900a60bc2623ca230a0a311a067c0f3019d138659984e1082e28e417d840f1ba90e5e599839688172ccc20546ad96661ab21f4cb3307d122065998880869b2ccc1a6435196660d42623ca23134e167a620cac50d9526664cc8a98987f17ac2e749c19382287a61ec63f0f0e19fa61dc3351445018611183cf078d017e030805f02a902d644980b5062930de7178b951c7623c438f858f1c9d2f1e50d8505178d02b610a81e6809302b402487a8986b11043e94041805601040dc4c3381ea0ea2618ca27134e1fd43cf4c2d8a6e1d7c3ab416d994e1c1c389816c98571cdc50d4b0387b20f3c3074a539606294c51b46af98861abc6224c29994a) (ReplayFast.packedGroup 6 0x1940488a2488471af41c7c9c90f3d032e5bc8a2500020f041df83b90a76271c265879f0d9630444a084b506061ec2048c505134e0efc1dc83c1078625a42ce89c712821e7c0478c11096a2ca42578a1f066e0c946798462811f00043e489b916f1022e65a831a80cb01c403281a514362a2a032c07108ea0efc1dc83c1078625a4032808f144a271c2118c1501162de2047c08f144a271c211808b08c9019606f80911436141403883c3077e0ee41e0806514362a2a047c29f1441022e06a8353071e181c54a88fc80cb287c0f481fd0eea27ec03280cb0b0216ec0458af5011e00f4147833709190c1612e8601060a2de20ccca1f079a0fe42708bd2812301c450d8a8b01be287c04883c307820ee41df847500e228944e38a1b134e1fd42dd8a39143e01c451281991196288251cc99713de10ec51c8a209517289450e86bd18a928e61e683f91665232e26589c70a760efc1dc83c1078625a41e683f90f622de406a83530c0e23dc3e48c11096a2ca45f181f516351ec600087b118220b7414b8cc315b116ee22585ba833301c406f84cb138e029429d83bf07720f041e18969128a28840888cb91196287c28289c700021ec412c8c11052e2d4c47b8105051e06642e785c291972de406a83530c0e2a9442a8c11021204145fb8681043606dc0f785cf0eea1f6a23ac3f5144110ee0fa820f03dd0c1647b834f0f61084635d8a8a83a31ed40e8407180e20844182408b943e2f8c518828f01160c72048c1fd01210c1651381a501850a7e50f80330f520a7c14542638a36274c60340c3943a1e2c4dd8a24812310fc23a407181be01c41e181e90eea084450d850507720efc1e08ac3136a1bcc06181fd13f601940658a1f197e02441df8cbf0422037c0388a1b0a0a0f0c0f48775136a1bcc51287f111960742048cb07051e0cdc465859f0c1a2b3c51240718422037c1e1807103ea07bc10d820f13762892038c53b0422287c1dc83c100e21dd40fe8a1b0a0a29d45128a3918a901c606f80710166289c1df83b907820f0c0f780cb01220354232842f172210ec21f8b328123037c1e181ef01960efc1e0853b143e289c1dc80c3143602445f1828f04c610fc2708a2084c70ee41df80c308ea1384510407181be0f0c1dc83bf0a76226c13181f503de01c450f83c1061e0c1c1478a1b060a03545bc87b1052e288252fcda9178636fc5ad8b8d1c76388c7278e371082392c25486b514be20fe41f84d684c7287c51383bf07720f041878307085e0a3c21d843f09c22882108ca2701be0efc1dc83c1078625a40d3826301aa286c2828ac30422098c06a83bf07720f041878b79060e1ec41478297144108465bc8001059e10bc216843b087e031c5c88b33042207d40f74211843608441078a1d0d721aec3028a5904752cce50f8b3317a72f8c1474b91877e0f041e183cd14412cce0478b32958717c44fd81e9019601943ba814303fa2b0c57ac287051602345e94ac394360d2450e89b516d9098e1318a248123141450f8091011e0a3c53a83370eea0c1657a815502b212ec4ed426387720efc0d380c301be286c4da8a1f07820f0c1318b910772286c28281a7143e0f0429d83050eea07f40fa8a7514722874561830a972327ec0f480cb00ca07f4583828f17c60f345104b07811e2c1a599cbe31462022c18d40c3944e10ec1c780c30fb12c1e5f18a3101160c5a185ca1d0a361e2c1854a39877e0d2451084e187f22bda1a4ca270876112c3ec430587720efc06f8a1b136a098c0d38a1f144e0f0c0f780cb0692083c182876d02aa0244270820f0166069c50f83bf07720f041e1828f1442032c513829b056a0c6c2328353036628e2182c3c107720efc50d8349041e032c29d8505034e287c5138a75011e13841e083b90a76286c4da82630a0a29d44ca8a1f050e00f43ed85af0b620c1251cc435140310ec21f8a3089c30c0c51c434984362874561851b061728741a443058166069c51083bf07720f041e18969144e2b9414d831b08ca0d4c303896b1549098e1dc83bf01be286c0d383c10786138444d8505143e289c4ca8cbf1126316c43483051136287c2828c53144e0c1c185830f051e0a1c217842d0b6e023c01e843b087e031c4ed85750eea07bc0aa807104c62882182c9fb03d2032c032877514020c142ba44e191360ee41df80df143614140d383c10786265458387f11136141450f8a270a760c1c1878287085e10b4456803d087610fc063889513b615d43f2877509c207ba583c9fb03d2032c0328775132a287c5138539091a2804182cca9011e0a1c1828a3997c610ec21744e180e20552248ca1f132a15d42488ca9064a0a1a06fca1b01be28944d389f10d8a1fd44e38996882f331c61b441198b22c1c5c8440f998a316458384e0881733145838c5908150bee6628b0718b22ccc2088a3905f6105c2078dce95f731645838afa8e3f331c38f46ab998a2c1c62c8b330d552ce66628c59160e2ccc59c4819998a2062353cb0718b21a9a45accc51169138e66284e2813b2c1c04e4393998a2c1c62c8b3307251a665838c590d310fde6628c59160e2ccc1fb47c1960e1f02386cb0718b21c3259bcb0718b22cda1f9cb0718b20fca1a3cb07068d0a6658382988a5f3164297440798b22c1c203485b98b2216a005cc59001631a464044a9998e)))) (q (q (ReplayFast.packedGroup 6 0x289c0b282d3058a02e403883b907820f0c5108a1b0a0a26d414f846504ba0e3e1dc83c10a7218543da859f066e0a3c1c783168adb118428085a082cb02e40d38071077e0ee41e083c3085e10b40548a21017f14dc0f481fd03ea066205cca27017202fc16282d3144a0f0450d899512d233cc4da8be70a0a069c03883b9078605944ca8ce682cb07a43ba85cf018d02fe05c8a1b034e289c1df842f085a28840548a25077e0f0c1e081a700e20ee405f8455197225a467983c10772265467340bf83d207f40fa819881730fd451040b7866e226c18b408f841e07ca038c1650172023c4078071134602dc3cf89c7144902de50d853b016602bc40789a3077e0ee41e083c312d20b142158465144a09745f384cb016e1dd43af81ef0436288457280bf0cfa0c142b68941170a170a182c6dd144905961fe8a20811f02e4038853b00ca0efc1dc83c1078625a451382cf058a0b4c5128a1b0a0a26d44ef8be7016e1dd43af80af01662de4256825d03de086c5108ae5137619f4679856d011e170c2f887b5170a24c446740b7943626d4282853b05b61bcc4ee85f10bda02dc063408f815e14ec10d85c30f6a023c4218a0c81871bb412040b98f36030c50d89b500e225a43ef80bf0172069458b8a24817f287405f89c90f16181428786e314862d8205cc06500e2030c3cd81650a76029450d89b50a0a0ee41e186110eea1da43b980b90f6e2164227890719a224c449689530bca287c64f8b291006265c29584d11142314a05cca2112d20f041df853b00e2030c3cd80af0fbe0194499830502ca286c05280b907860ee451289b50a0a132c34f49338186271c5124611943626d4282853b07720f0406385cf10b224b436e8a2482cb286c4da8505078625a42fd88cb0bd6067449986110ebe05940d88aa10d051f7e1fa8a208f370ff451040c380ca286c03880c3015e029451389b50a0a14ec1df83b907820f0c4b481a5085a11ac512845514420c1467980b90f361a7c3e3890711fd1a7e4b48cf30b9e031c3ba81ef0436170c3f9869f17091e6e28b87f70fbd02e64da850507720f04520875f125a031c42c85ce816f02e405b46e39286190431d8803132d1b763fa8c248d2f14bc11284108c2f22c43cd436b93ee090a05bc0b7029d01c629d83b907820f0c4b480710d2e1b7405280af06d6286c30b8a2482cb286c2f585fb17821a0410d81b102ca07ba30bc6bd143a1b343648505034e271c6798b851972173c2e180c70eea07ba2e1c21b0476185c26384e086d71b74052869700ca01c429d83b907820f0c4b4893106d60c0c50d8a1f050e00f45128505150a1af450e86cd0d92268c42c81a719e6173c063857b0eea1b8c3b988a103de235457584d51162185a1b5c07114420dac3fa8a2486d724c4052806500e2268c29d83b90782286c28286c90d9a2f5c50f808b064a0cdc62387b5047604141b585c29373135446a48cb81ee03ec2f58b0490b31edc08f45c3891a170c37185b11609213667987d797ce2d623d8c7b50b3d1b7603886c514351a7e4b48bd7143e022c19b83250cf91a5e1fa8a2082cb1dd430540d58d2e1a7c121407180e226d450d40c781aa287a038ca2700e20b4c36e80c7034e0efc513807105a614ec36e842d12d228943f9845519e632e40578164818f286c28280c682f3131c11d416582ca1e1c2e787b1048614444fb85ad1092131c0bc88f68f632aec262884d0b591b761fa8a2080e301c42828a1a8cfb2f9c6798b590bbf173c55d84c509c32aac2d6430b97ae22b444a40719d0a289c29d80651c360ee41e08969014a02bc5cb8bab118e2c24429809d013621646338a1b18da31ec42e8c0318c631dc38388810616029450d87410bbe289c29d83b9078225a40388a75066e226c1c7831b058a28945f38cf319cd0c2e6578cbb07d2102418583f514410c2e717858f143e34e459a80c7058a0c3c5128d9f1b122f9c6e5870f19e6173c06a86dd0eda326c60e841114421fa438a8ca3113a353465b84e31ab20e5c45b8d6f1a820afc66f8d551192365c6b58dad19ca370c6c98a5e818f0efc1dc83c1078625a451081a7085a031c185833711360a3c14d831a8617069c217842d0152289c51283cd014a069c29d8cf308aa32e42e78b3d0af61dd436e84e103de083c18545df87ea2882270ca1f17c632b225acc9919450e3e14d8a2083af173c2bc40918f6a317a038c6b7143a0f041dc853b0bea1d7c50f81a712d21f5c2ba8ca9050e0c0c1928bfd08d611140b98a2519e6090a032c09100ca01c41c7838303ad0e3e4d38a1a83af069c3cf89c71449066e23a838e8123024451040df8336182c0d8867c81ab1f6c65480cb99c615e2048c07100ca286c4d3847501aa01c450d80651282032c364809103ae16745124091928201c41e183c10772037c04881e9143614143ba80650d921b345eb8a7505360c4c407859d1449035606a8535096a1e7c4e38a2481ab01c423a80d5144912d66088b85144911d63fa8a2481ab01c41e183bf07820ee4572811101be02440f48a1b0a0a1dd44fd821b0b0201944b4859d138e27bc4a18a651972173c2bc8a75066e0a6c18b40cb8bbe271c512409180e202443fa8a24812301c450d89a700ca02440d3879f138e2892048ca2100e2019450d89a7019603541e183c1077e0ee457280711436) (q (ReplayFast.packedGroup 6 0x318a599cd6d19c91e665bd879896372bd46514b0f961e15ca58ac5cf0c2a15ea54bc52f000a2a5c0c843e38be22352055c0ab19d50cc62e884430b3d081e1f1843f0662081c3e9499189b626441214aa995520a8a583cc0914352bd63898c84902320443564aeb8c422de24ffc9ff16f1072e5bd81e88187326464d81cb01852b965cb8c1d142e2eac5848410852f0a5c376469782161a5a56ec9750c1d2b6651381a515212b5e019828a950b32146518c29150a2d7a0e7cc9919362d7c0e781cb0e152b4664c8c9b039e072c20c4ac3972a38ea0fac1f503e52b065ba8cbe90231e6c408453f8a7e150c05c45f78d7217da54acb750c412a2e69c8a1f1442353438a83c0950b2974297406580ca15d2063c5050b661da406348c7918e0f7c2c28b9694eb02942c04a6b9aaa251204ac8c707be02545cb4a5f84c20902524ccbb07d1290e50f8039053d28e66268c62941f27044a649df822a033a4eec2b3168527463428c44937713f428a49459ad63392499ca27134e1b34238491380722d7242ac37512d52136384852e8a2b1aec28a42658566099241bc94b1582253a20bcbc31b7e105a40cc5fd121217ac400c7250c451f7e2978c78882f2e3420b479b8a5e1faa39fc83709af1cfc26b47499a86355238fc4c50c270b7430945ad9ad633946c941678b5e059c2d6471d988631140c8825f01a91c4659d8a168e1b32dc1cb46f58a5e31e464646ed8dda287a308c61119c91bb61478a4905191b8e38686ac8da329945ce46ab91922d6c34fca0f0e3d17de3018ba08bbb17742fb85d88d2f06a4660466b936626b4519452d847612ee28b891289271c5469b43c393e2271c5a643c1902620621dfc9d3148a2faa1dcc6b90d7608ea182c0eb144a118428884ea853f287c196828683371edc46c4163862e13a45fe40c5943626d433540bf99321bb464d403d853e14dc51283b9077e14b451380bf05a60f0c1e0803d053e14ec0b187f30fe20c5464380c9142e18ac50d8505144e124c0cd8b4117462b4450e84bb03ce07a4217842d041e03140548af4817f289401e8a170a5a124c1e083b9077e285c3158a1b0a0a066c4da8b41143a0c1405f8ba88b33069c35e8bd903cd14b629683f5144114b601e8a17178e0a7c29a86150a6625a451083fd0c56289429687c90b2b16542cc846e8a5b28943fa89c7044e14ac53188670b2e14a4296823a8d1327c4610467d8d56135c2e5873e8bcb2a8432445c3896e16762d887da88db285c315895917d90a7e14f8a25007a285c1dc83c114361db44d3846d07ea2882236c9c708d914ae3b88243098a1d2227dcbe1143d0a7e01e8a17053e1db450d429f89f6289414f81a718a913ee14f81a5144d0a7e01e8a170c56286c1dc83c1053e0cdc5d48b40879b11841f7429f944a00f41e68a1b0a0a289c4b484fb05a60b1414f44fb807a0f3451383bf07720f04216842f08aa174423644758f8e1492236ca170c56286c28289590bda2d0419e860b19722ea425d8447143e0cb40b880ca879b0fd4510438f942e1a242f3865e860b285c315850512b22fb458a8b4108c22ff45d442e38b9e1f6a16bc6d109f50a7e50b862b12b22c542d08461142e24242f48aa503160cf20cec21b16c5066e50d89b5033317b45b64165942e1a3425b85d2817f0b5c171815a8173286c5dc4071985e059201ec0b9007a1fd45124065827e15e201ec071017200f403289a3017e28841e18065077e0ee41e0896902222b940cd84cf0c0a2b744e48a1b1502250c2828a430e3a335439140bf934627c44cb89cb1449019635e8a1a807b01c405c80bf0786287428380650eea00f40cc8615144a2e144a0830480cb019403880b9143a02fc01e83c30a0e286c2828775181a0ee416d83c117fe031c23a89a313ba1edc08f892d12ae254c2958996807b01c450d80b90d9200f430a8505033a25045128a1f0c2a200429c89a3071e16741628420833b2e14512403d944202fc50e80b907720f041e18bff00e2141c3ba8a1b0a0a031c2d889a3077e25a45728475143e29d414d80b70aea00f41438325109a28920ccca1b0a0a0b5205fc0b913e20c143628a1a817302fc51280b903320f3450d819d170a185205fca27017e01c405c8199079a14dc50d89b50a0a1bd40898a21128a286c51282cf077e0ee41e083c312d20444572829f08ca12b40ce860513a611b40f48beb10aa086c3ba8a4515ae08ea160c505136a0b021e6c071144e066405f8a1d0b86289416982c501720efc1dc83c1078625a451083cd15ca33cc29b84990a0e069450d821b041e1dd40fe8505136a14cc29a89d10de60a7c2f2846504760d4c3da8b850c0e28344a2867b098a1182308cd4d1442287c69c871514d5170e1fe8a20817f28840cc80b900e20efc1dc83c1078602fc62a8a24817f056c51381a5085a02a405f419983322882248c33711360c520cec63b0bfe2e820ccc1990172289462a419987860efc1e083b900e2289c2488a1b136a141405c8bff034a141c21d877503fa067406385cf0332112c21682c505a62f9c51244fb8a3213ea248c0b9144e288430882d300e20ee41e08a1b0a0a26d43af8a7505b61bcc14d85c309220cdc18b4611944a288405c8a1b18aa0efc4b483c307820ee45728cf30e21170e3af89b50a0a0f041dc889b092105963e086968173) (ReplayFast.packedGroup 6 0x140c37e416b82d62b4a048c09113e2289a24fc77d0da902464fa809084c7098c512423785ce30cc1a7846e8123355c1ae837304fa29fc5128d650ec614dc2e18a1b058226d42f68505093e182c3798237058a11944ac825301222dc211bc7630a6e170c1ae85ed08b60d9c50f8a25103625ac40b82431606257c4ae818d0e6a17d454c82371549206e51288670a22153c69e4817931212fa23aca2508c211d4121449f8ec614dc2e1844909661f6c2d7896b102e2acc40d8815093d205e40f8817093d35966ab837306e2267c50f8d6384fa04ac2334d61915213526abc27d143e0ff46ab83cf024e0f1a6abc27d143e044431a8a1b1aae26d46afc7b516ed3576269831a8df3286c2f3865d03621be26abca1b0a0a1d740628ba318bd354e28280c4897f25ac46a8859097d354657e823a8b8f2bdc2e3828e9a9f2e2c46a42e38ec60b8a6a5cbd70f192abe51386c5134e11c22d2c5ab155e1692155c127078d01ee110807a808f011c1554d4992b2233a23fca270d8a11fa314ca270fea18a2602c967146529fe53f8a27180a1b1450d4c05980a29fc5138a250fea17525dacbb5144d301653f89f1144d038e06980e3180929fe13e8a7e9a8f071457b4d4592b226d42f688ce94ff286c1288a7f06ba26d45bb4d3f8d8a1b7269ec31b157f134c1f745578aae2afa69dc69102f50a0e5128a290cba2f940db81b10d4a1b541418a3294ff34ec1fe8a1f14fe049c1e3452d889214b269dca1b04a225644da85ed119d34de4da87b89a6b17a448488d290bf146c23087c713a6217a699c9f517ae2252698c5e90b9d34be25987da9a5b0cfc18b4d1d86e63472258c4b1047534ae28b87a09a5325ac4d048559206241442a45a38992013c2d14d27869e0ab2692ca1d08a603d40dc411187ae0442691c7e714721e42690c78509492dc65068b7108c1347e3e488fe825701340954d1d933e119a68dc7f5144933e66368c7719f2286a67dccfb1435328e65183e899cb28744e98ce49a3303dc2f586fc8ea31d443aa89469a270f7c6894d179ade22d23e9c1fd0fa5345665587131435293e0528a4e9a271f9c51c49139226285a688c341015e1b5a2ffc5ff08912b5e50f826d15ad343e12e8b788f4b146c3d24a6b9442353438a8a6a993f1404633469d88c21a7436a44058f0618fc686427984f2327a1d1c405074534363af8cd89a17069c362842c9a1306a40674af58ffa2bd41cb45df81ee177a209cdbf0825341e5bc84f29a0b1d6c2bc40998132230a33dc7870cf521f64df887c9a072e1c6ac4d019b82104a67fc25b0b7d1aae63288b50d5533f635b8a090df133ee282875f16d933e63f48b1a99ef1ed45a54995943e09cc4ca46fd8d6e282437e4b738ba2268c217440d8c0a2a021f8c3f108192a1667988ad154a177c4fb896a896b2a1425a469596e61c32349c6930d2a28ca1cfc39f073210b2549ca93085d33d613488c28583286c360875f058124ee49d846699e30a643844ceb9ade318a66fcd9f104120a616283251051072e16782d116f2072a66dc46508d133064da87d6960304345804c298d6e30b254bcdaf1b85117e6218193188906ae50e8049047206ac22f47cd90ce1f3222fca1d0442117a542cc85143a2a1454b8c2885af14f416b49d193a2310a55cc9cb157132f662180d5188932ce2f5862289ef13dc262867e993f0b3c4524c67848611843e84c05802e004c60244a3835a004c251488181b6033466d45dd8d82177213bc011001e09da204c88108110d361a684089113220444444a9869a2222202c4a908090fc625483f0916b337c45a4c6599be3662631ccdf1b2d0e361c68c668137026c63343e9997a0fa2627cc4f18c5057e0af8a2295832b045134bd397a6289a56dcbd715b517ce60885f28b331b142cc44238846289a5fbccb3143d2d965b28a1e87d70fac64f4b2d98ca289a592c0fb16592a7e0d38b2484131dd410449bb8ee633023ffc7ff13751a5e1b28696842313e41084a0b8f26282a51ec9c1153d0d661ac8a3c8157046405543e3819e0f8c59746ad97ee1ab2673c1a50f3133963018704877f274c1df4ce3858a0ca45034705943a146c3824a03954a05dc307404984ea012228cc5191405335645189ae821f2a9447f89d50c31042e087810b04712cde59b86ac998f09a41968c8a970b2e1417a4049821e0122662c7650eb61352661c6d507dd33064518b9a99730b4465c4cbb8d6e1d5a021c1b9008606fa65cc46516ea1a5a0eac1d505152c6e58d8c74996f2e346df8cb59b3e36a23eac46112d61f541214c81894e1b722efc0f90bbd31a6162837a8d4f228451943978d4e0e5a62cc1a5042e1bc2629c4d3063531365ba842e951b146c4e98a8d0b522a8c4b58aa511fe17f43e385ce986f0ca42188a06877f29941df4c258a221f42610c69d09ed1626300858889c3173c2708168968b274c504846116891aae45b8dad057e370c5e18e2f1c36163c355469f91921a7a60ac7930c2d30265ba815a8a5f14bc3f444179b52370c20b4c0384d21732182c0fb0609300610b81a513f52fde6368b3697b30b145f0467b898e19ea5e9cc1118612e7626285a48617226c29c830a97231f845c24b5d937e2c825acc1a5191d2d4e4e987c917d52d3628b84cc8fab1f1c3db87d4968728744e9851b0f16181438b4b3b9802))) (q (q (ReplayFast.packedGroup 6 0x222c18382810aaa0e7414185e90c4a287c1f2888b073a17940d387e10fc6220c08a864b0422286a325ca1d0b76286c6088d1b152232fc217843b08a21ee421f87e48c4b2de41238a568bd30c3c4458555073a069c3f087e30bd218941088a1a8c4b28744db84688bd325a405785551106221c445839d0162058450b8281061e287c51082830bd22dec31285b10b5e25ac5bc85e5034e23fc47e860706a633440ed85cf0bf518960d385790b521dd43a08c188bd315d452b45e5834e17444bf842e8aeb09441228a230b3e26d450d4331897209c2150cd991445017602e8c488507069c22a8985085905860b0888b0542286c28a80dd17ad0586445888305420584141830f0aaa28741988575144e056c2e88443143611140528ad9105a1154229876d0b9e179c30581c3031a23f22f1c5e50a5515d615087e30fc2122a198ca1d1116220c15087e30fc2058444383310917286c2f68c110eda303221bcab104850cc64ac830f0aaa289c0ad85d1014a0694416842d0b5e16c422a896b156623545588d308507248c0b082a1110e0c3c441888b0aaa15d451384370aea248c49c8161143e0a844478887061e220c4458307050215541418161143e0a84443830f1116178c5bc825d143614545eb4283943a289c0ad833104a2110c5118a1b0ba211140528ad9105a276c39484550c4a1db42da85b30b9e2ea42f383e512ce0a0a21bc43702b61744052882d0b5e16c44b58b9f11a910de50e80a5015e20b42d88a1b033214543b685d117ae10dc35c896d0dfe115424545e38c420d3c19cca2513a60ce22bac7e10fc615d46088a1a8aeb0a8405288830aaa20b42d985b5111e222c4b38963144a1afc3738a1a82c3058405288830542155441685b10b5e02c4059864b111e222c2ba89c7144915d62ba89a5143515d63658b750b7e2564582857518b9134615c897c82c302c4059864b111e222c0b08b75192e271c51241619246029444182a10aaa20b42d985b10b6a16bc325888f110e222c4b5896712c626643128b05156613442f185e9132e2f5c2e7816115c5325e3f087e30e7a304450d499d84c21e5a4ccc99d133119362f4833c8c97289c05880b312b216fc4b48c5d0c5515d6325864d0ae91e8646e87a080e301c44264b7f9546090a253c4a7144d26de6088a1a85430a8450d44bf92b212fa312c7770f4d0a86510888f1106222c2aa84f90a0a13fc15087e30c4a02943b680b10166088c2df8a270bda26946d581d311a2325c592896b088e173c25b84c5136d18965eb895916fd0a863f087e314460c3c140823b0c4a09742f08b79143e091445282590a3e289424089d5144e0a8421649b7936e13926d5c5bf144e30442384b5d96ba23fa6d3c9f114810dae28f8c1712d211e44248a65098a0daa4f0c22313c1369612882e8872b36dc17f8394982f03f407c8969182d368e2e782431b4314442d545d789fe15f22a5c4c70a96175a6cec6c5134a1e726cdc4c10485366612282e88f47285c3b68b408dff286c2f084770dfe1e8a6cbc27d19b93646511832900da0ba26c7c3d714f936364ac8a170072287a6c3c5ed134a25ca586ca2713e6201c5864d858d8a360e4d2879e974b286c3628a1b0bda1d745d24d818bda269446a4d7f84722cac026817a993b287c1e78c9c847b095c11e4d7d8ba226940ad495d92ba28926bdc7db0afa15dc186833705d135e651c8791167521366178a1718361e444264d7793de10ba28fc9690a3d35d6437887714650e3e3b6838e9ae711544e5842c9adb02946714393872620bc17d88318e1e362a2e5c8310b9535ae58d870c95e30c3457886f2968f1b145a34d69915a11ca339c67314352f164e38a2483ab1c040ea42eb8bda2f12028c24100a20baa02ac055048119ce362875d0ce5359e4d288070d7d359650e87850e2d358e3218c9392d231725dec23909060bb65958bbc85d7288c02a82ed05d505b663b8b23192605b26abc6070c0a06e20ccca1b0eda0662666c505113615e2175c05500a20baa18cc11d19990c4e26988ad063100fe015803f06252c6e1ef8853187228e463c84071636286a355ce1b0d55351619480989a371b0c1ce4af58d322bd259bcc85166d342e420883f07e11e9651288ad0f4906460c88a170f2132ee20c8a7c95fb069c36285809223069c056891114392abe5bc8a510159143e4e4850f0e4126be44c89ae94ff0f5c573495d89a60d044fb4117822e0f5c1e3409184fa0242171c55112b902461718a271436024468d8aae93171e1c4c547798d6e28742288d0a85c70b8c1ae83fd024e0f1c1e78a1e89370cfc2288778875309541d4445588aa2892171ca1b0eba0b8c282849a92bb1e1465d4817945212fa171ca27143626d42f6875d0a0a031436182e3143614dc1608a251aae112425989db102a3512171cafd06e20dcc22d8d6314361d7428280c514fe0b8c50f895d060a205a171c95905c52bf650d875d0a0a03142f6863512b2351450f87b502222bf462f42e38a6e26d42f688cf0efa1ed417184b318bd358e319895910ad205e4ca85ed12b228a440b4d57944e289416987f118d6287a69ec7b7192d129e2538470986725643be4b7189c622da4afc95f19a90f2e1e58b03856e1c024c4c32d08ca02624aec99f1ac5207e551848a90371d742f6865c8efb17a4484860e8dfb) (ReplayFast.packedGroup 6 0x18920c9c3cf07fa0f1a0bfc28f066e05fa065c985019505fe50f828b19521c042bb40d3879e00f41e3408d811a286c1e18a24818f16bc4338c24811b286c160817f03c602cc0c981e501a6031c512842f08ca2de400084bb014a1d7c072845d0aa608ec5108a1f07ca188412381d5052a0c6c5fd808d09661232217c25d1a121a5c670860712d22204277852c818f05fc05780b301a6064c05281e503c6154c4af891b178a117421687d9144a286c1698465197217443af8d0919c2181c3c3863f12d2177c56589cd137e1a0c50f88fb19ae0f94118884308c61ef445088a304a2031c519417f943a28944e980a514361d7c282819301a62874512842f0ba22db42f8851b0976039435b80b303ca078c2a981d90e0a181c0bb8ce116f21194000823b143e0f94310817f069e2d3c60383371ab910be50e81e30d3e287435b875f016607940f184bb0e0a181c6708b7908ca0004369842e8d3f257c4e587d8894f03f407c80ff144a274c23a40d3942e256451280d30c4a286a069ca1b1442154c0528a1f0c7e285c3b1837708ba129c50e85c301a6090c2f689b51a0919665cb83df10a6026c2688c7d1756104463c870718ea0fa459a800b10ba102438a889d09c622dc6a68d591ade318c6d68dc3178610545ad8e3b11e21a7c7278e571a1628d435a8c2f1c9638dc7118b8d1b7e36a46c98a6b072e3502069c7630aa616bc2a78659016202cc0f18ac11446289c5ba826903ca029412f89770832034c5bc84650c420a5418d44a7814a154c0f1863f142e1d8c2e1851b14361adc1bb8b4313a6309c50487e50f8e1b3c5f540e58aa627d43f880e4872f104463687eb07be134467c8a1b0ffa0e5c05f8b5f000a064222ec5051435064e5138a1b078628920bfc4b31952053a0a8ca270fea27c425340e5913622b4108889481531b0c5eb40938bfa207a046ca1f144e078c21784431446286c282875f17f6154c5a7843f0ba22a440548a1703ca07646548ccf029e05442f88cfb0de628743a3874d08a22de40008c5f1a3604040468093146205fc0c9845c81a7034c07246598cb226144be4b3d89a62e245fa461f8a0a2cf2179c7e305e5061e0c3861e9257257c4e3892b144d1a166228c431932326c05f873b0d09187e0c6861e9a6308040f94d2d84a2093c4b588d099fb02fc67e4d2384960a3268dc50503a934664af89c71521246e162891a9a0b1edc48388d899fb1c4c5af8a1d00063254120486b8f8e21ac3df4cdf898a1a3422e449b84320fe424d4cad8fea1524511419d9aca067438b48c7834e069462a48018bce20023e8c5030fa10bb6513895f13a61f640d28a1c8143026c1c682df10a630bc4638c1a8063028401882ec993f18d44fa8948992f289428d89d31ad13126624894f8fc2253a624c63118b9139e1e7896909cd30a60d281a7144a315260cc51b115a1e142a885a8981b09a46964bf3862e134c13144e787ca27042738a1697ab069c3628468976f04645ff4a13942e18ac2238a12973f1e5c0018394968b285c2f68959158a18c46a74b1d835a338258dc95f13961372582c9a508e12bee50d84ff16392bd61b9846495ab0b146be4ac58bda25644b94ab984361e2c0df41bb85ce146c0dd42b185620902101c95904052a4e5bd858094df2cac2794a579382254251ac0910222285a39ec9c708aa2b1439e4a0f971a337c6e049d58a36040a4dbca27152610ca4ccc62b1925262e1628d4493130884027817a930b15f44bfcca9143d25b651384950ba901c61ef807088232bec2088a1692bf2754512493997fa0944143492381fa03ac07d8c9e914b14e445684cc8c7b08ec263863c911f287c1358cac902f1dd43af81e8871b0e34621809b05be307460d8a6f18891fb65108a1f05761fb23fbc817142d171e13585c6852f099c14b47e5968a28923cecaf514351dde13489888dff27d46a5439787e60e5a185c7f106151b4e3698bf287e70fcc58d42ed80220bb237cc3f31ad51b9e37c8a168d7f03fc68c46b999fa286a325c807157118963628da6871f0e3c50b45e98236358a1e5c26b0795179629b898a81c7003c071411184d6044228cc7f70a31101635b84048aeb1e14614455587ae283a1e1c7f5078506a61b781a9165d137651384dd085911c6513879d15aa11c211ec267047909fe13f8a3489f31ddc4af427986da09e216bc7f705ad12ee3fb84ba8947003c2514395872a36d2268cd23167510ee0d2843a88ab2f54513401b84e620a200cc01b0032064200ec021003a06421cec62b0c39016e2d98d04804b020c012805a8423084450d4037943e00dc26842118422289c44587e30fc230445e28bb6852f091414b893c8423221c187888b143e288410884f9143a15545eb825d16f20e74140824504b20ce21ceca230a0a286a108ca21143e0c3c441888b050208445eb825d16f215d44528259073a0a0c28f439d9116221c1088bd704ba2de45108883061e287c2ba828104b2229419c8a1d144a2f5c447888b034a0e7422a851e89f313e42f28a1f04ba2de41228a230a0a286a27ccbd709f2286a2f2ca21061e0a042aa8bd704ba2de445282590bca115428f45e5861e069421c85d1061e10b43f087e3111e222c51289c7136e265a2aac4f914350e7621684390ba21afa108c2110a2e2892108ca21143e058450b8887061e)) (q (ReplayFast.packedGroup 6 0x2f5450d417793ea290450d41719442095c607405d82e2288c142808d0aa6029405782d70f0a146c02e817713a607fc2e78bf511620cbc4da8a1a865f0d4c19782c114450cbe015823b0f921ed42ac846110ca04c43ed875b198a0cba1a9c51b0b9e2fd445887850056041c26085ef0212090c3a2875b0eca248c3968a3312c6254c4a8432f9642235a0ffc4a7144505de3c28a2309c22f9c4da8a1a80bb02bc0f1802702e2288c3fc87f5144e35cc3c282850aa601740b88a230ff2009c0f187f5144e35cc05787850c2e0a142a986cf0e0a17fc30b81711446009c0f186cf0da6154c0468285015e05c451182d70fe62b3c01381e30ff22dcc3fa8a271ae6185c367870502ee22c430387f103fe131c48c87850a3600ac4fc8be90cf62c8435c41ff944602343db84d31442078c5b980b103ca33441a98a55065e286a0bbc51b17ea34843e585cf03fe076c0bb84c704751b4e67284488bff138426385fe80bb305c5f585cf00b91ae64f3876519a905de0bb88d082e3185c62a817103c6009c58d89f10d7219143238495168e286a35cc17113e215d450d41f98a3622b40fc46ab915a0ce20b8c1e3004e10740b88b1b0f8e241c55b451384862824289872082e3181450f81e3004e28845138b1b0c2e0a142a980af0f0a146c39081710d550bd65be82f51a1905c660c88ad02e22dfa355cbd90b9e2cf234fc9690dfd19ee48a891903fe2a644588c068c2f1adc50d45ef8b9e138408087da87d728743c2851b14b50a161f58a1d0a36274c2fe8d651435055e14281568baf17ec33d45a9901234aa2d3c78514f11076513845309b90fae0418a2104c203fc07d80f7004e02340f281e303be02cc50f826907d6286c31243eb944e11a41a58453058a0c0c07981a912d610d451185f116a21744668825108da1bb435c804308310d2e66d8a2685ef287c13483250862091449e8be1052a1bb216dc5df0cf219d44b58aa4846736d417b8db6804f009c50d40479442106420180470561031e28080c6840b331426a8979046633520ecc269143d07066798242837b0acc691415793823634143405792ca254c62e402b8b6a22a42d44027811a154c013874f0e8e1d3436286c10d861adc5138c85037a395c0e08027040a317c00086c5144e00ac1b78b788057009c3a781bd015e0144015874d040a317c50f800102ae1d043a381e50aa607640528b7900ae25a44a6895707d6177c33a8aa512d6166c2eb41c1985e0e345108d4d001607041b7836d16f1070622e8969143e34e45eb894d19e61c544ac80a5015e30745728b9717560b7c63f8b090bbe30e4627879718fa31d442e8b2307d2222459a88b31ab207041cb8d408383288438a8d6f1b963a1453581c0805706f4013874d0e9e081462f86b70d8a289c3a381e303be154c05980af005627e42d785b10b6616d402887c912d60b6c4b442ef91ae2ad446942db96ba2532102c1bd004e1adc3628a270e9a1d1c3a781e303be154c129802b12d2251c4a6810912ae02bc4fc85af0b6216cc2da805110aa2c8455289bf11fe1f1c12185fa8383367c35541bd804e1b14513837306e22de20c3c5ed0cc1055e01386c5144e055c1b9837116f1055e50b80270e9a1d3c4ac894d12d105564e08286823f31b43ce40898c8a17da013c02713ea2902013c0b30162009c2df8a27134a271c51f4027804e290202fc9a1143d017642788490b5101666548d7a80ab092c3764051939a1e244b38616804f02c4059808d03ca078c0ec89f113ce27b45138925004e1b4c49a80510b36016451182c500aa1f1c47f895f137e284454c811f11aa2b1450f82050be2017c13840558b36016455285b50b62173c2f5818b11aa234c4d581d3153209c43f687bb06961fba028c0270da624d405880b313e2289c49289ed13ce1d2c3a980af014a1d7c046855300a212ec3ca87db1142041402a81d3102a208c11d8ba11406238c473852480a3009c3698935016202cc4f88a27124a1d2c3a980af0d3e077c2a98a23058a01441928a1e80a30c6c02884d3010227dc2d48a8d0b4e2de417385170212097402e823b12be1f2447f896b0bbd014651182c5016202cc49280af014a1a7c3af81e303be154c18d84d313ee16a454685a705ce145c50e810900a206e40e0841d05d235ec186813112d60b6c08787c70e6d017e350815680b326d442c8c3f0c1d01564da88590a0a235c4fe84d509c204c44b58731018d01463038059174227fa013c0b1016627c4513892513da279c3a580af014a1a7c3af81e503c6077c2a981d9124227044ac8a17143e009c4a989210b362a6455289ab137e2b7c3e381870b9d009e3798a23058a0c9418d84d30b522a3417380270bde05fc06582ef01120c34174841d037206f402f8054804f288c16281e503c6077c0ec824504962de402b805900ba009c0aa81c1083a018c02846f3943e02940f2855303b217d43ed808117be0faa369c75318ad1a7e50f8269144111c65828a26805724940158d24811b02342388a2706c60d945bc46219aea36da238c0b1144a02340598b7513e211c43628a1a88e311c44d28a1a810725a467940238106008c11c4577992a1c2c5af44ef933626f43cf445d8c7e25a44a3408d943e02341348a2083ab27041e7894c811b023451181e3197e0752217ca1f066a00e448f41d59436) (ReplayFast.packedGroup 6 0x288436c8bab183607ec50d857518b22872050c0a1195e1b6c25440978e12289c4f7853914421b6414c8bab012e306c0fd8c1d14361a2465784a90db60e3461781f108e22892384ca2105321c145d546db80161ff442e46d9983602540868c2f071a002c3b58c1b022a307408e82991756025c3c38763065a1ddc46187050862289c66c89f514461b6c36c87088ed732bc254885d18da31ea04ac26d0ed60b7c4298c1b023202523b5c00d04da1e340188c2f11121eec61c876b023202546bc8c7d18da05b23b5c26d0fde0cb43b5829918062eaa409c317068628923c6c7bb001609b4006885d18fa204c421826d10261eec005885d18fa0044006827f09f62dec3c64843942e00c427d48138022003416f885318362dec04a47bb81360e3416f87bb185d1fbe13687ef10261fbc429809b001609b43b5800d195e00c401780ab185e132461c85511af231f442e888916461ecc51248138952214c04d800b001a217463e8b3b006213ea3fecc6d18f51fbe13687ef05322ba45d547ef8a7209b40068a1718360b7c04d87ef0136002c136800d10ba31f401884fa8fdf12a44448caf13ea00c427d8c7d02da2c8c6658c6e8f57320c50e800b10e221743898c6f18f51dae429809b0016003460d84d118fa217444487070062213463c473384d2287a368c7f514491a664e886ac8b971a642e5447984fa322a09cc4790c021a0c09c86d08b97345459b44d787c21c0222bc5dd0475068e4aa873280ef172c26b406b80d601dc16381a30f550b8622b82e0800f1dac0034527944a1fcc29340e181c212545a547ed807600e432b47e5936a215a396c72d144d1d66263878713f1078e35b875903c50dee009800d08620dea3e1cb331a9a204a27ec32d01310a8618684fd18760a8231cc63918591eee13f8c1a8b5715ec09885aa8f6722b412b4793847200cc5de478d942e025459d4789920609c23bdc9c71b091da64d289b68ecb158c512475b84e60f1a3a9c26b024e064a067ca51019e08e22bdca9b0af5187e2d987690c3d1d2e3ba875d03d913764af89c709b91d1e1a080af058a0c723a2c0ff185511fe51387f508fd1d0650b895906791cf64ae854f062d1cb61b3841c8927353451085ef1166124c59a43e787ce2fda385c4ab12d51c261858a248e0b0cb41348c8a82e328841a081708a9b19043f1854c8de7046c28346d3942e13ee617879109f51afe0b68a488d732cac056465b870e0e2c14f4123820a048c32d467b866e281a038c0710fd50e564ce83948c4318846da4659990a323230bc1fd07ce30d22ffc3570fb117be44b8d4d1ab115fe1ef87088a7b1d7c28289b50d7d148e2a0853d177112d625a870c8a031fc45c044fb987228e2278c1a5160113964e387f5132d130608d80af0b32286a252c20f043228c224eca230fe2148a1b5c5eb03861cd43978b2111a90d4e06d878b15b622b44ea432f8f861ecc64443118d1a139209ac13502f50abe6488ca6852f1e043c98a32850b289c0d2841c84af1e2c2524211804e28920f2cc43188a1a6c3508a3283c71dec3ab41df95122bec12141778a0a15fa0abc96917f103b61288cd0815327d422e8a41097a02a2072c9590939023650d8ba5134a34a202ecd8d1382055c50f402783c6009c046805d143a039420e828503be154c05780ec81cb189450d408d943602340728177058a0b240a841778c4a009c0bb80af01ca0a140f1855309ba257c0f28747182e090c4fb8a2109a622b427d41e5811a29020a8c73d144d02360bb80b301ca02340a8805d143a0a1401381e503c61d3c4fa874513e2289c26e82c512be286c6be82110be217b40778a1716f20bdc510421182de090c4b587c715be25ca0bbc0af0aa605dc3a585de82ef286c0bb8a40840b25645144177815e154c3a385de81cb288c0728553014a02bc2d881770ebe286a0bbc7db026227e43c340e5815e288c1428461011a0174642802703c6154c05980a501ca372c0bb8a2301fa08142e88b7313461fe41768474840b288c3db890716121c3c6c4858f1c5e386c5f38ab30fea34e450f8c1d1d0a367c32c8a2082ef090c3c38a1f144614042e78a2112ba09a4108817714461fe43de87b5040a27c436e8c810e8217ba102ca23144e119412e8b510bde14b450d417786360cdc3ca8a1a82a301741428027011a386c0f1855302ee02cc05880a5015e05442a980af00ba2874142802703c6077c076841d0c4a286a0a8c151182e257c4e387d9144e137412b842c82a325a42c78e2f0f0e177c3cb8b091b9618fc64284e10486173c51084c713ee257428888a9116205443c3895d143e2f645138625143505465118d8908c2140450f8d3904d20544224884b06d505462d0833706360a5c06389690f0e18fc070825d0c0211943418aa502a2073445d8204852f08443de82510f6a08ec0a884f1059e1d3c3a086db1b3e032c74289c1147a253408b8c1b0cb1095e2e882d317cd08464da8a1a81db1e1c2ef8a1d14461b3c57c846117ce28342708243143e1ed451084c9098e097c4ae80c704d20abc0a88c2b0832114c07681be82ef27d431f805d143a0a1401381e50aa605dc4b48a1f016602940578211061e0c44183878d128e295c5108787115a039450b83c70bbe27dc5118297048624ac60b41ff93820f5c62e417782ee017450e8027061e))))) (q (q (q (ReplayFast.packedGroup 6 0x18ce50b89590bda1f943194035943e09a415c8034817708540f98a1f04d20cb46988031017607dc6068b7512fa0d2457b409797560a645848c7f012d1cf6134873c8e9b1a5c3c94097812e216c0bb8185142e306c3c68a3e8203288c4da875f0a0a331c51e834104d2009c60180b7139e2d3c52087b50202115a381c7b51175162e50f8a2104d21afc511875f0cee1414098874d0b1627dc16d458b89a6162c18d870318e5160e13485050ebe31ac0138a3d140e1b5c248854f09a615e45a785830202301c3e387c908ae090a3a6ca1f144209a40988cdc8d7f14dc33b875f0d7e289c36289f10eae041c4b68a248e5f1d343a789468d7f287c0988a210d4709a41088c688cf328943e486be826304c4338467598da31da098c4c713ea289433b854515ca289c51082110ebe1d5c3608c5f143e2dbc33a8679150a33cc4ea8a230a0a226c09889b50f6a118441e40078d4616cc397800695cb27cc512405f82de017a56fc215004e07ca4f9c6c513e6359a0c5c18b04851f7e46b88d480bf25ac02f41778fbe05da322c6c10c8a343245dc8bb11b125b6322896c94e70b142218a72956b25143fe4ab385de17446d24a9b933e338a544ca2708863022114ca250f9208a45f8493d84de24f20bbcc85191a05dc1f44059858a287c192824f088610bc02c891e8c9726943254a79847229c6511833500da0ba2535cd0310850bf66da82fd1b6d15de62885770e2524666a0891894b7238c23349d18fbe274252bc7df0a5d295617c81908c67285c3198d50948333045114a3d826e28f22faca430be9278613e89e092331fa448c4a3f990a323450e8ca307d215dc0bbcc6d0f3504c609b813102ed28f6098857c85e3288c127844305e10ba6511824f08860ba2501c211195d27fe6c78a1e8ccb035c06d866482cf11140b38242932f1b444cb4659943631b435e8c770cb1277664d86df14352756162832519e9105e5118d890e1e364c20b484399d62bcc42149d1991a1c4a148c24f052101ee03d8a1c8f7735043dd41778ebe05da0c9c35d032508a61148558939f0cdc192859e8d67350c35941e784361e140f349bd895a2d8a0dec1bd143d1b1e45685510f0a1b1a4cec09104fe285a4cdc9eb12ce273a3b4cb090f3900862e88768803f007c0108a2104d20d04023497787ae1d6a4a8ca1f0e2a2882495c09f15d9248e50f8241083200d2490c3df09f6307201ac32d0069246e127827516c9214e61788529233210c6a68d54847300c411c49158fc629da344ca1f05661a22145ca1f15ee0a2a155c27d07fa0aaa47fc35d078d05c65108017002a29540b848fb98a21842478c24d0dd90f7e1ef8a39189e29c42bf48e7815e08740f3471398da286c628870d0e2632143cd48e384d2288246bc5d1134a10ca469c62b0c3923464af845311fd230e531852a917724244b584610a061d8a45ac44b08a22bda44ec6e702de066e121896b033500d601a897c912f203c22a8a248f832eac3e04895892a11523e0cb090f81220624a815090e31e6c577879c90d725a41fe894c8f9b289428887cc8ec7288c4da87bc800b001439b469d90ca1a4c34e466596621d8c332481b9036285a3a1c743088d216e3d58b228333286c28289b503310996126826485330a6451c8c4f14e233c2429c0971872313c27d8c1d19e1213650b8c1b0f22344a425c78d0fbe30743c840a190b602820f8c00b0f56217459181f085b719dc16d409d812e0272421cd7118c51ff66b88c648fdf35c445a47eb9ade31922f7cb870bdd1fa65c38d5a8fcf2cd42f747bb966a356a1f4cca507d11c36652870c871b0e3463e409b813631ea3d5c09b18f9002e04d800a882310443f4479d88221faa3c6c41118f10f7e1ef87e68cc30f7c429429985321f9a2e3c5c7143d0fce07d8660865f0cbc11d42f58d6e0bd208fc3f3023d0ac61588a208c731b0431c40cf96f6033a0c9c26b032518f60c1863c8ed70fcc3ce47459aa6286a27ec26909f91c9e6ce8a2683f307e4512470993ba287a379c34116791aae3558a248de321ac51246db86ca2c72176c9c705d909b64038cac806309b401844d189a2289a070c0db01c1185e6208a2686670ccc30b45a9944a22b42d4405193da01421e5c3cb143d1aee3f98cf681c7048407145198d761462369c0f70e891afe5b786aa8d5f34e404a4661888e179c33045e59a720252268c9f1179d028642e80a0869b07ec37941f194920d32050c6bf0699025e14c8852812b288404b809505be026c6638bab053213440f88c7d111231b40b64095812e0b7c04d86d30142025c16f809b0016288404a8a1b18da31ec42e888902da179435746d397560a6426881f118fa2224636816c855f28746418713055d1abe51386248bcb1abc4fa8a250bca1b0c36082690616262c51146af942e07ec2028a1d042e06943694577817e006435785768da71bc43bb811502421b4a36cc727018d1a2612687008143025c16f809b195e1a242544097944209a460e809710a6026c00580a109f631f442e888918da05b2344c00b10ba31b463d457585ce16dc45241f1801631f442e40a1814207c43128a1a83e3025c429809b144e07c450e8c830f5622246368c7b1922329c3898a1a83e3263c60d40a1812e214c04d800b195e12a442e8c6d18f5025e0508299012e1c244fa8c1d0c6a) (q (ReplayFast.packedGroup 6 0xbc4da8386805f285c4ac863510361d7444889f50eae071c0d58967110e222c4f985ed1452288c162892f00e601142e889ab1362235c519895f0de201245eb85dd0bb2090c4778a46805700ac00f8a21142e18d460589590bda28940d58005010226d450b89590c6a206c3ae85ed1452279c4f68a1f198e023460d82df0356287c6638bab05321eac50b89590eba17b431a8a29005e01ec4da8a1712b21d742f686350d6e0e1a03dcb2304d2367c38a86af1a7232140b883c31d0a1c3c4da8dcb181600ec72b80350cb6073c636838718ee31846468a4918a235342498c710c22345c3f588b71b5a370c5e1841500f6105c22985fe811b1df43fb860f08c2144411889050b721f442d281cd1ac102064a480e5020a020450b8959035618d43ae85ed145205c41e189b500f60e1c3608c5f08921c0a040c60f0fca237c317852c80f7338c051807a805f26d42f6875d143a1adc4e9850907d6066a015ca250356288c6b68a20803f00ac00f8a210122285c4ce802f132a02044b7402b944a06ac5108a230652007c015802f144a00141b88373058a2a6c4cf8313011a09fc2df8927054a0b9c2ed408d8056289400f837106e6267c5118329058a0c4c002808d1442285c2f6802f143e04ac2df892700da0a9417385a512b210e448389090b9d023600f8a2506ba06aa00fca1f003e28d4510401f943e007c0888a20803f28940d58a1f142e17b40178a2315aa05bc162827312b21d7419688cf04a228841fe863f07962c4c3f68a2910360a7c54381bd011a0f4c15a815b087a084c0c086c10d861de42e38189077a007c12f824101d225a40bd86ff053a2f620c0ca23143e00bc56a8a170bda01140b7ca23058a0cb42c18af105d100ae51281ab0056287c0ef8a2080fb28a40b786e7048500ae5128a2303560b140158a20805f289450e802f14420b8c2c58181143e024450b8a2500fa155c080845c85c700bc5108a25143a162c0c08a1f03bf267451a83730eed060651389cb08fd00be2c58a1d144a288c510827d08f21e140c08a1d144a288c51084790f0a146c13e858b0d6e143c58686c7115a15442d182e30c960bd450b87e1005e077a0c0c101030211742a9447984fa0ca423c898b16190b8e3ae863505c60294515458b943a1adc51289f50b1627d42878a208b17288c58b8a21143e155e4ce827d146a0dc468e455386520b14515831b0aa60d0a287ca251ada06aa284c0fd0df9137e25583ee88bb22b4217409f8aae027a21ccab311a910be2a88d2083bf1adc51382c50ebe2df466c864505ea191c00084ad065e00840ef4055943e0c9402a43c994522d9a1c3ca2911390b6e0018d2c8577282428742b9936a21644b58adc854f1edc306423984a22dda110cd47083108361c3837d08690826137803907ca091c14f40cb89fe032a0e2c951078106fe64d86d3193106ee3bd8a268357289c362858a8303289c4e4872682e3285c2f689b51452069c44e41378b9208e2085c9f50ec2255c4d7410792c6254c3c440bb9032090a04fcb83170901fe50f8039066a093c2178a83199101f61b3811080f72b0404f8ce280e7288c65f844315820e046c84063889610e2024c5090792090c1868da51a69011650b875d0bda05bc00f402b84fa351200fca170c6a25642f68ac51a9d001629b8a1f0202001436186c1144a0ae40e285050cee1d7c2648a21080609a400f8101000a1adc0d38a25057207141e184c900c5007e319801f06de0e6c15682a712ba00ac51e8993127500ae50f82bb00a226d436186c10c6609a43af87d512d603fc59285eb0c1e09444e0895712a617d454c87350089007e5128101000a069c35b81c50d861b043198051143a0f0c28286770ebe1074367801f131e28f200fc9b517ce069c00f8a1d01ea114c28280450dbe1cdc0dd802b06d6118c12188a30e721cc459089b8808b26d428280c712ea182a00fca1d01ea114c1108171003e01ec0d5804900860114492810b01a1018e50e845306ae10d421f8a91059e0b4450f8a2104d2100c07a8027042a1d3459581bf0372010c16d817b017601cc031804704120d04106807f00f9001633b8a250572071450f8005143a041c16b8137144100165108a250e7a1d7c33b81a5143e009c15c81c50202100c00282d7026d00164da821501ea114c28284c9037e010c3a28a17021a245c0bd86f7147a00140c042b9838a19dc32289f505721b0c18542b98cee343433841c5944a07145118a1f020f287433b82b90d6e191468682f5020e19e215cc6a314410716511873d08ba040422986c514460b140d389b7087a11045ea839b0d6e0e7c07a84c9143e28841348be1063e0ab419f82b3056e0ae457b8213037e010c0e2824088bb040439e84df0d861b044fa8bd708b91cf639e86771a1a19c239eca1f0d462882389c35714e51bce51389c7186114be29787128d7f1f0c6c9458b93e211c22c1c1a70d8a32fa16dc1a515bd040635f8a230202289c1e18a248203040435f8a2309762892108cc8513a104de5128a230a7a26d4282826905b61ed43f98763139e118409b86f304220c5a16dca2513a6288c29e80890ebe08ec598821105b60b4c253873d1b350b6e2c18a24820314dc0808a2482630d74069410194420b6c2c582d314421afc0988101143d0b6e3af86770262287c013873d05b5) (ReplayFast.packedGroup 6 0x2943a5406f835a287c19a82451626285c3e388ef11ba11dc46a81710dca01bc51487ed0486098411f41ad8f7e257c46d87de8347288c50f8335142e256451288ad09d6068c17782511626040a0d1c8db0f4104de5118129143e0cd450b895900fe0a045d78319144a2f5c5b7825b0a2e2cac27582451626040c46d88dd0b51040e50b89590bda288c46a81710ba201bc52682f914be040a04ac025142e256400281a514a608540108a21144635b45128b63025201fc5d787e1143e025421c4103942e256443b886f0346158a04acc111acd024e5128805192d0096052802480bf110c6264025943e285c50e80dd144a274c28d8021144200145118d6d0bda256404989590bda28840188a1d01ba28944e9851b0042288c6b681a7035a06bc25682a309060b340008245043a2f5c3188417142a2b84012886b0b7e0f1c04a825917b62b4c3ba876500be174452640938df6024c3ba812702522b845d78a290fc22f5c5b78ac7077213d40fc8b4880ff049c0948948804328845118021143e01fc0528335000a28840188a2503f613c450e89d30a3604342c28d6d115a16045ed855b034e1c5c00082450c062b1c02e8aa3012b289450e89d30a36136c4c8896b0f8e0bbc1058ad2804302940104025944609242418137043a18c2010ca17144200145118d6d159a27bc51288ad004208540d28a530c5613cc4eb84110df61d2c09282cd0402287c21c88d30bda256451487ed004a236c46e8909111a121a012ca1f066a235417781711afa235c128806d004a22d41464021944200840188a1e8043285c50e80dd144a274c28d8a21000a288c6b68acd143e040c51180211c5e288400281270252048453682cd03d6287c1338a23066a09145898d8b1a7202546578c1b05be31b404d82af14921f9c2718e570e2a289450b8d6d159a27944f78d9f0b1e17b44ac83190fba35346388ceb03c60a8450f8267144609146b6888d034e289450e89d30a361aac275825911de107c38b8719149a21bc23342a18e9628a41ca8a3b05d2386c1fd88c903120fc40c088391c9e32c42098da909fa364c5d58611053219d434a41eb9446001409082cd14da04a40938a1f066a289450e89d30a36285c5108d6d159a27ac4f284ad07d62cac37d874b00da080c3ee8b410bda256418c8171028e23744b588df15a60f4c38b41038596024c0d381ad035e12b415182cd09060004122821d0c62105c081877503d62f6c38d89910dd62b1210eca25085e16a4150841f04b1040e50f81ad035e120c51184ad048a0b3450b89590bda35b4514888d144a146c35584eb04b21d9420f8a4c8127256450e80dd144a146c45680050df62d8c0f3821d012620244028b6f0c62040c5b542e988860d8c6bb413784ce288c1228001066a289428d82f105d20d8c1868259085e04dc56943d38efe12aa049ca25143a146c45680928597288c2218a1d01ba28944e9851b144235b45668335049e0f4c00082cb06c6099c1788d7704b2069c2d48ad3054618c409b43d39446110c5128a1d0a3628840028d6d115a12b41f58b6303ce0d9410e8d770592024a09bc4170ac5024e64b8ac7144a28744e980930e2d008650b8a21000a288c6b68acd13de04dc10a81a514a618ac14284f308220d5c09282cd004218742f6895911c2235209bca17144a28744e9851b144200145118d6d058a0ca444686ab11ea23a438b821b0822287c1e9813700da17b44ac817088cf1dfc3c78a3288bb085405288e309e6104409284668873069410a8a2316c6104409282cd14e22a22217c8090a29105e56384b0882304840d68b62881f22643b78b9a8347285c2f68a29129a068c3b3876f1809101e4d38c1109c90fde50b86d50ece11ec32e43f397ae28520e2c1c510410f4e51180310b920f4c4de43eb8062288c1668a7887a704840188a230b920b345388b2a879706041d142e994460cd4174408185322bbc04043ad8312393c1d683f086a723b41a943bd88d638ba1d6c83903010e1e0de83f08463388c118435383be393c1f8883903790bd61fb8dc1081d0b8e6df86b085af2e544664291972a38f213fcb5b119908c65ad8e3c842736bc6e241e39b5a22fa005c00b10b9077e741890a838f3a0c42041bd9d0620fa0c4ce851215060e742884083033a1441f405f80be286a0b8c60f087105be0068b0e82c3150c48a412b90c21a72085c895144d004e009892a81cb220451340a3912e289a04fc0ff07e502763c386388133033406b835281230124203408d858624f2044c049082101ae08a86da80630034018405394d62882024c3df0f190116511805300d60eb2015c9c10fd9007e47988f50a490016512801f035600ac02280050122226c2a2810b144a1fc44fa85050ebe1adc04482d7013e023469981e3009222ac4538b068123263c50e4005944a00ac0d5898f143e011450e80a5144209a4002408d81122df45eb4045805628940d58a23131e0112040c09d147101ee4b4863f129901ce122805c800b0cb40448a2503561e14512800517e6204c3e48182808b029451281ab000a287451082c50652338c1898045085d01264a98963106d01160d582c50652076404c403b89c622e2017c3e5052100ae512801f142e1d742f689590c6a302c01d8a21005627d464f8733175e31740d187e102c2287c62f832d177e))) (q (q (ReplayFast.packedGroup 6 0x10461b48a36881f2e3c418836287ef03f415d41af944e26940d7880b17710aee35e82ba87e71adc39285fd0b4d0e9651186d507490fae08e865e8417132c3e485f283b7082c0ed852487c32a844fb43d599561a14356407f8a5e1e443428c1d00fd0f4e07580fd048d0eb6285823a8757287435e89c9155229ea1d4c11b07a200f447f43a58cd61eb21ccc11503950aee302878b05750e5664684b4864f28c41ea8326871b10f4225843283eb12940fa8a3085ab271c27f851117e2304416a8614864f0c9c0fe8c3480c710f403143818a7614dc51b437d8ce219bc04184e086eb249420e4363904e283a109ccb5042507160e28d0086a728443e388d086a325a46794323939a28ca18cc0a714590c3616782d11656239a184cb971756092443842f996f21ae2178c35d02b50ba650e80f5042a114c02142e181662de4232823c85972de4184823c856309f42744241875e0ea4120404d821a09a402680b30ae50abe3c585de855b1fd422a42a387320ac2150c09b00150a7e13e80af068213a214cc51109990a562cb84730c290a4619d8316851b257405b413994ca04e4224847484cf02bc4ea4071972e01c2112cc2f172e30742bf822484b725740b14237972e2eac11b4249972e1f0211fc56d048508963cd8225047d01c65d58b0900e1091e1218da30a2214ec5cc84a0847f2e5c3b4423796120d4210ece25052108164ac849683cf2564315894c837302c40598ac0835b09cc634419193e2175201ac661124100861c68b22800b00140108215149e00d2010ca210042289c50e8a25014a26941368422810b269c35e89c9132d00d60108a27010a00d450b8005144a2ecc0f589c70de61fd450e81a702a208540528a530e9618ac0c88a2104d2287a0c8ca1f065a0c5c2698a63032224a40d68a1f0bda0e041be87ed053d06b62f683c88323285c4698968810b28840428a230042289c51281eb02a2203c0528329140d021651080050042289c4f7803514460ca40528a07010a152451289c7058e2cac48889a50f3d057619f82e082532ddc3da8b44824b246c50f4035806a008451389a5000a02944888a21144a271c136879e8013271400441219b6a36dc17f82f910e606440d6406f84a2093c2f689a51a9100d60938a170042289c51281e7134e1fd401a85ed12b2215c0908a21143e09a41968021144e079c4d38035142e25642f6897311aa28943fa86f302a2069c0374121944e27bc23e893307e501be0528021144a289c3fa89a714da04a450b8b11062e1d2c03784d3171626045314035804228940f58021144e287c2f28a210e2a3534459803504d20cb400280a51b9628940f38bb3143a1c3c3fa8d9f1a72049c72b812514da04840948c1b05be285c65786f302a2069c5888c370e0a30344eb874b062e0c8c1008d891756134c29084e3053222dc42d8659149231c46758a3b178610541028a1d01ea100c1d581b90756100c1d2844d15ee28c41f0815d055906e611b81b8840b38bc1a98ac3171e17b44ac8da91452364c0e788fa82bb057420d41e7944a079c01081eb944e201c4f7815083cf288c0928121014a30dc51041af953a289a0d6ccfd10210176128805c834732c40cece57075905c64f2840e826f17b44ac819a820722b43f8885e812b25644cc40898f1e22bc4cd407f8112314203ec441086501be3ba81fb00f900c61ba82428057395c41c4021800a01bc0d2821516c6043450b8129082200845128a1f08ba1fc41828a2100620294232874b026e00ac3f086ba805701fc5108a1f065a09a400280a5006201bc10a841108ca0c7419d833f034a2d8c0868a170e96275c0948021144a11743f883051866179c0158069165602545ba8247052a16ec26b407f8042287c0378005034a117410a8b63021a285c052874b025228943f888ad00fe299c28b810301ae2564553407f9442287c00280a5006201bc10a841108ca06945b1810d142e1d2c0948021144a11743f88305115a301c1a7809504b601a403f85e10056299c4ac8a2880ff00845128005143e01bc22e88ad180e0d3c3f884eb144209a4052810d142e04a40d28a5300622f5c20b8a6704c230cc01a807f12c21a241208069152a2caa09bca1712be271c68c84330ba217b44ac87f682072f5c20b402b943e09a4196826118661064491897d00561a2204ac10d142e04a44da8b2b152a12fc2f6820480ff285c2f389490cba27944f586a507ed01be002806f021a30a453a406f80fe285c5128a1d13a6146c010806f115a1fc404987ff012a040c533406f80fe287c5108021143a28944e9851b0062331c614806f014a0cb4134819d04ba079c503831717e617f416984d30f92185440f410381ba2f5c3188416812b28742fe82a3034e067203fca21143e00c4010812100de285c50e80dd025228944e9851b115a1fc404987ff0f4a2f5c4328861082e307c2fe85e70e2e1dfc3c78a1900fe27941fb890d0d4a2002037c0a508ca0cb450340678302009672786b4804300844c78a251685008604a8a1712b217b40028025034a294c10a8021144a28845118d6d115a10445b18129024a0c6403f82cd0502287c19a813700ce28840028a231ada008401281a5042a2d8c50b8959111601fa033c1a305ce14440338b2b048a2c4c0378a23143e0cd450b89590bda289408189071716) (ReplayFast.packedGroup 6 0x31c46758a3b178609fc63f81a5143e31b41d78a690b5a36a45c782310a461604725850f105e208454585cb185e2c0417c877501a22cbc02385f116da0ba213cca1f144609a418589a70da2069428286d7063602c4059833717fa2494547861f10ca09e41498b2116f22dec1f1420b9446269c51289c70da2285c0ed8a63197a386c1858dcb1b12367c3878c1d16b22eac5cb8b090cc20f7c3d58049001632bc52484091a721f9c5b882bf0b1e287c51087151a9a31c46758a3b178609fc63f81a50a0a31b41d78a690b5a36a45c782310a461604725850f105e208454585cb185e2c043ba820b0f161af42ef8722841732bc642820d072e0b9c65584cd0b622d7a0cfc9c712d217ec0cf85fb099625a43e48a590415067e480819f038606dc30585a70d0512865118c43188a29745258cbd0d361a8425085cf0a62228c519430b934e132c4f784e50d920c2a1f1c90307c5169e3218816886b143c72541cd942e18ac511876d0bda154c3d184ab0e8214442d780c7114622842ae81cd0d1e14c42dd84cc87ef32ac6368396868f1e1c62f897081e703cc1a38c85143a020465789fb096a08542d383f6852726945198b210ee60a4a132ca0104c90db6511824308c22f9c3db8c5b0ff21b3c306836f06da2de433d43d384361e1c4fd420d943a069410a8d24828b03ec1e941438026114c1ab820d15220d240d0843505a20b3c1a5843f07162dec56b82b703e903ce33080810f562c8c6428347087205dc3428ca2808728740d2826908a627ec05880b3124a0d2c23480f3022a03445978303008607bc20c814502860a222ddc8b114650c3e18780b3016224942164553942e25643158c22880331c45348ab503c6100415f8d8b11921c3c2a945a98eda170a2d3cc2f0d5915ce4d28be71446002450b89590c561db42f6857308d619745f6858509561a2c34785cf0a2214c435345a584d228744fd80b116f22dec0798b2f01a207bc0218145028632ea110c3330b920c941628a1d002606941348453043627ec05880b316f22dec49280f3165e07bc0318ab9008605140a18221051110062d6856d042610021e5cab50b5a15b410983ca8b47372c65b8ac28b17362c2d64509956a0dd41098bc31962148c2798da9057e232427a83f10a12392c2078a608b13148c725858087e726c41f9402b8a2a00ac27a83f10a12163c72541db9446218c0ed8a0c8b0b285c223864d0485160e50482430bf21c822c0c4f50a120fc22b9c9e309f1019e53080668adb367c279456398da05b22adca2301f603f44ae80b7047d1466511851903a22ee2200c2bf0801068e46481a28803232420043f78a1633ac51d8bc3082a1d242d68da9171e2b0c476818907ee0fc22abc5b10b550f2e15f8bc307950fde0c0858f0a450e8e51d818917860fdc1d143cb996209fc0c185230795019e72580668aa728ec200c18917860fc41fbccb10a46060213dc0eb07ed057625b827a820703e407f81028027100410c815c801b0034009454385f6389459c41c79ca2071a015ce51005514f672886b48a5f393c0e341839c9e060a286ce4f0a19148e727802a8a2b389471b450f9c4620ca285cd430fd1142672b873e8313395c0c441df9cae077a27ace571075078e68b81e289e71fbc0f144e389c6078a277cd17116d0126024870689d31f0c3fe44d78f8636521bac9451b2904e609c8a2480ff13a403f42958b260a5217bc375144d017e02f8a268023004400b82f687e7279426b435193a60fca178c2f1144d0c261848070855b0fd41a8416f855a289a03ec07d144d003e007816e81470b1405141a18342277a004c8b1001105c64ad81708413082450f44e98102212a26dc2e50079135e44f89570f4d130e3f88c8689631d7c5118505136a14f425687d70a460192256ca23136a1ec2179c4af09860bca11fc23f144511061b381ce83a3288c4da87fb03a10ebe6368b97183a0f7c63b8a170882286a132cbe30fa5095608d8976817f02fc67e83af04aa0992255ca17144625644da84828943288c57c86cf0fad117e6218c4508be182217acd9f05e9125e2698162890f13bc513426f84de09d4557446b8eda11aa241ca230a0a0ddc0b284628643292c1e98cbc852309a41908290830f1fd44d18be712b218ac3b684830f6a311c506855d0496061a241c505091501561348054815b277c1f28269021a013458080ad155e052411e807519d1105e50b876d10ae20ac4bc8b44823309a41bd8325082e003c08c80b3006605bc274829d005d0dee058837a88ff289c35e8d8286871e2c40784950636131c1a141af835e131c12b446792721ef21d6ca170eda119a188c4cb075901565688055018509ee2628310848b091413d447d842a09a4192810d009a247c528814903dd11ee4078807084111e625989da84971a2c34787428103020401a41cf84d629fa0bfca1f15a2030c0e7824b0b6205fa235c68d096e061a233c637174511760d380c48323064451340779c36163c03b41c59b3e07121e8cc6d072d0d561e8835515cd113651389ef08e10e5e5cb8bab16121e7208fc39714ba047a13dc2c304f50c462d88835062111065cb8b0900fd0e566428b9707be2eac63f8049072910e60248c8c885f0844534441f92d2271c2fd820b11ed103631d8588857718144e4840d05762d8220bc359019d)) (q (ReplayFast.packedGroup 6 0xb445bd81a5039607bc0d9806a81c7003c5128a2312d2002436889c7044e038c45088a3033a107c2fd8641098e2a94487890d036e28cc3c08686833b285c6578d89034a003c5128a230e1e30745ac8dcb1b3e271c368822701c622844518d39033a271c36882270b9e00242658969081a058c2ef89f908c2131c5e4419d972e19841ef87ab16122eac024800b149210243f38b71143e288438a8e2f12d2386c2c782bf119235346388ceb14762f0c65885230b02392c5308b8f1b5216b45348395055e0aea0b1ca1f0f020f4c26a80b101662a9455b8b750c0e0d3c035846515d5038e51186d1007d037e51189690a0a173c23185790af613142ef8775095e051c10d83d3160207bc058864316f61a040008566807f288c4d384cb12d21414679840d095a1f5c11d84af1629007e1f281a51602043434b81491a0e09bc2a3401d83d2190c014400f834a288c2828a1f08a6289400785330a6a14ec29c801d136a00fc3b6801f01be1fe456787f308922b6436b8b450bc2134c28889590c1e23a447287ca81bf288c28281a5144a003c4da803f0eda007c31580d18f461574255401f8c5614e429d853512d2287c1e989fb144208541348cdf0ee2118405f801f02c6123c2698052817f1fe4224867b0c021234328868280a7164c1f7403f9446069422989b5003a003c29c8dcb0a7614d42998a250e1e2c244b485051b1232bc5cb8661143e285c60e8b5907a627ec51083df1756085438a82690f560124617800b1492367c20480530ff22b3c3f986cf15b20e7c33d861307220e6c70d860d098a0c0472187b7177234e46a6849316be0acc6428395123229a45b8871d147616b415f8c6d178636a417d827f171e00fa029c1a5144a003c29d8a171442007429c8a1f04d2367c38a89fb0432083c10a8b59183a372c2298caf00a60d5c56c834907ca06843ec8465087e00cc57b828b12fa0cdc3dc4053972e19841ef87ab16122eac024800b149210246178a230e1e362470d858f17ce34e43f38b71057e35346388ceb14762f0c13f818907e206042918231171e36a42d68a690df20e5436c8cbc807f08740ce401d801e14e429d8a23144a114c0d28969143e1b444d389c7003a18ac2408a210c2a09a400087c90a4a076c14a8867088e165433f8bef042a29bc30c8d57007e134c237401d944a271c51189a70da2003c29c853b0a6a14cc0d28505195e287c5cb8a17183a2d641e989fb175631fc10a8c2f003231b40cf83af144209a40688d891b3e288c3878b970cc20f7c3d58b090092002c52484090bde2dc46a680531476372c5e18415143e09a438a83b3185e269c4e381db12d214140018a5d098a172c30987490f9214a42d688691a722a2c6d480bf10422e3c41782d7043a148c2c08e4b0a86321400e84ac81a3118424b8a6680530f4c4fd82150cfd00765fd8bf280332e5c33083df0f562c24024800b1492102451189a7138e076c6cf85391b9614ec38785051b12287c70d858f081a34e430a8a210fce1f2429484ad0e2a09a45b888671a9a2fec15f8cbd18e22fcc37c8ceb190a29a451d86ad0b5a2f0c5458da904fe20845c7882f0462143c2c4400f9446289422981a50a0a32bc5cb8661143e003c3b685a90032306c42687ab003a2894007801914461b442b9401d944209a400e83b306ae2b642b187d908b21b3c16882cf18da292406880f5080629bc17c8b2b060603bc07185f107120e145b6802905d20902068cd891b3e288c3878d39195e2e5c33087ab001612a43f38b71143e09a438a862b0f222c244b48505185e15fc52b8577123228ec6a68a690b5a36a4209841501a2218c43385e308c10346511870f1b1232bc5cb8c5b17fa372c2e68b8f17560b5c2e5818915160fc44108181013320bc10e85228033288c2d4862b08a606944b48505143e026451185a90c5606944b48505143e1b444d389c7061628840ed8269003202b40d082e107a6067c295846104b500664e38c3312b2118400c8d8081332884134801d06ae2b6405683e50342116436781cb05c205241e984670ee2118200eca230b5206942828c33136a25642f6846106da2ddc30785110e52205447488e50ab100664748524801f288c5128453034a25a42828a1f142e2d640688a2104d200641ab8ad907ca068422c86cf05a20b3c0e582e106962dec17c877507a600cc00785df08ce132406f84608033287c5118a25034a285c5ac80d10a0a288413487151b3e30745848caf1c3626d400c8a23136a2d640d28505143e085458080430eea1b643c58b6d0bbe17ac1b64019985e026400c801d14ba292c105836d09a622c455588a904be03f415184a084172d640d28a5d1496082c07e836c81333624511870f17562e5c33083df0f5601240058a49081234e43f38b711a9a31c46758a3b07f6163c37c8a690b5a36a4209827f03120fc40c0852304622e3c1718dcb10422a2c3568c8501321462105c32107c232f2068ca23144a285c5ac81a50a0a287c36889a7138e288413480d103420b841e989fb0bbe08540cf8463051a11d2068ca1f1446289450b86d1134e271c0ed8a2104d21c546cf830b1b96002438781a5161214146c48e1b0b1e082c2698aab115209e421482d1059e128450b8b7b183a2d645d58b970cc20f7c3d58049001632bc52484091a721f9c5b882bf1a9a) (ReplayFast.packedGroup 6 0xa6511800b144e269c000862b0eda120404c8423143a25a4063853b0c2a15742948a25104605bc4e386f308c22d2c14a81a70d1a24a401485d2818f1db45118a27134e16a451289c708c2076c29485cf1a5e2f4a04cca2709021db43158a23134e141424684b70966200c00c8445188e1eb403a82430c2a21ec43f81d30c5a1f741258a33052e260a000ca23001600045d98a248003002c00081eb144900de01b8ad111e2030a000cdcb195e2e5c60e83df0cc2216c52481f1143a285c0058b091b12288c50f800101ee03ec0df84ed144a367c38786f3034e323c5108395016e34e438a85ef0a161acc35f891909de36a454b8b8f0826105416b81df07e22a2c0de8821013102de6428c1d195e0fda000c00b144e00040048a2480eb11140eb4001943a285c511800b144e269c4b4840d018e000429a853b0c2a200c3da8a0d144a115458b89c70d7611840d3829501a10006511800b144e00043fa8a248003288c0058a27018e02dc50e8a17134e289458b84cb138e2f9c0d38c8f01be228403a80010a4e1f2423088650bbe0a5c1e98903016202cc0678ab680eb3624511800b144e367c6578b97183a0f7c33081f110b6292469c87e7144a1c3c5b88b09142e287458b81a7191e0e5448c8a3b1b962f0c20a89a717ce132c06f8bfb143e103451082690e2a163c05b8c850476094c2638d4d09c229a41e985ad016236a45c782d703be0fc40de852315860874717882f019e208411e807515161bb456883d11955034649f8c210051031e4f18957137502fe4328861001d02de6578b97183a0f7c33081f110b6292469c87e70016163c70d8dcb143a285c5848d891446287c5128d9f0e1e2c5c5108b71034e1c5415f8c8f072a246451d8bc304fe077c1f881bd0a4608c45c78da90b5a3534534409184fe08c4024c1df0a460e1a00cca2713d2270c365400f8d260dac659400b80162d0c512400b9446141451280190eda0124029846d144600646578b970cc21414512876d0092014c42685390a6a14cc29d8aad0c56003c71781a512d202443fa87f9159e1fcc2248b930c02178423b8c8510b62a9430d8a490016346428f8a81109e2884633867b0dc22304306400b944634e45cb86610f56002c25487e71b961c3c6c48e1b120e2d7c6368a0518a2246401d82bf03422f0c6cf8a3a8123288c2828a2500321db402480530c560342029c5390a7614d4299862b034a25a41e989fb144208543b88cdf08c2024405f805281230f4c31589fb042a337c4b4877108c200a430986510a4e12344e689bf1142228c25c40538b2e014a024c0190eda18ac5118a25001e069428280b7144600643158a25034a25a450f8b590056012444d87f10122038c10a80f28093287c5118a2500322d6401583e5001e012205bc0b70312226c3f88171199a031c2da85b306ee06cc4aa8a0b0749062651180b70c5625a450f8189015e06d4071830d0dae0d0451041b5943e031c5fd8c03144106263b6846d144616a43b6815f0ff234640c487c70a3e0eb422441b392aa256c4e689bf052e001c50c41898b9e090c3ed85110966133422488490a3d057e51189b517ce0732063ca230b521414416872902be1fe468c80c682bf173c2d985b5144611843b689690a0a11d4231815f0f9e27344df89b3043e2a6450c8330816f16a44b48c33005626d41ce8461015e2ddc25f82810a221ca440a8abf016d03ce00f830713f5038e3248aa10ee1031e4b48505105a11e42e784490c022a02048ca230b5211843b6850513b620b439484630f9e194432985b50b66173c0af8475136626b410f82710645012651185a90eda25a42828a1f136a0e744ac85ed01060a040cd84610a2216bc2a784cd130a134c23387f9063500ae2d48c33136a25642f68ac5097e183c2e785110e52031c2988903099a228445187310b750066512800f010632bc0078e2f144a30745118a1716b22eac07181a50a76287c510871513f6085400c8c2f0432367c29c8dcb05222e5c33083df0f562c24024800b149210243878d8900561fd43fc8a91140e112c0da832b1a9a124c22f8b71012203ca015ca1f1446289450b80e30a72069429d8a21052227ec1078219195e003c7178c1d16b22eac1e98715042a00640c48269172e31fc0d9855f016e134c1d78d891b3e288c3878b970cc20f7c3d58b090092002c52484091a721f9c5b88919147614e46e58bc3082a23246368c2f0a6a26d45f38d4d14d216b46d48b8f158600ac291882f09ea20841f88a8b0302172c16a8cbc836714cc29a8969144614144da8be7095a1c7c11f418987ca390c72283b50a420edc1324019985e367c29c8dcb172e19841ef87ab161201240058a490812288c3878d891c3634e46a6849318e22dc467582bf14762f0c0d086d10031038e5118a25142e2d6400781a501c6226c3f888ad0311068e51187f1034a2d6444d88ad0313288c4da808317ce08fc06f85cf0a2e16aa071cd89001e28945118a1716b2367c3878c1d172e19841ef87ab16122eac024800b195e29242048d390fce2dc40718dcb031230745cb8a1716b231fc5d58caf075d062648c8a3b17861054511870f1c5e362450f858f0311068670d858f0345067e60e8b9718fe2eac65783ae833b1e2c1df4189919206241f88a211a9a060438a8a690a4616b42d1406b859e)))) (q (q (ReplayFast.packedGroup 6 0x4e009809502a905e61348ba882ab000450f8325144a004c50e815502f206240798269144106260aa89e313d2004c50e8a2502f218ac4b480e30267000424084cb0eda18ac4b4839d12b217b423589a5019619741d6868b0d1e08ec0e985290e162362065c9590c5611ac50f8a2104d2271c12783250eda0f9448f8149026604642838c170a76090c2e780ca82f3000450f83250c5625a41ce89590bda11ac1408171144e06941628829063602d426980e3025225ac121835311a905c64ac862b08d617b424089e913c60bac6c08b6703a6166c27f81698eda132c30a8bdd0475055600980de81e7289c0d282c503720c5206fc96903cd010e55a81e307960afc6c588c90e1e0e8a009ca1d01be28940f58a1716b2004a00ec4e316e224646da8db705fe2954108401381be14e451288ad025203cc0008a1703d628740d282c50026223400e8713037234641e982270bbe020c121401d9c36037c50f8a25144207ac0008caf172e198401a81f110b6292450b8b09183a0e542f78bab01e61c546178c851a7200743dd8e2f010635345348ab51b3e13cc0a28d8b0e1e28ec1fd81a1082636a41ba8a8b07aa31b41cb4013943e037c5128a2104d207ac00082c5064a03cc50b8333143a0694009824f15b206e4225845113f6083c57b86ec8027287c06f8a25144207ac0008caf172e198401a81f110b6292450b8b09183a0e542f780f30e2a34e46cf81551b3e32bc5cb8661006a216c5248a17161230741ca80df1a721eec70d8a2503d607c42f78539115a2eac0798a1f14421c546178c8500021c3c28084ef1a9a29a455a8a3b07f605a413482c5064a0ccc50e81a50026010c229830f136e083c18e843d05ca0cec5dd41699c5e06842098da906ea2a2c1ea8c6d072d05566c5891909c600747178083028b34e470d8a1d1a9a29a42d682131b520fec0d084131a022e7c4108c95027702dc545401d943e09a41628325066628740d289690026010c229830f073e11a44db820f063a0e441cd843d15ee0cec252830107ba106c144819702760072079c0df144a07ac50b8a1d16b2037c5128a1701db27bc58f84cb100e271c51088ad0a7207ac4b48001143e359c2068c1117ae1f24070894f0f8a0d1445e8ab7120208842fd866d02d1037e0008a1f01be28945108d9f04d21c54584853b064a307450b8caf172e198401a885b149207c46178c85143a31a46018bab072a17bc636822507aa142c6a68749156a078c014ca1f1b3e372c69c8a8b09ae084c6d48bc3082a103c02481191c5e00a206fccaf172e198401a885b1492285c0008a1f064a287451280df1442300c60e8b09072a34e43dd826907ca1c240768a27138e07c42f78bab1b3e046471787151b9630bc6428c170e3a1ab43598ab503c62a2c26b82131b522f0c20a840f005103b60008a1f064a09a41bd8ca1049e0694162844317622eb4212801184d20dec19286ed002222d45bd843a81bf28940008a1f064a372c60e8a17195e2e5c330803510b629240f889691c36367c510871504d2300c5d58b09072a17bc06f8a27134a10342658d390f7605c426988a915562f846a680a314d2278c55a81e3057e03b45138009161230bc6428b9701f603ac2d7879714762f0c0248b8f1b5216b41ba8d8b078214c40a240ed81da03cc6c586bb05b208ec16e84c714ee05544a54171995e2e5c330803510b6292450b8001143e0c945108c03183a2c241ca8a2501be34e43dd8a27099610340f885ef175609a438a8d9f1c36372c6a68a69156a078c15f812901da03cc6c586bb02f2132c20689a5138e25a43fa86bb04760b745948a77129612bc4e08be5050e0944592414583ca1ab2079cc1d142e30bc6428b9701e504a62d7829881db353469c8c1d142e30bc6428caf172e04a46178c85172e1c3c3148a3b12522f0c15c804914ba03b2094cd8b01e716b41098da9178601245c7836305fe1a641e040ed971e1ab46d48a8b06e9037e0008a1f064a28846018a25195e372c50b8d9f183a2c241ca8a1d034a0b1406f826906f6033c17b8e2f172e198401a81f110b629242f787150b1e386c69c8d4d0801037e50f8001064a0b140678a2117b20cfc269826918d228740d28caf172e198401a81f110b6292450b8c03183a2c241ca85ef17560dec38a8a251b3e163c70d8dcb185e32144e389a5081a132c69c87bb01be0cfc4b48aa1098a131c4ae896b0476034468f40df828a03447178083182e0c8412386ad00061acc02a850918da08da068c2c5143e0ccc50e81a504d20c94229892516d208842d2806316f22dec2ef820f15ee06a44b580ed0dd9033e13a8bca818f1acc35f40b9936a12fa056c42f0b59027e3f08c128133074405c4091936a1db409484bf0a6616a2024ce1b0b1e0242014cac311da163c0244019944e269c3b68c33158a357c2e780190a6a34ba00cca270a0a122a005c5ed0e81001e50f889b17f6300a000ca230016289c00087f5144900064b480010c5600a4071800b144e288c1d58c3314421db44d38a1f000e28940b786f3034e031c4948377013e02b4259841e800f288c00580010eda00a4513862b0132269c00c84810a0a123462387ad096608ec0e9862d0fba289443288610daa0a5c00340c7944a12041888b4b104614a204cca2709962892014c00b144e288c01487f51449) (q (ReplayFast.packedGroup 6 0x25a4013875f0cf62d3c4d48105008624a415c8ad91a32114c09c8101008b33cc60b84e0808700045118a25097614dc5a781050f2a16d4282805b0f0e177c028863f12d21d7c04e8b19129a08ec22481d30b3e1f3c11a86e90dc219ac0958461045a17ec311402380ca0ae2005ca47086d00060118a2503d600040058a1f04ce2882014c403094603c409a401f8a3622b45be89d3011214e400f88a502521f2442a81568017002c0118a2516fa14e44568093003d008e0008a1f00460c946018a208047000450f8a2104d2002c0118a2513a60c9401484d306360b2423f4029804628940058a270996287c510826900020c944e9866308fe0b2405a81ae8047287c00082c5064a033c512800b144209a45f08a0706f6134c29d802312d21e2c5a188c705ee2a32011c001143e0c941628a21140e14ec5f084d3144a002c28d89d309962fc400fc257098e2ee200bca1f064a05e2009c5a90171002e009800b0129004e50e8a25001607ac0d28013042a000450b89fb002e06e450e8a25001607ac50b8b59001628940764017943e0004512800b03d628841338caf172e198460e83df10b6292469c8d4d18e2287c51087150026285c0c28c7f042229a455a81f10fce0004512800b03d628740d28539042a27ec2788775003e005c71788ad1b3e078c4b48083025205146c5850511361fc466680650b9e1f544b587c7021e077200fc00b144a285c0f58a1d16b203b200bca1d034a0854201845301ea0ba42e4841d00820dbc17b80231afe00cc0be813d197500464e385a908ea16bc28285a908c214a40b4400b8002287c5108a1d0026004400f8017058611f4512800b144e0b240a889e313d21db40148132802f010c0008a21143a004c512800b0022007c00b8a270012037c4f18045026501564e387f50b52299a022c62b083e12cc1c740438002287c5108325143a004c512800b0022007c00b8215144e093c1348be106f60d645958a07059609740678a5106b603bc2f880f508061db4004804313c600a409940438c5625a43b68a1f157a03940ea8105051e197c14e8d3a805318ac4ac8376802f287c5f084d3064a281c29d80cf18061db4134824f144e271c10a810d07ca11f4376891f0292050408c808b002e0a7454f817b0de625a4094815d0c0e03a454088fd0832090c02285d10e55007e6578b970cc230741ef885b149234e450f8a21002209a40008325143a285c01b8c8518da281462887bb03e21f9c6cf800b144a300c1cb8cab0d6613a42798028802328940058a27002225a406f8171073900466578b970cc230741ef81f11a72216c52487e70026285c0c2800b144e269451289c70002287c1928a1d14421c541348c031b3e31fc10887bb00220b243cf8d4d14d22ad40f18029016e326464d8ad100aa277439d82db0dd900466578b970cc230741ef885b149234e40098a17030a000450f8325180631fc10887bb1b3e09a438a81f10fce002c5128a1d063e2e9c6a68a69156a078c01480b700aa0f9c0c4400b943a289400082c5008600445108a1f064a281c5f084d304d202d4043824f08861c4c0d28d190026007c079837b019e24745ba84cb143e09a41d6800b0f920964687823a8017261c4f189e90eda291c005859b12d612dc6bd400b930e291c2f6895912f61db428e88d111b224dc558800b1452062a043ccaf172e198450f80011442099c5848bab010207c469c885b14921f9c134837b058a0c946cf87150022033c50e81a51b9628946428e1b0b1e025c17b8e2f01a2287c0008a2104d20dec1628325019e28740d2809705ee38bc6578b970cc2099c5848bab010207c469c885b14921f9c6cf80110086372c5128013190a0ccc6368a051a9a021a068cc1b18fe10e42bb8d4d0801030e46887de812f00442f689590b1e386c6578b970cc2287c0008a2104ce2c245d5808103e234e442d8a490fce0b14192804304d202d45f084d31b3e1c543b68dcb144a004c6428a1d138e27a44f1897b130e01bc6c088cb0996030c4818c1b082e31fc21c8d8b0aee007448c82bf1a9a29a42d682131b522f0c13f80971c5e32c429185811c9629845c786210f2e1aa425b8654812f08344748b56810f13c40a58149021a10ec4ac858f1c36069469c8caf0186021c1288b7705de2844483844b08a233f415e8c510801004650f8001058a0c940678a1d034a34e45128013042a32bc5cb8661142e30740c28333191e27ec1ef809718fe084405881f10fce28845f0815506760cfc7178189016e00446cf8d390f761acc50f87151b96386c2c78a8b0a11010e02180de818713c40a4814b050d010e50f8001144209a41bd82c5064a033c50e81a5142e0ccc0088b97143e0004510826716122eac0408caf183a31fc0098a17030a084469c8a1d058a2f8419d833f0666062405b86b3042a0c94067826906f60554717866110b629243dd81f10fce367c38a8dcb144a386c0218d39172e287c0008a2104ce2c245d58081195e307463f8013142e06141088a1d144a0c941628be104d2281c29d8d4d14d226944e3858f1c36198442d8a490f7607c43f3837b067e134c6cf8715019e372c4b4812901a2020c60b837d048638bc2aa80030a121c24061813a8087163c0214011849e24745ba8010831309a402a81c907ba2fda0aaca1d034a114c2e489250b49) (ReplayFast.packedGroup 6 0x9ac0088969088233cc4a08a23143626d45f385cf00b602140008a1f07ae288c4da8a25168614143b680ef00a626140354085983a2e5c3308c6d01362c245d5808102da288c00080111282289450d89b517ce016c6578a49143e288413583d712d2110467980670e1e367c6c482a11a72222438a8d4d11662dc47178dcb1286163c6178505033e24645348a3b0b5a2f0c6d485a3082a2e3c476818300a20fc470d818107520094128824d1c961d8c67e871d0a86219c0ce8c8480ff287c000826b12d20f5c51189b5144a019c465835519e501ae433846680b7286c51282c100b6021a028ce2f1b96289469c858f14461c3c6c48caf033e29240284067944a288c35d89b50a0a132c3fa840d04762ca44bf84af007f11842334029943e0004135803e8023287c0008a21144a288c4b48a1b0c52110467980450022288c5128629143e0004510826b143600a45a14045944626d45128b4311361fc429c87d7034616c43ca40299a9a01143fc803f1446289402287f9159e286c51080011b3e287c13585051c3601fc033802914061242022ca25143e0004510826b144625a4314844119e6004450d8b430936069408d89b50a0a2f9c03f83a906ba09441c58d37032a0d243b1815b0fb20bb445188a108c230542628163008a14dc29d806b052207f40fa407f943628946cf8e1b00ce32bc04e805b0085019e5108a1f0002288c5128629088238bc2c7870f1b122e5c3308c6d01362c245d5808102da0a8450d8d3911121c544598b711b960afc4648011185e0924524807f00a324645348a3b0b5a2f0c6d485a303062e3c03383f0807f0ea41c582f0806f12440284011943e00045108a25144625a43148441143626d428289c70fea1b743648c1517ce33cc2e7803709f205a406d8187002100de60e8d89144a286c69c8b970cc231b404d8b09175602040b68a231a7e32bc5248505185e092404280d712321c3c642830916860f540638a97054222243f3803b143e0004510826b0c5211044da87f517ce38bc2c78715061600fc6e58337178610546cf88c91b522e3c5618d4d1516208441785151c96009428683f100ee0ea401b824d0e3a19f2078ca170eda288c2828a25168611742c78001043a060c1f88181004a057c72587f9077a1452077c5ed136a2564315846b01c6066a076c001143e01344f040cf85ae087429780cf07e238bc0de8355004a386c21a40e59a72031a067c8ed019d037e51383830f3d035e6368081190a281450d84b5023e32bc3398c1c81a3000450f824f0446034a067c515038e0fc40de853d0b1e392a066c62b12d22b1429540c1936a226c315895908d625a43b680e30a7225e409b40bf86e20dcc1e2831880c7069421d8063064d02de2f689590c5611ac5b340978732312a045c4191a4d022651d82130e1e162a007c51109bd000650d800101522894000800f0355021e35d852c80f30d8c5c78121151501d6257859c80a3288c03a8acf00a1016e2a0864712d21e1c26385d709c1014651189b500a214143af879500ca26a402d80290b9e16d415c896b06d621f4590407580a2288c282875f0f2a01944d4805b0b4216d415c88651641010e51189b5097614dc02885050ebe112411d8be700861ed44518b250ec6173c230857d147a051c0a984e1020e127a021c537144614143af89b5095a115c03a4029944626d4153400f800228940138a1f001e0c941628a071441003e0008a25001e00a429b8a1f004e288c3fc86d709a61adc3c180431a222882021c9d30bbe04a428d82630f8e160a014c0010a6e28940008a23001e00a45108007096100a64e986050d6e1e0c2ef8351094e144a007ca250002288c4b48027143e003c3a88a2104d200a43fc84c319ba134c3c38079010e152c26382e710a2083402140878fe618fc2248c5f0c022e8203cca21143e09a45118a2500521fe466e800112d2003c3a885050ebe009c33d80650986134c0948787143a18fc03c854b098e175c42881a5144614144b489b506da011203cc7f30c7e112462f86011741010e4b480448053287c5108269000225a40078751143a06945118505144a009c3af80790086094c04382150112001c66e804f00ca199416882cf08ca285c59587990052011a044c0011446033406b89690ea22894282875f0eb218f42d88569136a1cbc677408780f2010c510800112d2003c3a88a230a0a289431f875f0112001c3ca8065010d022606680d7000225a43a88a230a0a18fc512875900a21e1c31e85b10b6a16cc26385d70ad230f40b3866b045e20da043c5870b22175c1e64079944a003c35d8a228087000462f8a230c7e289429686011741003e50e8a250002288c021800e808f288c4da8cf308c5010e10b82810a0a18fc4b480270ebe287c29b8787008628841a08007009e321c3ca80650b6e16442c3858d01820fbc03c846104c217ec0238687036e2a92021c7870a6e0a04282863f004e1d7c5108341000e321c3ca80650b22161c2c683ef17821182007c0011446289401383c3143a0a0429b87871442287c148808705a6003c2ef855b034a288c4b48a1f136a057c5f381430381003e0008537144a1e1c2ef80510502288c4da855b17ce0ae44b582431252255c2fd8043017e22841b5887d001d021e0008a25143a069451085370f0e177c51183c30c7e))) (q (q (ReplayFast.packedGroup 6 0x33fc34f401f942e17b4315895908d625a451288ad025200a44b58acb058a030a00dc001000628940088539034a0dcc1b8801b143e288413380068037177c5bc83d28007287c0038a2104ce00440018a251436006c00f4003943e000451080071436289450e81a509ba008c00181270222285c2f6802b009e000450f8111142e0ff41358969004e18ac12f87410d22199c4c488f701d2022a015c0071436287c0008a210006044450e81a5002214e40118a2509ba22b4014ca250252009a001c007143e288413380031436001c0118a25143a069426e8011115a14e40948027944a305c2a94003800e287c51082670002288450f8a25023609ac1eb83c7055a008c0038a1d034a137460b85c507da004429c8c6d190a2e5c01a8a050cc2026c0b68d4d1c5e1c542c78e1b0026362c1508a1b175601c445683e9025210242498cbd0486000c2ef821b07a61e1c69c8a0303de31c43868775108629a40bf856d0b5a32ac10983c107f6209c46481c51962009c60e862b12b211aa013c00107f2046c6178a1f0e2a163c70d80131b16001c6368b9705ea2984725853d0a1a0fc403b82c500c608cc6cf840a804728940038a1d034a137450f8001144200441428441142e256450d8a1f0002110450b8d8111d217b43b689a5091212dc5b384ff0c1605d40b5401b8ee60fca008ca1b144a2d0c50f8007000228841628273063e0c945d38011144a06b4013801b016602c42df831b0a76286c00c80010b7e35f42698a25158a04a42a94019858a287c000827307ae046c1f680628023001c50f8001035a02cc05885bf064a09cc162831b144a009c50d8a1707ae046c12a80c914420fb418f80108027286c009801903d62892009ca210026287c13380068027289400c8a1b03d6289400c80010a7222b40038a1b004600a4093811d025e04b41668b43002625a459680e300a9004e50d8023003214e444d8729002500a650d8023003214e444d8729143e000413980070052004a011c007144a00643f88a1f0002226c1398a17023600a429c88ad14361414185802b0046289428d86d90aae0ae2011ca1d034a008c1628a170002287c05980b10b7e2f3426d82548047205c1828022805714e451288ad000224c449685008053000450f824f026100660038a1f000209cc1bd83251436141451280290eda006451389c70fea132c5e3802b079e093c5d4848d104a14a4292823b069e094c111802f01a100ae50d80290032289c5e3802a805f0234593402b934e34f42828a251866357c2e78168803300a40038a1f000209cc1bd832518d20b1400c853b01660c6c2df84d3144200bc01580070052006450f800104e631a41bd80b30b7e0c94162831b09a6286c3b68505136a0314141809116ee2074531402f943616a450f80010bda1db41398505144a271c4d387f500aa182c531818d0362070c69689a107fe005c1f583c68057017c12781e101a500a60038a17144200ac00c80288057000408d8a1f04e60dec192824f01a6088c01980b3005e1ea414e82b08053287c00083d7000e287c50d8a27144a269c0b787f5138e0c9400082730056250446586bb17a62ca4257888f14ce0b6462940198002046c50f83d7000e09cc1bd83251436289463482c5004e02cc18d85bf0eb60324510831f07da00460318b42800f28940038a1b03d6287c0008a2104d628945118007144e1fd450d89a7002217340578019066e00a450b811d0eda120c015ca25000224b422a4029944e28942cc86f28033289451389c70002130406f4007943628845128019142e1db43158a230022001c0578001143e09ac1a084c3095500665108a1f000211040088a23000e09ac50d8a25068202bc2618029144a288c0578001143e09ac1a084c30882046c0038505034a300440b802b0a8a019400c402b944a288c00080af143e09ac1a084c30156001c6cb82d1059e2bd408b8d37007900a650e8029144a2d4c50d8b7d05ba026400c853f05e500a65128a23015e000450f826b0682130c05580071b2e0b441678af5022e34dc01e401992d2288c28280471449004650d80110056000451083fd143e09ac5128a23144e1fd44d389c7024e14145d9879f08aa0f0c50e81a7153e24b44a08a3707021dd405980b100c2006442c88cb0d76285c5e983d700ea288c51285cf005100ae50f800104e600440938a23143628945a188c7070228840c9802b0076285c3fc8036807700040088127143e28840c98a251446286c4da8be71686231c1c0815f02221104026808306e20dcc2e78aaf05821d640214037822201341b88373155e2de401b4029930a00fa008ca2514461c3c50d8d39172e1984636809b16122eac040816d054222240088a17033230bc124879102ee1f9c6c48c1b0ed6246401d8c850a0a1db4062858f12d20eb40af8959018218ac07787f30fea05946e580fd18be2d7c65786e3046e367c0728827104228ec2098b8f105e105416b80f08023287c0008a21002225a450d8a25125a250403f8a27088200a467980448053372c5118a25000200444a0892d143e2884135896907ae2e5c3308c6d01362c245d5808102da0a8450d8d39111226d42c7871516861c3c2828d89088238bc6798d9f1a9a22cc5b8806700d61fe40148e1b10b20afc02d88c900a21db4029802a80d7289450f80011442) (ReplayFast.packedGroup 6 0x27c40f589c70c56287c1968269062e134c0258a21143e09a450b806f000a2894052826d03d61c14196831709a60034007804700820544494894118360b7c27d8c2f004227c46578a491a722eac00387bb19e207c43f38291181a1c546e589c7190a28746cf862b0f22163c4d2879f034e275c6a68a3114d20bf455a84ef14762f0c20a804d08d6299a026ca1f008228c417e81c91b1616b46d48b8f05ae077c1f881bd0a4608744178821151632ac636879a8097288c6188a67034e337c346821b040607b2007c151125227a44f189c7142e0bac6c38d810bda26940e98903120a1e7c6088029024604240898da1088d003650f8269065a285c0378a2503d631ac161800d014a09b40a8831709a625a450e862b001e139c0928701053618745938060801f27c44f489e312d2289450b862b014a18744ac85ed164e360428389030eea080c1e4868b001d010e4568042808f287c1ed8b02808b07dc04740438a721402020c201055100fe0d28468807b1fc44da89470077288c230888508c612742818afe803b0074514401393961af428d8012806f09f40d281fb014a046c0f98219041e0b146718ac9144a27cc19d8033064d00d651286270f0e337c4da85ed08c200d416983ef0a2234f41214035944a281c3f8830514ce090c4af845b085900ce1c68a268063285c2f6876d0252186c2c2402f888e14ac2b2821b0c3100a62dc8030804f25a44fa8551131a00a4361854d098e009c624402d809609da015ca17007207ec3c389690c7e053c48985f119a6113c12180d506f100a62a8896913ea26341a387e10e5d009e3278c3c804b0694600803903f60cd4549806d054a15d405e4023866a2dec03985e8803f18ac3c589690c0a274c06e80930022337c1d383b916de07e42894007990a28746178a171836001c6788576803b086c3a5401b94020bb200cc9d30fe21e2c45681031185005e6088484802703fc07d80f70f16160a008c62b12d2038a005ca25115a14ac28884eb08e621b40b98875097213343418601158d001e4298c2f142e306c3c88cf10de9000e4e5847e800300040038a21144a000c50d81eb0016289c50f832504d6271c331847f1286203c2fb80b50685002e0018a1b144a07ac0038a21002228940018a27143600042658a1f04d60dec12783cf143a271c009875301da0d7c1b08223142e2de4129876d002e0ac423d84d30c2e25044a1892d13c627a44f883770cae174c35c85e1034e08ec3cf84870f92038429486ef00161234115856a802700040038a21143e0c94008824f079e286c4478019000e004c6c58c6d190a2e5c0008a21053e2eac5848081140a01c40018a2714361894657870d0cc2026c0b683e9144a34e448c8a1f0e2a367c008826b064a35345348089054210242f78c2f049200746e58bc3082a16b450e8c9d15a232ac5458363079e1c242c789c70232033c60b80830e3a032c60e83928033285c31587a2802300045108a250006001c50d801103d60a7a008c003143628940f58003143628940d5801f1442001c50f8d9f064a372c6a68715172e2eac58480810cc231b404d801b014222cc0b68a49190a281451389a50b1e386c50e800104d6271c0098d8b1a7231c467584e3057e00441dd87090032289451389c70002287c1b4841108f6069c3cf40199c5e305c4648cfd18a229a42d680891b522f0c658852f07e206f40128e4b14c22e3c03c8db51b6e31fc43c80b7183900465128a27001210344e389a50022000450f81110556285c1d683d9134217b405b862b092a042c11d89050a22006419e401f972e1984636809b17562c24040816d05423214502807107d210242498c2f049228840038a1f1b3e0c94000826b06f6372c6a68a251436000c51389c7134a00442c78e1b0e2a004c6c581ab081a32bc69c870d003a246453482bf0b5a02246d48bc304fe01e4118852f07e206f40128e4b14c238bc00f83bb06d22f44158842108f6094c26980a3047625043e487c501c2291c1288ced0aa5007e5128003144e002450d840d12d2001c50f8001144209ac1bd89c7134a004412283f5039e2c9c1e38a17075a268405b862b092a042c11d890511d6144400c85648037000c5138007143628940008a1f195e280c23d81ba8033278c11484b88023289c366880d0f3d000e50d8a251686001c50d8011142e17b43b680031442287c0008a17049e0f3c00b89590911004650f80070022099c51040118002000c51081a5000e286c008862509b10046000800306ba2894003844305da287c1358355182e046c4b48cf30b9e06941e788ff07f2004429c88ad0252090c2ef821b03de1dd402c4011943e2f6419d80188007000c5108a1f04ce001a001c0110036000450d800306ce14e451288ad13a618143d9878b02522a1447c84c50cd202ea00dc011143a000c00083c50a7206941b9837106ce28840038a1b143e007c50f8a21000e099c50e801b143e001c199800100060d9c512808312d200441e28539034a0dcc510826b115a04a44b58243154a1f1c60b86070c0223444e38023144a000c0008367182e26fc4e68011115a286c4048b4d0a2e16d42d98b2115c60bba011cbd7065e094c32084c702c216fc16689ff08660adc15a843d094a043c020854b0931007e50b876d0bda2564244897f003e029c05f802d097a)) (q (ReplayFast.packedGroup 6 0x2e0058a251685002e0038003001a002c51081fb014a069458581cb13ae2a44007c207143e0cb401c8269116a25f2006c00d144a2d0a006c00f00162894001800703f602940d28c01176e0d3458581ed0396086c00880a50006001c512800d144100460528005000606944ec89b51442001c50f832d007209a452d83130a0a1fc400989691722324c0ff89530106119c0088461163e0e82009c7f1014a287c1968a2104d2001c01c85050626001400181a513b226d401f892500ae01a40098011163e25a45c883a1007a220c2314013943e098420c86ed051209444e089fc80231fc44da89eb110a224c4f2803b088a1eb42628865005227e2007c0071442000c5128b4314460294006400b802628940038a210006003c05281fb069a002c50f8269002231aa009ca1d0d7a289462a401193de288c5c88b1f080d003e052800d99c607ec2838a1f004a00540114009943e0cb401c826901cd000e51380a51442289413680030d8a0642001c00d0502001c05280050006289c5128013143a07ec28381150c862edc0048a2104da287c1968039002e30dc18b8a2309a6269c282800f04120f945288a4308ce07b4547886110ca15bc2b088a30d262cfc4238617126a17ec2b2400f944e269c07d80f708aa24a415c400d944a000c5138013143a004451189a7000e2edc0528a2104da07ec50f800f065a00e413485050996003418b84d3003208241f28a511486119c0f68251151e15bc2b8856116522cfc2f988450f5d006651380111446269c00280a5000e07ec2838643069a000c5108969128e252c02e8a2e801b27bc0214003944a000c51380a5144209b436281908007000c50f832d001a0a0405280071442289401c8017062e134c3828a2704da2ffc5db8115186e288c4d38505003608241f28a511486119c1e980188037006c6578a21000e00345128017014a2edc5ff8115186e288c1a686f31b122894511870f1b3e34e45138a1f0bca00145108007001a0cb400b87051756214c6178bb3004229243f38b711b96386c15f8929134e0a04052831709a61c5413681a713020f4c5318d4d18e233ac51d8bc300920ae40668b8f14ba30746d48cf10159006e0528a21000e00345128017176e2ffc08a8c371446289c4d3826d08a9000e0018a1c802f289c3f189ef0fc230442384011944e288400381fb014a0ca4512826d002207ac5124011940e0b0c1638b7b0a0e2bf40c8400d801a289c008801b101e1342008ca27143e001c5ff8115176e004451284311446001451080170e0a0cb413480a5062e134c01c8505134e203c321834d001e00744f189690012288c4a589c112a6119c27b8460803b289c0048a23128e2ed44a489651382255c23386d508c2211c2de8b9c801b2874001ca27014a288450f832d001a203c0018a24801b289c35e800c8037288450f832d014a281c0f58a2480330944230859f0ac22aea00bc1eb144900460528a21143e0cb450381eb1449003e3c3821b1442287c003832d144e02944fd81a7134a0034407879f138e2892006ca07089a2892005c42b012d001e00380050022285a003ca25000e274c5108005142e18ac0528a1f065a09a40058a23176600345128a171442001c50f800b14460014315896900310036503831705a6134c3c5826314c62912005c269065a2894002862b014a002c00f8a248017338c2a48317144e134c3c5827b148a0ce2003ca1d000e289c0d280051442029450f832d04d2002c6718c6b062e288c16984d3001a28940528a21000e289c0058ce31446287c0028a1d04d231ac169832d062e134c0d28acb0f9a005a006ca63002d002e50b80950016221c44887e10fc6222c5668a1f1262003400d8a1d000e289c0d28a251442001450b862b014a0c141a38a67001e03e466f8a13043604fc3a58b4d154d006e0068a1d1442001c513800b1262221c4488a1f04d20cb40d28a17144a18ac51187470e5a305c018400d942e28845128a1d000e00345118a270016222c0d28005014a0c1400b400d92be289c24d8a1f04d20cb40d280a5058a00cc26c84dd063a0f1419d80450019002e50f8a2104d20cb450e8007144e25a450b862b014a002c6718c6b181a0a4418b8a2305a60b4416784d30c3a069451280050c56029459384cf008a337c5338acb0f9a02e41ae81950035002e50e8a21000e289c50b800b144628943f881a5000a02941828017942e18ac4ac85ed136a04dc00e8cde801725a400b800b111a0812005c0a5143e0cb41348a27058a0c7419f833b0e8e06940028969144a18ac59685ed0e5a00cc4ac820513d627d44f289d7001a257c60b800b043607b43a582010fda231200bc9690c561872006c07d11ae08e42e34007943a001c0d28a25138e0294510826d000a285c3158a1f065a09a40068a23134e0f0c00b802d13de1f8c04f402d862e134c5338cdf0d1a086c10181ec802f28940068a23143e09a419681a5138e0294136800512d218ac00b80a5144a00345118a1f04d20cb44e3826d000a18ac016896913de0812016cc6b062e0b4416784d3164e299c2678cde802f251c3ee83450c5a27a46358317084e134c5338a6301f2337c01787811985003e052802d07621dda006c9c70902029467189ef001a1f8c3f089a5002d00364f789690409001e0028a17144a0294510826d02a2) (ReplayFast.packedGroup 4 0x50d8001144a2d0c0018009058a288c512800b0786001c0fd82cf05a22dec05281a503e60864022800d000a18fc5108a1f065a00e4134800f040e25f41f28af714860d241b28b7506fe17040088710801f00144b4800300120b145118a25001618fc25e89b5001e175c59287b50a59003e1968a2104d2029400280070016000c00482d3058a288c16782d116f607ec6738a25097612f44da800f062e134c01c8505001a18fc009832d144209a40528005000e002c001800905a60b1451182cf05a22dec51284bb097a26d4007831709a600e428283c3034a0f5c01a846710ce00aa009c01301d6337c2ef802b0eaa270403d4013944626d45128a6708c22b2c23387cd13820ae2008c15909922d52007c9690c7e0c140ff869f0055002651080a50012281c1968a1e8013001c0018013040e0044511800b144207ec0528005143e0824196803904d20f9418e897d144a0cec19f82b707862d0c4638ad90896003c0fa811b16f6009c034800901b2063c0a6401392d2002c0088a230c7e28840038a1f03b212f44da803909fa07fc2828a2514861fc45c8855109760944233823b15b62c94230813f0eb10046008800b014a28840018ce3080a2872008c96900160294510800319c618fc0038a1f007209a40ff8a7d056e00dc054400d8f0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40000500000008000a000000004000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40000500000008000a000000004000000084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40000500000008000a000000004000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 122, 157, 159, 175, 204, 206, 226, 229, 231, 235] 0x8a40000500000008000a000000004000000084000000810000000000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

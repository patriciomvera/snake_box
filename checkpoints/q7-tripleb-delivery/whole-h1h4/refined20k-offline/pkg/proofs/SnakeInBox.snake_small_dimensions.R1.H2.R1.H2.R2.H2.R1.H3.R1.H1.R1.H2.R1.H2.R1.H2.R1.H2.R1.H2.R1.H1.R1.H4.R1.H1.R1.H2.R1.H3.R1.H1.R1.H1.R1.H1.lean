import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a859)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12222408809)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc4d82302)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xe05b924c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16228448889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x20230440841)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1f63cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x123896)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb4561234)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0xeb5cf252)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 16 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13e2444788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822e45b839) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4e821) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x121812)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22e44c889) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x1288a0)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c237c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023f44087d)) (.fork (leaf 0x1762cc5583b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xdb5af24a)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744a81d) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbd5732e4)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5b036)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12c828)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744688b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xde13c1780f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc8589310)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e639471863)) (.fork (leaf 0x1422644b889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822f45689d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b45582d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe37a)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3546689d)) (.fork (leaf 0x13625c49883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x124898)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb8569236)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x85)) (.fork (leaf 0x1e62ec598a3) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021f43683d) (leaf 0xeedd63aa)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(prev h 17 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f636c6585b)) (.fork (leaf 0x11518f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45a839) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x122894)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62744d893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ee3cc738e3)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xe7dc8250)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722a453889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xdd5b3364)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc157b2f4)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc53837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19226444809) (leaf 0xf75e725a)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 12 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e27c4781f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc6d8623e)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x10f1ab) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x12781e)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12e25449883) (leaf 0x132834))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xd5da4246)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb6565234)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023e470881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0xed5d3254)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 6 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e27c4780f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722dc4c839) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844f891) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xce595242)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x110a1f)) (.fork (leaf 0x1e22c456891) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xe6dc6250)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x1762ac4d83b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0xdc5b1360)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbf57723a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7506a)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x159eac292))) (.fork (.fork (leaf 0x13224444809) (leaf 0xf4de2258)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2b44888d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4e899) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xca58d240)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da394718a5)) (.fork (leaf 0x1722644a889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc037e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xd95ab248)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2844e895) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xba56d236)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x4f01e)) (.fork (leaf 0x1722d452895) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0xf0dda256)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 18 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a224447889) (leaf 0x131832))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d44c839) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xd1d9c336)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1762744d81b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb255d2b8)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762d4598a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0xe95cb252)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16e2644b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xdf5b724c)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c64869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc357f23c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x17e2dc53897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x15623445883) (leaf 0xf95eb25a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23646b899)) (.fork (leaf 0x19626c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x15222414809)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d239464869)) (.fork (leaf 0x13e25c4781f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11f88e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762b45588b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xe0dba24c)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a22c448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e638c59873)) (.fork (leaf 0x1c629451883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd4da2246)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c63867)) (.fork (leaf 0x17627c4d81b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb5563234)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023fc60881)) (.fork (leaf 0x1762dc598a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x12a8a4)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e27c4888f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722dc54839) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f899) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10a163) (leaf 0xcd593242)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13e2744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x10ea1b)) (.fork (leaf 0x1822c456891) (leaf 0x1458da))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xe65c5250)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xdbdb035e)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11d80a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x6a054)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1498e2))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xf3de0258)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15a2744888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13a2540e815)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3945686d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x120890)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ba354668c5)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148689288))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf37c)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5583b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0x10c16d) (leaf 0xd85a9248)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ba2744d895) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb956b236)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x87)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x148860))) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x12b8a6)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x14224447889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1722d454839) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xd159b244)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb155b2b4)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x129822)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x10e195) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x12689c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11e88c)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2dc598a7) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x11e23445883) (leaf 0xf85e925a)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xc758730c)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622b45582d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xe25bd24e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c23746689d)) (.fork (leaf 0x16625449883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x109145) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd65a5348)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1422744d895) (leaf 0x139842))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11b806)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x20238460881)) (.fork (leaf 0x1e62dc59893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x104a07) (leaf 0xee5d5254)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(inc h 17 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x10d18f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63d4798b3)) (.fork (leaf 0x14227c48821) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xcf597242)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e22c456831) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xe75c7250)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xdcdb2362)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc05792f0)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2102202402803004)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19224444809) (leaf 0xf5de4258)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63746d89b)) (.fork (leaf 0x19a2744680d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcb58f240)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722844c889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2b44e83d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xe45c1380)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x1762cc5589b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12581a)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744a88d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbc5712e0)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x5702e)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xf1ddc256)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16224446889) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2f45d89b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1822844e821) (leaf 0x140850))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd2d9e33a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de3a473867)) (.fork (leaf 0x1b627c4d893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0xea5cd252)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023846e8d9)) (.fork (leaf 0x16e27c4c897) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xdfdb824c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xc3d802fe)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14620c11803)) (.fork (leaf 0x17e2dc53837) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x12e8ac)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15626c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x16e29c4b837) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11f80e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683286))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xe05b9370)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a228448889) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63cc59873)) (.fork (leaf 0x15629451883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd45a1246)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb4d62234)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x2023fc70881)) (.fork (leaf 0x1e62d459893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x12a824)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x130830))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844f899) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x121892)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d2394628a5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1be36c678cb)) (.fork (leaf 0x1822fc5b89f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1622b454831) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xe5dc4250)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xdbdb024a)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x125643484))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbdd742e6)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x5d03a)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x149862))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x12c8a8)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10213d) (leaf 0xba1540e815)) (.fork (leaf 0x1822e45b8b5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3946686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x120810)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722644b889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2d45689d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe35bf24e)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0x16625c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1b23542c855)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x141852))) (.fork (.fork (leaf 0x10216d) (leaf 0xd7da8248)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce38c53867)) (.fork (leaf 0x17a2744d895) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb8d6a236)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x7)) (.fork (leaf 0x1e62ec59893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12b826)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xd0d9a244)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d88b) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb0d5a2b2)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x16e2d459893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0xe7dc838e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22a453889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12681c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4d897) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11e80c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14a864))) (.fork (.fork (leaf 0x1922a444809) (leaf 0xf7de825a)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c64859)) (.fork (leaf 0x13a2444688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10c15f) (leaf 0xc758723e)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13583a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1da2c4568ab) (leaf 0x146685286))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12789e)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1c23746a89d)) (.fork (leaf 0x13625449883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec5989b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xd5da4346)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb6d66234)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c470881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x102a03) (leaf 0xeddd4254)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 6 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(inc h 17 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f636c6985b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1422741081d)) (.fork (leaf 0x1f22e45b839) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1c22844f891) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xced96242)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622b448831) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xe6dc638a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xdcdb224a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbfd782ee)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x79072)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x159eac556))) (.fork (.fork (leaf 0x15224444809) (leaf 0xf55e3258)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722dc5a839) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4e891) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcad8e240)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea394718c5)) (.fork (leaf 0x1b22644a889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe45c124e)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf61cc35863)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xd9dac248)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbbd702de)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5602c)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf15db256)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1c23746d89d)) (.fork (leaf 0x14224446889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf61cc1d833)) (.fork (leaf 0x1f22e45a839) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc718d3)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd259d338)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xb2d5e2ba)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762d459893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0xe9dcc252)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x116a2b)) (.fork (leaf 0x1ae2644b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722c454889) (leaf 0x143856))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xdf5b736c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4781f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc357f2fc)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x19623445883) (leaf 0x12e82c)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 16 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646b859)) (.fork (leaf 0x1962ac45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x19222424809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10615f) (leaf 0xc658523e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe618c29833) (leaf 0xe0dba372)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x340580a012223846010) (leaf 0x107607262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e634c59873)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd55a3246)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d239c53867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb5d64234)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x2023f460881)) (.fork (leaf 0x1762dc59893) (leaf 0x14785e))) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0xecdd2254)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 6 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 17 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f22e45b899) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4c821) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xcdd94242)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1be36c6b8d3)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x10f1fb)) (.fork (leaf 0x1822c456831) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xe65c5388)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xdc5b124a)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11d88a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x72064)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x18628c41803) (leaf 0xf45e1258)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2744888d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc5a899) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc9d8c240)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e639c71863)) (.fork (leaf 0x1422644a889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2d45683d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148689510))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe3dc024e)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xd8daa248)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de39c53867)) (.fork (leaf 0x17a2744d88d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb9d6c236)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x4e01c)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0xf05d9256)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 18 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16224447889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45a899) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xd1d9c244)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb1d5c2b6)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16e2d459833) (leaf 0x14685c))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x1298a2)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13e2644b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722a452889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xdedb624c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17e2844f897) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc2d7e23c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2cc53837) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x13623445883) (leaf 0xf8dea25a)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc7d8830e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e6394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822f45a89d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1da2b4558a5) (leaf 0x144858))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe2dbe24e)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625449883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10c145) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2ec5983b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x124818)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb7d68236)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x5)) (.fork (leaf 0x1e62dc59833) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0xee5d53a8)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(prev h 17 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f636c6589b)) (.fork (leaf 0x11018f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45a899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f821) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x122814)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xe75c738c)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a815) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x108a0f) (leaf 0xdd5b324a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x128649276))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2e45b837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x15226444809) (leaf 0x12d82a)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 12 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822e45b899) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f89d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcbd9031e)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b22844c889) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x128820)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x133836))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e440879)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12589a)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13a2544681d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbcd722e2)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5a034)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xf25dd256)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a224446889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844e821) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x123816)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4d88b) (leaf 0x138840))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x11a804)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762d459833) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0xeadce252)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22e454889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xdfdb836e)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e2844f81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc4581300)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x18620c21803)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x15623c45883) (leaf 0xfadee25c)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86c01a89d7006e276c345803b09ce12bc01c838b1222279a1c6ca8307190c4e18989e4871b155c10987070da21cfa1c5c9db0b2a160c10987070e7e1b444f341f983f2278a046c08d091a27821c4c39313d50d4e428885913ca0d4c16643858e0e1b3c39f438393ae210c25b84e68703085c1ac86e10ee50216042847113c90dfe4ee814f06c20922130c26704c108061008a3b03f90df63f98a9f0fe10dd61ba86bc86f7247c1bcc18913b90dd631783718c5a0d621b1c76f153a1dca1acc77f0ef2085a1aac9e3077a06d40fc4353851227aa1a8c4eb13ad0cc618a832d875a0e3a194c3af130e2782191c7fb06450c9617382cd05270a4c14a821086270c4c3e883238ffe085a18ec4ef13ad09861308210822f045c08c821486371e5c3cd8212862727943e681c30fa10a2e1d085de850f0a2c1438210862301fc070430f84c609da147c291051e0842186ce931d45096612c8cd88617096466b430784b23352182c25919a50bf612c8cd081f303e45f642f981f22faa17ac0f917d10bb607c8be685d303e45f2423b84762f7a172c23b17b90b6e11d8bda858f08ec5ec42c384762f5a11ec23d17810af611e8bbe857708f45de42b3847a2eea157c23d17710ab60058bb08557094c5ac42a784a62d5a14ec25316a90a161298b528507091459b424b84962c9a140c24b164909361268b1884ab093458b4241961209541208afa84fb095457b427993aa10aa048c9d3012101264e7804884ef0b7c166426993ce1b5c47688ac84cb1b5c476870484bf043c4ec4259999a0004667424f8c26185430b8619042e1e443c989f68493061c4ee415393a605440a9424780fe01e2121cb2f166208fe23789de847b2ed41118bb684772f4c5ea815193ba05442b589e0846b2f0c5178bc481f32f841148be2819312e406489e2813f2e845cf8b7314562dd2005c00b17362e2a005c259013e094c5ad8251169a093c59e824b165a03e411d823d047e090c11a800b1d423a7c55e400b80162b2a11ac23515b1090e1238ae2847f090c578423d847e2c0211dc23b162103e61248b1e813f094c1288245049609345b78b7116ba2d7c5ac8b4916962cfc59c8b27163203e4120823d15f22bec57a8ae9013e2b9a07ccb09160603e44ec425984a609441228b85170e2dcc5ba825716d62d645a58b37165e2854598425796ea2dcc5ae8a2116bd095612a8ae504362b9a12ac23d15d1094e5a7822516a10946122824f167509161288253048a090411e8b0b161a2c1457c8afb15ea2ba404e8ae684a7093458d425184962ca2127c24f049a092458e424f84962caa126cb1300062c52125cb21043a2c8a124c23b048a2c3a11dc23f04762bfa11fc243047e2bba121c24704862b82123c24704923a7c74e8aba8493002c5644247846a2b5a122c23b04822bf211dc23f04762bb211fc243047e2b7a121c243048a3a7474d8ab8848b002c5634243846a2b52120c23b047a2baa11dc23f04762b7211fc23f04823a6c74c8ab68483002c562423f846a2b4a11ec23b15b608f411f8e971d2a2aca11fc00b158108f611a8ace847708ec11e8e991d2e2ad211ec00b158508ee568823593a62b32005c9cf157d00260048a63001508ce0048a61001508c60048a5f001508b60048a5d001508ae0048a550015001e0048a41001500160028a07000d08a60028a05000d08960028a03000d000e0028a01000d000600089ff0005088e00089fd0005087600089fb0005086e00089f90005085e4ea89d113e508564e989cf13e1084e4e889d513dd08464e789d313d907de00589cb001107d600589c7001107ce00589c5001107be4db800a83d726cc00541df9362002a0ebc9ab00150756490800a83a71c0c00341d18e02001a0e7c6ff000d071637e800683871bec00341c18df2001a0dfc6f3000d06f6378800683771b1c00141b98d8a000a0d3c6c30005068e360800283231afc00141858d76002a0bfc6b7001505ee2bf800682db15f400341658af6001a0afc579000d05762bb800682af15d400341558ae2001a0a3c56f000d050e2b680068283152c001413f8a8e000a09dc543000504e62a08002826f12840034135893e001a099c49d000d04c624d8006825f1264003412d892e001a095c495000d04a6249800682131244003410788a6000a082c4490005040e222800681ff110c00340fb8882001a07bc43f000d03ce21e800681df10ec00340ed8872001a067c437000d02de21a8006816310cc00340a7880e000a052c4010005028e1ff800281430ff4001409f87ee000a04ec3f50005026e00383f30009025e00383f10009025600383ef0009024e00383ed0009023e00383eb0009022600383e90009020e00183e70001020600183e5000101ee00183e3000101de00183e1000101d600183df000101ce00183dd000101c61b8800880df0c44004406d861e0022034c2570009019e121800880cb09040044063847a0022030c15d0009017e09d800080a704d4000403181460012017c0a1000900b603b8000805701cc000402980de0002013c067000900960328004804700b400040218056000200fc029000100760028027000d006e0028023000d00660028021000d005e002801f000d0056002801d000d004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x18144f044098596287c16a40df93ae038450d80de80bb01744ec43fb86c20a9a19dc46b10a60cb61ac8455042d06360c689dc856b08e44ee89d906d6016c12442ad82962772153c34314860cea141c79d04af0cb44f5425386ce0d1211cc9d904722772128c9e3040e0fea122c1b7036a084211ec0ef01fe1cf211dc2b51002279211ac21b081103e64ef85e7150a178a075c5590bbd03464f085670c2a1822005c235091a03e411d824b17a208f4153828300160914128825317622ecc12b80eb16be2d745d08b9f165e2cc406884cd13ad03ae59b8b4b055a2d745cf8b3f01d62762156cb59168e2d5c5b68b8117162e5a141c28316ce0ab404f8b7c854f0ab404f82a717022e640058bb2891b2fbc5fc4235981a302c2468bfb046a2ff2246c24b179a0b9417c82bd97de2fda125c2bd091a0a745cc824b054e2e0a246cbaf053a2e4c5c5429d84962dfc5be8257049b09045b1424b84820a0c5b44241853a1234247824b049a122c120448f84862cd2246c45f1689122e4ec8b0300ba2c12244ccbf000e3302242ccf9000a33ea241cd070e1a342223fc9d91b8e0c046e4447d93ce38e44898e3688ef279c731834b1cc111d674182331d090aae74580091d190a9e1418b6d0556117c1288b4885070a9c23a8243050511d622f8b4684872cbc4ef8b31048602144eb447399d61bbc67641db83b62782238c5610bbd11be4ee819700a20de222fcb3f011a2d020c4cb9f174214ec29a8216830f34dc6a58d4d1a7a34fc6988a4b1a5101864ee818700c2062222bc84308361c3c39f44558daa1d1a229c4390731114630b861506b111263c18448889f119c2f4444d8bca277a225c5610bc911263c48216888f0544046860303b511164f388ad153222ba221c43d0c5e0eda220c7cb13c910fe2ee89de887b18cc31b8358887731d463b863b13bd07860f089e088730d2c4f34395872a27aa1a5c96f13bd0d1e1a3834b13e910de37687f4886b13b44eb4433815e276202ec05d13b910b6190831f042110ae1a4834d13e907ee0fd8203147e19ea214c7cd13c9109e45489e683a71fd40e987ea884b14dc29c89f6880b23bc47588e911da085c298853313ed0ffe70d88f11c390fce4f1822704010fae42d886713ed07a663a81e918ed0f2629e853f13ed0da62d485a513ed068e2d385ad13ed007e4f5801f077627a208ac70f0425044e1ac82170d961d1201dc68b0ce100e6408880b042d00de4ee837b06d2009e518818a804b189c4fb402386b21d02010cc29187d007e0128021003e009c011803582262762011c021006a00dc0118039004e009401d8003003e086c1f583ff13b627ac1e489d713ba0e9c1ee89db079627641fa81150472278c4f4840513b604c42c18091013227844c186ed07e6237c2e381a2884327a418a835f07dd102e3ea89e4880f27a4202c31508070d841f743ff93ae276c4f583cb074e27844ed83c907fd10063fa8a770fe50ffe4c1887107ba1bb41d887ed0902085c36b89e68763275c08083b109c90ff64eb8133025e13921fdc1fb13c50fe64ee818f14660de21fbc8df153a238a0acc15913b50fd64ec822702290fce4f089db0132056430643f18aae15321f7c33b13d10fb6725822d1c99074e09581d287d7009c012801f004227741f343e993c6087c1e643e793b208bc08a43d7822a27621dac2170daa1f521c5c2cf149a0b2a046c08d13b10e166b08d768347068c10943839baa08ac6eb41399cda0e2a087c6db13cd009e4f489eb0776007c011802713ba27ac01b89db007200d4012803b0042000c10d83c90272275c1da89eb13b62764087808d044e08e450b89e313c21a2c1c189e5070a12dc38484e90e8204b43bc821701320f5c30785af13bd0f9618a838e87c7293c1cb43e18c1e27821ebc7410ef20ee41a9438585120b2a1c1c9db0d160f741c286d508d2118c1eb413993ae0ed41ee89db04be276404682270472285c4f189e10d160e0c27384e5059612bc14489e5070a1b5410985830b8a16541dc813887af084c10b858302610f561eb8e7687170f5c73a436f91d623a44fb41cb8ebe1d4c3a041578dba279a098c9db0b2e055c2ca40918122276a080c131020105660b2815d0b2504060e5821681330f544ed409182da057c2c9402782b22764080808d006e00e401a80270076008c00f8021000627740c78379146602444f489eb10e20eec4f589db13ae086c1e483a701320f320e5c3a1039e1cf204cc9db0d16026423089de81330f7437689db071602644ef855b074105664ec8101011a009c00f89dd031e0de4519809113d2072a04cc7f30322084c2aa89de8123005c00a800f001a02440a9809906de05621d0c13107410f7e4ee836706f10f7639f8aa10e790f6640689f687af39c41188e7287ab050c0a3859287a3055410b43cf8962139a09cc1390c1d0f364f181ad03f10e9e42183a6831f063c4ee43cb8d26277a1e4c91113cd0ee6099815d042d0ede3bd877d13ed0ed642c8843059d0ec609a8359042e070c39e43a790a221644f2828905990e860e1821683a7074c10b41e398ea078c63b438d8eda2a843b5438393ae1a2c1c1435393b6164c3a0816506b107f60fe89e28397072c1a983bb13d50d4e01b89db007200d44eb803b0046008410d81f90d160e0c1a984e7095e0e841c689e68743) (ReplayFast.packedGroup 6 0x350c6ac4281850234b228fcd191a59122668c8d3289071224241451d98f6324228dcc7b192d14661748c648a2f313c6324515989e31aa161c2c3187d02ce0598c1a8a27300460d449181663052242cc01182911f623e85271b2d11f623985251b0111ce23985231ad911ce17e85211ab50bf616384911a890b1e14084851a5d0a062398281058e0bf4671447388e6346a140c4770502147c654447788ea147464944758862146c63e443185d2146463342e985d2145c62842e98586145462042c3855e144c61542af81660ba460b4247843a0044147824681670b0c1578c0280f30874059807f035601e2119c6950466213c48b896b135d10be43d8430861326a4217404b8612012a120c2410a6109561208b8f04aa11f45d342c384820b0c23a8b9087db0fb423b452d87da14b2294c5290a5915de70c8e288aeb386471345739c2e389a2b8cdf11c0d15be6f88e048adb36cc185456b9b1a368a2b1cd8b1b4515766c68da08aaf362c6d045519ac235e22a7cd631aed153669c8d4e8a9734ec6a745499a7235422a3cd3b1aa1151617a8d2484b3327412c4543993e09622a0cc73190d14fe6388c868a7b31cc6444537988e316a005c00b186d14ce0058c348a632e3c16142418a6209045b2453196c22dea155ce7b05550be673c82aa85cb39ec73f42bd9cf239fa125c24b183d09f61258c1c8017092c0058c20849b09f4602424b8a620af417c82e5049a092c5e7453184fa3022297c27d180d0aae73e82aa87ab39bc1ea44779cbe11da296ce5d08ed128672d84a08a57396425043ed9c6a0fb2294ce3307d9122e718848a88ff38bc245445f9c5a117a185cdc506150c1e6e18306870737041c1847f1b9d0e0e1c18ddc8a4f35f4292cd690a47355c290cd41092334ac242c4731a2d0bd667482f485db339c17642db99ca0b6a241cce1058d11ce17e8483090a337c2398cee890b121467e44838906342a12cccaf04b10ace65682b2850b32ac1424489994e0a0217ec51f05fa12246528491196912262448cc28a3f323c28ecc790a37318c28ccc4d0a2f30f428acc270a27304c174c2af17fd0b0e5d28254855f11f428982e905862f1c5d182ae8a272fbc5f8447d971a11d65b08b7684872bd4121430d95e6090a155c30d055611d474442ab85563a42186c30d08fa11d4743447d85563a3a1f6c3ed1c9211f471f43ed87da394a245c48b1c8e11f471e448b87da394222fc45f1c8a11f471d445f87da393a185c30b08fe374a185c3831bc10c1e183847f1ba10c1e1c18dde860b0c1423f8dcc860b0e0c6ed42f585ea0c142398cf6860b121468242f58906344a176c2ed05ea11cc67a42f5890a340a176c4831a210b6e16d82ed08e633ca176c4851a010b6e2418d0e858f0b1c16d847319e10b6e2428cfe858f120c686425984b20b1c2488cbc858f122466542b386160acc2488cba856712246644285860e0a142488cb8850b12246634281860a0a042488cb685031224662427d84fa0bd41268bcb05b509f65f78bf484ab095417682c705662f2212acbef17e5090e142845f04860a0412a827d091514462b189de8a1f222c4f344379c82247c7214375800e19f41ba43af875e10da09ec223029204f2212c0010e261ba43644301884a0c044ec442590260b42054c21d0152022c03c43f184460fc2202c8e911d61094202450d90c621c421982d28a1708e43584265800a0992198c33113d50a9e15389e8872f277c2f38a710bc90e4e4f5839714a20e4a1c7c38f13d50e661cc89ea8a1318344f045078c122782282c5e313bd140e2f089de8a03179c4ef44ff8c16278227ec60713c113ee00386bc89f316744ed42a5854a279227bc0010d9113d645589e689e708c44c844ef800a1c121e9c23307a5039607289d689cf139c4eb44e589ca275a274c4e913ad13b633a89e2894719c44f14225844a128a275c7cf13c9138e3e889e4845708ac44144e1844604f2154c2a913c9137e114858086e7087403c40e981d2275a070c0e113ad038e07189d681cf039c4eb4033843600ca0c5c18b13b908b6116837280d7000c035417d82fa276a1a1c34313d10cf619e89e886830d044f4433f867e27a226ec2230a9907760ee89e089b322b44f344d7915e279a269c59913b513362c989da898f166c4ed44c58b2a276a261c8b113cd130611989ae897f19dc4f144bd8bbe277a22cc8a713cd043608689d88217042c4ec4391872227aa0ffc1ff13c5080610089e2883f087422c43db8cf2278a15dc66f13c5002600483da853b279c488834b084d011e023841f13b5093615d829d17522eac5d08b9f013e12f414e8ba9013e2eac4ec8b8b171e2de41268b5d01922d7a25ec9d7023e2e245c78b79049a2d7405e8b5e853b0a745c544bb8442080a01ccd8f007236420bcc17913b509ae1358271042112e606280c1042112b64eb868508da0d42255c2eb107a0b3a254c9dd02920922253c9dd028a064c0c7411182222762252c9e9068629241a0448b89162c1a14ec29d172511de23b8e66894311dc732424384862cca22fc45f1685127e4f286db10a61f3224ec9df08d6126e4ef86170bc5126663a861b18ed125e6c788011b2112563a38745122210744ed804713ad124e0028214892332cc11c8cb0891f320c6428c7518ee31a451e8c60891b34f43c08d3e88ab))) (q (ReplayFast.packedGroup 6 0x4323dac08d0fd51ece34184bc8f63218c3f5403b93c6172c01d47ab80ee01cc3d589e2847f1a1423684e6810b021411f47ab8d06172c25147938f2627723d3c6eb09ed1e964ee818b141a06323d0c70f0b391e6637287ee8f270144344c22f0491038e4eb86830d12276c02180e28f2305f4288c51113cd16de1dd830e835f12346a3411d8b6e06bc4f0411b823604744fa478993b6279c2b0891509890a764f386d10539018e033806306f11b0605780c713ae03241ed4643909a215c4fb443793ce10dc70a85770e6a190a126c30d182227744ed8bfd0d76093460c8c2c8adb10dc32142f385e615b2182c6c105e60c1222fc43708bd0e0e17983828a5f0c3429744838d5a120a16dc6ad05b511d6186824308ea325a176c6ad05d91516356854484fb0c3413e4785861a0932059c243061a02ca125c30d04950b1e18686ad04860b1a140c243061a1ab41404519861a090c28c4431861a090c21842fd84860c3435682fd1ab11246121830d092111de186824308ed1e0e121830d08ea3242161c30d04860b0a157c30d04860aba04fc30d0486027a174c30d04860ba46354537801614da239c30d0d5a090c2394529886e14a21f6c43707d914b621b852c891710dc245447f886e11fa2b8c6c10ae115be360856e860f0bcc183430b85e636d4185476f8d8237b23b2c6c11bdd1d8e25784b304251d8642b84c0829b0534270475d891e312462946358c7218d410b475b93be16bc3acc61701f11d5610b85970dc62382073c91f07dd03960738a0901c906ae37481aa89c713ac54a84e28e9b0d840a582488e9727640578110810b02144ef473b89021fba39bc21f03fd1cd61ff8e228e43276c207871f8d26131238ec243061a3044161471b867a295c19f471990c620da38bc9e9069e0d02382c3d50a5604e437d470389fa2a2c22a470187ee1bb41b7891d11b51be6383870b042516de2db89de8a6721c4431838a80170c342998701181e1bfc37c800a8e0309f400546ff8d762fea360cde30a1e3792186cbc313ce14445e2424384861b044eb841d06190bce6dc8db705e61bf642c89d68df73a0415546f9849a092a357c9e3015a089c35741c3817619da027c04f003e00ca0dec1c3037a1fca31ec9e3015a18f237bcba1023e2e7a37ac1cf037e1fb2307c60f13c1015e02b86f3807a00ca378c9e7042e16d436b81d10e8d1bbe53684e88dbb1b2453685028d970d841a2450393be185428146c993be18542af844c8d33244c4f3468f8d1e1a641db41fd883a00ca0aec69b03f9056e25e815d0a09010602080328097012c0ad46c793ba089c4ec467586b219d410b467f86b2085c36b874680f3022c03c412b8fd619fc3fa812b042d1b161118212834b308c0d28c248c4b31d43128c768d87304424242559b063662120c3590ee9027e120809f04a91a8e10386a313bd1b06186804704851afe61185a318491af670d89071c391aee611819b18491ae615e82f88d6f312c629462998ea18a463b41ab8d9e13da0d4c1a90356084235ac21903f91ac63b78a9b0ee11abe4f1820703f91ab666d815719b90bce6db82f31b711aae3fa812b0fd51aa663a863518ed1a8630986a08d4b157c47784588b9f278430a85ce8d4715844ed415f82be1132350c61913ed1a766c38d9c8d2b27a413685ec8d230bec4ec468d93c6089c0fc468180b2163a33fc6e10fea073c3ba460d8c1a0c8c3f8467d84420f3233dc359042e19e637087748c1b29dc240860c8cef0b8c16646758dae1d0a079c4c501e6131a339c48708a919c6700866f9c26388a322c2fb081108ee11d82148c8714a423f83d50a560af409c82f88c7b18f44f146418ac2133231ec20707e518ee30b82168c6f08844ec463385a22914166462f98a631a2316c5ab099918ae3a08a950e85189e232841e8c4727a41b083ee8c430e741cc461d88d61f5a307c617090213fa306c323042e1b843fa460b93ae105c3a085df01fe29b421a460988c2107a303c42702be130a302c40d046917ee36d83b58e7e03dc3a3431393ca0c4c191846b076917d64f286db12da10a22f6c5e313d1179e20d89110e7d17964eb846d0d26139a2f1c36707dd17861d289f48383085c0e881c108b1177e07f80f709d104be25e812f089917764f385970b6907260e481cd0491127e4f2896d093d02e605a80b90421175648f833e8ba7247c1b3876a8ba306cc0d8857a8b9f159c2844599835a16622bcc3590c4615e22e6c4110469172e2c285830425172620982348b87052c270453193ca11944b685308b83279c4b686db09e90fc62c183f08a63279436d85308b7b085c1ac86e30ee916d64f384c309ae1b5c2d6c55f042d16a626b81c5084d169e41c884106dd169622883590a07157c28145a1910e2224109459d8da213da2cdc3e1150e13fa2c9c8870b25166605d857c8b2f23b44778216884b1b44212423f847e275a013c9dd004e0de22cac263017200fa2c9c6d30849163e01e80b9006516361c7858b836606c41084581829213822bfc193032e08522bec21f040e080a1a5c34b13cd00fe01f803285e70bcc42989e48af709cc13a82108af30edc30e835883771b9c27b41a78376069c46d453193ca20f421440e993ae03a450980e2860b37a46de83048a4f36546d4447388e63612292cd6b1b09148e6b58d7e8a43) (q (ReplayFast.packedGroup 6 0x2f447384768f0702f44738782858702f447382c2813f02f404f402191ce0082174c8e7017a0ba229bc8e70a6d002e473800b188e3172239c28d11ce02f442d847287ab23e41ea413991f204e248cc28d1ab9245e4738c449227239c62145f5851a357a221c8510be90dc62218371076d01360268032921727ac1cc8a390721241e4c28834920b276417d82ca85ab0b3451282d492070bec06382ca92032164273463b8c2a18ea47fc69b018e13b217ec4b905950b1e473828d017a0b1c29087e305f91c1647c852d0e09001e00389f491fb145c28dc51b050923ee02e82488fc71f8c69448f99cd22614735428d9aa60a346a9879d1aa90a364f2828d1aa923de637848e91eb277c3bc877f06b2119c348c8f30c3507c611c81f109d90f46047809b0286277c34284bd089a119c1e8461b86a2299c18e417b8f121a441c5415f82f6057a2ecc61b03ce27821dcc5d9095a139c07783b891e712f41dc850491cf30e408e8c3a91c727a41a7833c8ebb27846308c6d0eb922164288884919f1efc70947158e261c5410948c793ce23b4261451d8a3a120a461c9e3044203240fc48bf8dc61dc245ac09d0ee122c663a81e518ed22be4f18221018e07e2169c2d314920b42456c2fb015e0b3a157c0bd13b22e2c37b82ae83870efc0e147ef8fde2a9c3f648ab8d320cfa454c2130f9213da453c29705952236421885905a9218644680bd96ba2d7c05e89d8907731546348860823b047441d89e2912f202c69a489593ca2144236844091270b8c05782d0912316e42dd8212911f27a41de8882911b027c5c5488b88221c444218744910b10443a24883869e0cfa440c8e1153e238a43ac9d7023221d243fc4b50b9920a628887d08ecb0a1463f8c948567126c3b2428590b60a1212cc85b0a7a31bc12c8c830a8a32642a682b3070a202c2ab8d350fca352c2b98d5f105215b2241c85b090521f642d82b28a87216c2a1487b90b60962163c85b058d0a0642d828085fb216c17e436986d213322bbce0905ea384c21b85771bfa15b46fa83ff1c4521e60628055006521de1ce839f10710f4e1cf83d290eb275c02180e883fb01640fe46718836276a2a7cd1d1a6e061c2a38d5f0a9e35cc2ab8d870fca36742b988150ce215b235bcc83091e126435b487386b20cb420c862a90df0ca41d688dc8c6b18d44ef486b9306121c41a486993d20d3c19e4867984616ac61246e18dc21fec20048658d52277a3c5cd3d0f1634fa430cc811892145a42fc69908b118de46d8aad11b9179e19185e709020df229cc63703f113964eb8539082e139242dcca3041e3282125c24b1822306242ac4b30b99212e1dd8677851219da424c9e70ac2211e36d884588b216fe55684268623275c10880b906210f962d785bf13c227ac1d6828907760f9227ac9e709ea2a5c26b483b8b7e277a41cc199032a27d2231c463083d20d63f58aa50fd920ce438886305a920be418870d059920b643882cb018e2762414cd731c46361c7098d9d102a1efa402cbfd0a26276c6168c2f0d76303c242467d8cfa278a3b2c15b042d1a5624b8d9887b320141ec45e78646085c37287f48b4b1b442f3457193d20f0c34a454192ce13ca29ec5410a7a31d463b8c6d18c228f462f412d89d204b4273456f8b4a277a0fdc1fb09450bce179857086170c2c2b842db861615ba142c28505b509f613e8c308497092c61945718eca15c217ac7651c050bb617686ad05ea349a40bc2ed1a45202e1768d20860f36c418348018196202a34dc0bd13b11a5e05e89d8841f1a5c4ef869b041e275a34bc9db0d2e277a3c4c0bd13b107064ef89e713b6158448a812f098e1134081816503811bce04788008dbb214440b40e38d0a038a351c34f0f11015e055805683571c1c0d5420b840e082c35184c48b871b744ef415d8d0a05722ccc3bf0b31100e20189e8884b221c212403f84ce00fa123c00d048d138e02a86f286330c642e1447989c6279222ec5b308ba11e420f479f8b7215542c184dc8b271e7c2c94439878210e41ca45138a5e144a3f8c5b30fe1209611c82210e071c0c4f0481d90e2218c4ec80c705a10c5e18b83190421206e4f5842d0721205e23688169033105c3a248178db625b43eb48159b5e0c1a400c80113cd204e02c80329017033410848018b2e157c27a47fd8ab213723fcc8ed0dca237a3f9c9eb077e0e523e8c9df0fa212f23f8c46505691fa617d82d6819302fc0618210817b02f406489d6806b27640888a0d00691f96179856e8de702ac379476f855e0b0c01086bb181d0ae615c849713c91cd64ec8111141e0f5a1c1c76f1b5a0e0a15ccd8f05723642090cba1173e04844ec46fb93ce37cc6fe8e150aee14a41ea86fb027214ac39a847e8fc734f45258d3e8a4f149c18241158e2204523f0c7b913b919e643186788fab047c29a89d68c1316cc24386088fa727641108110896312c423085b30569039607289d68fa32a2c21f47cf93c2317c24c87cd98d231fa38fc9db08361c7a338c7650ce11f2e711847e83d307a40f189f48f931ea43d68212856b1eb4243841e855b0ab415a448f990a123c62f8c688c53030c0194235881e08d2312c6250c52085a3e3cc750c6a31da3e1cd9d1c4636bc70983070f7f1d9470047b986ce0922260c687121a13023dbc4cb0992084a086c10b1436) (ReplayFast.packedGroup 6 0x281e13188e2940b24b43ba856706b127c619e88e313e1280e05787e89403205c69a49ff92d6314c12c49fd836602a21e9c46d0d0a056a106c20d07a518763ff861c93f7050421343e194ee0f824fcc5a10f42084a4f9c4b90fd10f265d083c9173d27c634c874688d311a43ff87d6930f245c2a8898693031f944c049ef933a27da4f6c3851226261a11ec9d7082e08f421a49d5842616842ac84269053091410382028a0716bc31d839682f3145435c40df8d92140c107808501bd037606e846d0d0a20a40bc49d383620cc24e8c4cb09921edc2d089cf8da61e9a47cc5af0c7617a226ec55309b9179e4c188e70bcd0be613180cb019a10b443442bd857a0be20f3c8f903cd27362b487148977032425d49cb8f9e252a11fc9d710a2104411f49c994b20e424e3c25b0fd124ae4ef85b90d0a24aa093c207024d0a8e1cf82a2938b027c24249c39a6a27066a58912937f35ec29149bd85120b7c16a42578526095a4ddc08b06e51cde39b89e2887b02bc21e82cc9233259448c878b0a3e1f1c28e49b9860e0c2a4a9c9df189212644a949b1877627a24a0cd150a8524b64c186ed0c6d0a8e4eb82a105460e7408d80e490f71ac4058862a8a871224246896488c712bc23142ed8a860bb22fac87b05d915162a1854487ab21ec2a242e587aa0b9215ec3d5057915462fa8550922f17d46ba49138bea35ca13ec27d122d092e125891690fb326c43e4905985e244a348c69113ad23d647a89d68baf02b44d843b98bae0ee243fc78912091e0e41e887110a6214416889d7015e276227bc88709ed06ee3cb81ba8aef15dc4eb46978d2e24b20bdc4b702f5043e1a78699021e0f72379c0950de51d3644489408887110c4f2461b8c36275a388c71110fd07c63c481f08b8b1d344ee406b8b8a22242b483f08087010c08c819700a201aa241c7830905127e171849e936f054446e49579ade36246ce852512ad26d61448892936720f438c474b93b2046c3a549b1840e12ea4d7c417064526b614482e30c6526ae4eb8851047e104444849a989ce269604589a1810a0dca4cfc8ef0aca2202115c40504560dba4cdc20f040e128a075c0eb13bd189e2438626933335c44c7ce57131d26561d288389327322c4a5499198fe146a35cc6b91075263e6c48d9d102a0c2c18283831b3213be6bd8d8288eb0c8c2cb84ef042d09de1448276850b11d4142423f847e275a4c6c59711c916c64f085690b62141a2fbc5f70be203e24c5c5670645262605182128c6312043fb443b98ea31dc21d86308f33260c31d83230f31261e2ab8d870fca36744c0c81512b338244f38df307fe19ba457c3230db9008601085148f0731243c146d993c60efc36c46e59b3220544ac46d9835a22ba277c6e50db213ba12ac255060d25f646988cd0e0509361268912900b201448949199a9224624bdc51108991ae64bc8c7e858f277460886bb058d048e5d08123173d04e66cc83ed07060f546fe81390d71049e1138202824b2e7c092812692f31264630497791da1b8c47244458b5a11124b9c22f0215079e04d8093012e1d520f2cc7518ee1f1c0f381e50925038601480e084f3017413c4963840a080a4a0c5b1128114ae69e8d3f0f1614aa077c0ef09cd09465fe89db13ba304435d8962835f06bc48c40bb93c602ec128403d807a275a4b8cd3112c92586010896092df326443e496b985a244a4b2cd471231258e242802092c3315412c495f808e011439f404d90a201324abc8151b32255a26fc56711de157c30a84de92bb15ac6ce87e5102a19ba4a6cd4b0aae17d43f28d730ae6361c4a6495b804231524acc30b12af0e0c18244a18042145a09cce0f0272387c22f84a092ab128409c49538a2e14724a8cd991a62360c6a389191add253e2cb88e0929b1f0c2b649498f7e395c4a4494b992a0a124a4ce131c4611fc382494786160c12093c12713e92516400820288ef11dc241466f8ae61efc337856c809b0d640264943882e1d0236ac3230cf6085c1ac8a9b0daa13ba4a0c5690ff900fe02a80ab007d10f627182928263156c3418131098e104c0b28891072d0dc621e8370927f147c290493d8ffe11e249dc6d91165043608689d888e3277c4b684708bb331d42ec8c769273087c4f0493793c6031c34646318c6227da49ac6db08811cee3ff873a88c7171c231493393be25b4498c5610fa10a6614c82a1121524be08e81ad094524b625b867d13b123e654388f881df03bc1a8492b88da03ae4b680ea925312cc3b1831b0375249e42c883f05992496122838e88c7121c2314905896e24120ddc6d30375110e2368442924704cc10b492190a21b6c39f48f98126025c3b748e7811e02543b7485b93ce1b6446344f78da61ba427b482d82a2063a3b7c59711ca0fdc3718567042d1ad62cb83f68d5b159c1fb404d8c56105c196401f803e0132140c2810a4115de25a841109cd153e431882c8a571e1c10b447d93c6081435a430d8a5604e2146c28d11f2153a182c8f90aed02f647380bd0edd090e14680bd11ce216c18286ad04860c3423e8da884b30a3447c82588df723e437d443791f210da38ec8e7017a1c722b6c8f90ad91486146852088eb02f447384748aa30a342a84385851a0e12059c0bd01650a0605e88e70501146605e88e70a3110c605e88e70861124605e849088ef)))) (q (q (ReplayFast.packedGroup 6 0x1a9414b8795081221c44ec82d510a60b8c55287970f361bb422089d5140a174c211833a81b7275c49584f7063502f672b891f014e27844ef89dd06c227ac05489e712da0be44ef89e712da0d84715836713c20a5c3ca8da5061e0ce418f832101720b3417380db16ea276c4ec84e301790c3e1b08e2b06ce27844ef89db067a02ec503827304ea22645ba80bc85f3275c187850f03ce1e5c17c430f93be0cf405d8898817b123469489e113be126462f8bfd0f0a092c6248c5718da320c005853f1a2a15142a689db0d762184289896b18a61f3c43e880b1a6a352c2a889d917161bdc19280bd19160f4c4a58d1f0a42150c48b8d71092e15746c48c111b3a11cc37242f993be16bc4eb892b0d0a11b442887630a0a0ee43e841818302097a157c41709d105764eb8b75055d029e4f589e3077e276c4ee89eb13c2277c05389e30152279c3a6815d13d61e54054415d82ba1abc4ec415d93ae11b40ae89d713be25b414b89e913b6278c17c830e82bb1b6c3cd831b0df222144ec8451018e089c49b815d023a03e236ccaa5112915be6a5855087e7277c28c84990a39029e4f189e90786279c4ee80a7023a24dc4ec40a793be20ec36c89dd13d627a41b3896d13d2276c4f189e113b224dc06386af044e179c1f981b513ae083c2bd846d093a03ac453856f063621c437680a70ee90c3e18786db154a225241dc7950db302a44f545e793c606dc05f81f88a4334a4246893e8a3f0b9c16a42dd85ba0bdc16844f790a210441ee449f93d20984434448f98a61f3a172c2e513d10f4e62f895313c10b96131886885570b9415540a98152279a192c245024d0a362b98d6f0ada36243e14139823a0e3a06ec3d313bd036e4ef80db01b902ee386833c815326c44f489f113ba38ac05489e913ba27c44d88139017502a61b083670a1e06ac19c8321063e1b6c48f89df12da1bcc19289df06720c841b089db051a2764271843d085a0a4c054849e851b0c8418f80b91be6276c35d8bfd051a08f44ec432593ae214423686dd064a0fa449586850ec626bc273432593be275c221885112da0c8418f850f0db627844ec84b9137a0e2c43886ed08d224b4506886b0ad21be2054c1b3010a02a211ec03f064904e64ed8a0706c20d9c1b2835b0db6247c4ef8c4912da08f424b8bfd0f0a092c0058c570a7a276c5038d151c560ffc2468e091a521aec6d2859919160f542a68d7b13b22e2c37b80af013e144c4b58c5318de123c4b7880b1a6a352c2a885570272125c6bd848d1a5234545fe87850496002c62b853d13b6166464583d50a9a1aec5c5809f0a2625ac6298c6f091e25bc4058d351a9615442ab8da509ee0a246b28df312261f946c38d9d102a256472b44f78ba21c3424b8d7b091a34a468a8bfd0f0a092c0058c570a7a276c2cc8c8b07aa153435d8b8b013e144c4b58c5318de123c4b7880b1a6a352c2a8855713b21bdc376896d1b4a1b6c27b8aad071e0e44437851f015e1bb44b686db10a21e0c1518775127a1cac35283588a3f187450586d510ca159c63082510a2e20ec28e851b1a3e150c28f89170a42266227bc5d10e1a1bb44b68d150db613dc24b8d7b091a34a45fe87850496002c62b853d07aa15346298c6f091e25bc4058d351a9615442ab86ed13b621443c18b750eea02f43bf87790a2a179c3e386b918c2252c28b8d1d0a3a150c28f89170a4235c44c744f78c3a282c2cb88e506520e3a09cc6771aca110c6f9891316ea1f9460882511b0e15cc17486b91b3a252c40a8d1d0f7e34c47098965027108f64eb885108da1b743fd89d90db224ac34284f70e1a1c1c385833d0ec6224434c823d0d2113de4eb89df0d0a24ac36e87fb08da21444b686db09ee282c3b189ab0d2104e67118d6f08fe360c09c4a0b8efe282a506c98311ce1dbc1ac8a0b8d62255e058874484830d6423a40bb93c2276c4d889e913ba0d8450386db123e277c4b68a0b13b626c44f489dd06c227c45038e2b06ce1aec5fe8a0d091a34a468a8c5f17fa1e14125800b13c2277c24c853f1892315c6368c830a8a153448f8c11183225ac62987cf10fa202c69a8d4b0aa224b42b389830dda125c6d289db0e1a09cc13a80bb113227645ba86f717160a1423b8d1d0a86147c48b85210aba35c46c48d9d102a0c2c4ab89b510e21cec1204a0d9be60a32505c9d710a21b7449684690ff6159c1ac8217082e043c3a2870d06790a3668a8c5f0f0a092c00589e113be126429f8c4918ae31b46418545182230644b58c530f9e21f4405849707fe38246d289d90dee02bc33b8d7b1aca110c5c58b75050a0a3472b4957892e35944ab8e56940b1c1c38589d48177278c12280ba824b04945d0493d92da24f24bcc51b12f20a1249ec46b12792266428891f04c622624f8c9e913ba27c44ef891f06ce1b6c4b6850f0de6282a4f8c9e913ba26c44ed89df140a25b4384883d0db6218c376861d0ba627c402e82c505820b242e8838f06521fac046897313b1282e384883d10c61bb430e8240913316bc4b686db08da1a142e187d10eb601341ac88990e8a079c20b82b293e30cf44f886990d4a0d62502c9e9123e27741b3836113be28144f04a098d42113212ac2db1ade09544ac48019b320c1a093c0ad024d0fa64f1880107d128164b68709107a1b6c43186ed0c3a28124a8c951060d) (q (ReplayFast.packedGroup 6 0x153c526838d10d6028410946d393d60ef44ec812704a6275a214ca5f0686247c46d42e586b60d943ba89f505b22072129c4af096612dc4f089830cca19643c489eb077a27644ef85cf0c1e31245c5809f0cd2279c2d0874d0426094c25984af13c2279c3a682130b4212dc6d2849918be14bc1258c5718da320c29b853f0e1a09b41318d291a2a14ac1ac89290da2151424d8d671c56153434c89111cae0e1452f880518a609443e7851710fa146c4058d1d1a62061c4b2891314d5094e214825300aa010417285d514d910a61a786990da21c1c1ac849a85cb12dc1de817b12060a5c221425380020ef417289c30642094a172c3bd13be175453686fd13ca1e5c236896d0da610a4172892714df0c841494a6d8e0e1b441d38407141929ae6b78918845b1e041164a3d85120eec407498193d209b421042f1898e0bc44ed49199be636242b58a37130115b66b78d890ad61f942b98a3d0ad91e1e4b289190f0e34f2534c48107b21fda532c383137f26fc6cd493993ba05442b389390491298e1368a588b9316142e449c993d627241ca4a6193b6172c2624a5f93d20d8418a834294bb189426389da94b30a245014a4184c6189251ac4610c35126e24d8746945f06c40d9826a8b9b1c2c2e64a2986b20d8a502c1370b2d09fe438827f071909f613e8c2304961e145fe8bfb146a30924d1c9eb0782268a024c9d7083a01224eaca0513cd10c621889de9363096c4d841318262276a06fc5c301bd27464ea89e685871e544e8428585860a12174c2fb10e21bb41c642c385860ba2508c2c3145d05960b289da8aa315444f445038a06277a30fc9eb05120eec1c7401d8e121c3400e82ca8867218c21941f383e6187a432c86513b9281e51489dc834b221c0d249b3910e1e9a4ccc99913d1225644a89dc91071e544d944f789ee278a312c88313d10bc612e8624841b0bc410646278f36189a352c6a513cd274e4e989ea927b24f44f249bd940e27a21f1c9eb07c60e3a148c29114811c5e38b89e887c327841f085088d0308e4508426f84de1a0202bc27100ad118e3cd846286030bac180423b8476363a37ec3bb04c626f200ec3bb13d1005600c8015033d006e00e801b033d116e22d86fc8aa704741a5839088a7154c27a43298652114a52bc11d06520e3a114c229007129563868a3294a7247c3b64a4f8af6212a4c4c13f13111cbe17082d9107110ce438843305a50ae639783590e5604b211dcd91057208ea0e2c1c513bd15564ed85550e3d29361e18a4c839712cc2e6841103952936136890294972794171807f0549126e5338742838b119c24d41bf837e07143a34a479306120441a44e98d62027431543518d0a13a41a8841708ce165a522c15104911b961d586e49487278c12280c90d19290603f89fc947f278435085af01b528f67118e130f7e205451bc4ef1b3d24fe49f89de922b24544f34a338d320cf2407c34b1215201e403880f13ed28c6194838e8f4f1b443d34a2f85d2252a516c7b507ad28ae02e876a9453064c514471786ce097438b4a29828a0632513c5fb042d21ce03f80e482bf04bc0af821690d327741b3805b11291e3e38488728f1b27a41de8868837f06fc0e888de849f1e3c3c6824e840f083c10384e68fa314bc4ee8c1118321f4235bcc530eba31bc35b493193be1a4c49847d785961a6a35cc46d10a21f5a174c8610a5e30644b58c5505d21ae44ef4a25813e0942511ce23144311fc382459f883624442cf49879be6261a501c2e31405107e2dd841e88d321442344a1f93d20d8418a84a4943b27a41ad8349067d286e37c81ba90331dfc40c4a198e1a1d124bcc10901b510c6218897892e7276404589728307247c3ba88710303060c0c04a1785fe0bdc41c4a15842215ec43c4a1393b22e2c37b84908c3f187c2bc45219a2a14823d1c15103191c162968705061a0ee415e46fd88f6107a298c9e50f4614c2175c2eb0df90696374859c833f308c61289dd034a067a508c08d0215241e3768906941f23ec3b5417b84da05ea1cbc39713cd1e3e350878f049d26ce38489b29417216416a49f1877619121d9c5af13c20ecc1d58138907708e441d49cf811a0f9a055c0ab0065270e14982fc93630b9c1498a02935f08dc0044999864215424a9c0b9059924fe23284708c63260c191863108e9229e2e580f2913311ac47c4895845e12a2424c887139d04c609889de805f00bc10a473b93061cea263c9e713be0e5e4b6884882cb277c2ad84c702ca0e5a424c9e71222212242fc85108360f720cfc19f042906760ce89f48b7f16fc42f488581720b9c16b4865845e0dfa3f8c4c90fe120ee0a8824883b7278411781da8fa3166c3e6c6ff12d51e2e715847e89fb13f42838a8f13c11b961d283468c8b09b432246c392da27520edc9e1075a053c0ed46af98a61f344a54625869e094a2cdc5130d8624122a8c36707dd0bf617d82fc8a930c64149454393be275c11f892b063505e66248c5302f2277a27bc685096e128a239cd290a9a152469e8d3f0f1634d43c3880b0c4a0f4e63f887c87730f144f440a7814e27ac1dd89e88677239454388e0861f108c3b840a7814e27a217cc80b138508fe4eb84b3047d036e2cd89e0817b1a7c28440a793d602a44ee891f014e276c05e8699069e0ccc4f386db01b6277c4f386db12da) (ReplayFast.packedGroup 6 0xc545264a91863e0bf23d1c7bf0f4525464ac8d1d12a128ae05489e492c71adc4b7403d8d061a1401e89da8e2f277c4b486c88c670bac3194389872a296c1c4435d93d229dc52d8716821b27645488a2b0219086610c896286af0d5c1ae89f4920710343a04229845208ea3d8c9031b1d152e37687b08a8f0b8c4a942538a8e152c3f18d3484a32e2c04f880504a2094a2bccc490d6d121622889de83e7218424240258efa1dec0f980250af119fe30a84510cfd123e1398275091d2a4602d82fb02192a3e4f483bb07dd250e1ac867f928619fa344c9dd029e1a224a6c80b0a9a34d41c2894c91db279c36b88ed13291abe4f08c61035a312464586ae932720643bf84171139123e12289930b16123a546cc1912d52a2e6b389148c7325bc43e8639191526564ca89e684a7277c62481791296094c0d68c8a951327ac14487f28e6f247c1f7416d835a1cda0a3c14702da0fda454c6ed123a1db2422c84513cd1b7e4f2879508151b3636f86cd11512a1e6368c8292e334a42468970950727ac0d68a4c950301cc4ef8685112211842af84bc8eab157c3aa45ad88ce16b42264a7d84da27a22b8c57113d129ee21685ec8ae310b42b849159a2a202c48a4a7988da13c20c6c18d13b929de53b89e8922b37cc694848d1a6a153448a472d8e5a1dd253bc36704ba1892193c50f123e0c9c472432b8a1e054419588de8ec3165c19d468b8d16277c448856108c212f20c6c14b031a05842704581829216040b0818c830f205c68e81871a621d8253ac0c713b123f61a58390900f1a1447e41d183a2126a003cd8f1b220ac4003880694e71b4424d44c5898a276a538c0ed0ee90d7e4f4835f04da0fba536c6850da5184610b863b09021842535c0850a0129364f583ad07c5095e12b89ea89bb159426e4a458336168c4ed43fd842604541fe4a2397f605bc5fe49ed8dae085a1b6c36d0011270e02e891f049126562618a8509b1261e21689ea92ff1a642ee4927948a1ff248acd4b13d9240e4038d90916322c424987c691fb119c30d48f1923e0d0a38fc9db0b96166e48885610e3d06860d089f48aab1184273451b93b6160c2aa44c588361312142c71d1892145c430859b02f2277c28d82850bb21f1c002819e91bb1bb44bf891d11c922be4ef8683127d01d603980750fa71c54431876a8287050c3e9458d930a16344f5489d952e1d023e9c15508991f462b08a608f9f34c43c3c9650f0e34fa3d1ce130aea288a3c8ca89099907563b581d50ee5010613380408a13142409484548ec325944c345bf922a16fa3adc9e904d617b23a7c05513b91ba624087ff0fed1b9e4f4826b07dd191e37688dc8c7306b4247c9df1892123a2bec2130dce22a2271c9e907760c84131833c89a300e4001823a899f130c34c833e892b1a6448f8342806300c44ee44318c1e0d621fec7c913650cd6233808684a7278462f849911f908b618d88ae810f277c07c837112d224343b0407d80fa021c1b94209864a081613a84e2834f1c34203417d8d32287a089c05506f101be54b87448063279c4f583bd0f12094c0d6857d13ae12bc25985a10d2e1d6c13a86470cca1c3413184d1052627642bd808b00de0dcc042821f040608244ef866900620ce4116875b00620cd419c89eb062a191c1de82530f1206b42be89d70d2e09d4332870d04c61344149857b13b2022c1b9808501f212bc25985a100de087c101820913be0694368811313d60ef41298789035a15f44eb86970eb609b437482630da21c34018833506720c5425784b30b4238ac13a86470cca1344149857b13b2022c1b980851a5234546d28b8b16e6087c10182050412277c35d885105d6133c1808d6705a22e8417f82f71cae069c1a58a850fe60e9450b89f502fa1cac3ba836300ba0dea0d3c48d189214dc430852f0496315c29e87d10d6e15142a6838513be12f42b08bfd0e3a05e443e880b1a6a352c48989191ade25946988d1d182210c2089c8190b4a044c1de81ad0afa275c10f8203040a08244ef834b12da2a143f989e5130a0eac1d281830da227d441c817d113a1e8c1fb411382b612f4089841d034e01f42a189e4834f1e442bf80050c7618d40d381dc845b1d8c49587fd0ab227940a8828b0fe6069c0c641e186b60d944fa41a787562652089c3fd022501be4ec82f705a601bc3e9418385ee0b64169417d89b2126c478822c8063191c4f583bd04a61e240d6857d13ae1a5c3ad82750cca1c34131826d09a20a4c2bd89d901160dcc04280f9095e12cc2d0821f0406081410489df101e056c25e85110ac215643b1803110a20bac4f282d105fe0bdc1f183a513ea10ac1ad84a480631ba436881a5103200c430b81290c7204dc0ed81e103ba05444c28429034e1fb434c874f0e8d00c61ac85dd042e125434c800502fa12942bf80310305134625784b313be088c190813d0ec614444f381a50da2168414b880f025e1bcc25e835909a213543a2475b93ce1e244f583bd04a6277c0d6857d13ae1d6c4f583bd04a61e240d6857d13ae1a5c4ec82cb05ee0bfc10f8203040a08244ef8a1d13ea0e943e7854313ca0e743f947cf88860e743f9475b852e0a2422146d393be119c3ad425384a6275c4f086690f1227ac1de89d913be279c3a686d3036e06d4376857b09c60c94216800101ce1edc527829313ca))) (q (ReplayFast.packedGroup 6 0x1a6418b83ad02990c5e4f084fd055a1c0a0dcc9eb04ea09cc122826d0e1a0eec14982570372278427e832f08a223ec3b8414d949a05341c989e50a220d2c423427b93d227ac1dd862313b9053e4f489eb077609cc13a8245126e2772016c9eb13d200b44f183bd11a2234c46688891196143c2a58a9d10c61e543e4871513be279454189e104f604740db81b501a2141c30b83170846277431d875b029d0c5e43183590eed09ee01689e313d627a41de850f119a152c46989df104a222454e87150f5e218c4688a9311960e3c19787e1141d053e37a8678826f07cc250402d93ba2224466854b153a1e5438a89e5005a08e4117897d13bd00b64f589e91196222446688d1005a04dc549886311a6143c2a587c9029e0174124832f07760f8a0a7c0750eee0c5c24284fc826f278443283170a96017403a87c8805b277c469811d119a053c28388d10fde04dc4318889154e1c542d0845513c227a44f580d1077608e44ee8a9313d22344465850f055a0a9c1f788c704d609ec02d802c9553104c3e8402d805600b408542ad847227a42e282ad00ba11443b84aa7919a2a72552c9110ac2106406784d2829f2774117814f152623444658aa5119a2a72552c5a104920c5c02e80748fef218c3d687f6953b1eb42a54a9393d20d844ee4a878f7e2a061c18a9e94ff27a41a7833c9263121c2a5459d93be11b44b68930850f1be42ce4079850e01e2538cc6907a5286e50d821281c300b4070409f813e241460889c4949727144ad46d9888627922e3c86112b6171c5fd44438db625b436c8442949322c44b748d98a6e23622fac71d116614f445885f494831c74459853d0eba17d2493c889124d19fe30b867e8167235405949139a9a244a48bcd4d122d205e6a5891684a7205c1294a2d902e34da405c80b04a521f6640887c929732044a5427d84fa315a512c27d18b1002e13e800a8497092c62b48b38496316238ec24b0015145638e85148a2f1c7428b48618e3a3152289c8610a2514be430852e813f027c28945818b0227721a8c35113ad1e6648888b28d9b1b3410945bf8b7e279a0d4c6150f31061e0098186801b00340d4468b80e61a2a4fbca51080d15f638a857c924b24944f149bf885a27aa2ebc5d713c900460db801088a7222422947b98f7227724d9ca9d13b921260408a8082db05b44f14807900e275a260c96909811e5e52089e8844b12041124435886a275a1c4c38913d5137644484dc84ff247c13f41a58e0e0692313c797109116ce2d986268137023c04d4963811a152a459c5610b2e1b6c4b688b2928b1c3c49ac7a913651c663848718847b098c1dd823c924b12cc3d547d193b61a0c3e848d98a7a23622fac96f0be923664b185f491ab027c29746cb862a1b2a462c8c5190522c64f08c5f09322a1a2ecc5d9002a219c45848c598c231b2456c9d917161bdc05944d389a6276a43dcd291a6206ba086c9d9045e0432439c26d11591ed64ec82fb0f6920e60b5802690431a8427d4805923a0db61db89f712361dd2095c68902550c0e12f8871145908de11b830306d91ed64ec805b12e5124e34f8a3e82470484091849303111e46175882105a11b1e1ac806f128500261b280088d2b149434a405180a20f9a1f5c3b707d61dd2094c1290b2d175e4b689348a872a4c4f544bf897e29fc1ed41b9924a27aa0d5cd670a4a26fa0c3c9d7017221ca0bcc887037606e40d54053892e144402989df189214dc36387910d320eec131826d1a2a34a4246839717fa38ac25287850496315c29e80a9014e1e542a182831b4a395c6bd89d91716175c04f8a25191620140bc83d512961adc43e854d030d1e464ef896d0db62112363c9df12da144436d8845077628ca344ca710ed5089623586170ffe0892339c76b0eea0174228824904720f822f1c9d7083604b22e3c6bb13b9130e3bf887a88d30c6c234436b93ba20e43d2431793ba016c1b58688852b178c4f44011802600441df894483b703043da8372832312542614157922219d2014c70d04da098c1ac8673118a076c1b182751492279c0c88317052a1c341368359118a076c0c880290b82277a014c70d04da098c1ac81db118a064427a89e713ba2924014815709b21a6452f89ea862f15ec18b88c70f2201742e2823913ba0d8411189e71492235c24a84d90da21b1c10989d913c622544f085c7090e11523c8c6ed0ee9134e3c884d2918f0d641b18423013a16f424a86748ce7235446c8774852b0a544f541578696055c4528a4b054a275c175894280530d2c01489c883231bb44f38aa50a221c3413689dd06c20d6446281db06c601743ba88d711aa231c21189d90ce608744f389dd0e1a0644109855913bd19ce2bd8223063222542e28191023a278411c86730425231e10b89e7154a0d644ee870d04da23144f386d7118e1a645248a5f13d506464f389b30322130c0be89ea954b2a144ef48c591a2232c3ba41db918a22f43ba40bd8ba2076a012c9e1004a02f41db445391de114a54fcdf31bfa1bec1dc8436868b098c1dd8344953b016c1ef46ef93d20eec4de44358dde10d254dc9e70ab2170254cc29108592a564ed807700e624442098a608c8326141f143c7857a0f1c15546358d320d3c4f389db0d26190204dc09b0c691f864ee805b0fc1112e4ef8693089506a60d489ba9527) (q (ReplayFast.packedGroup 6 0x1a144f384c50ca6028c2c1894e945b1e0c1f7831f05fa276244ec9670299222e421809d113a222a361c9e70db61b0a202c17f080928863c48a75094526e650b82d0920b1d4c3b4890490fb318463489b910f926be1d482ff135d09564b28d9d04a9096e16f825b13e517663b285d90b45136668e84d8941f28f426b85a902bd2816029800e8f8730440058a250a7a0f542a683850aae1f944f0814f06fe25bc704889707fe1f0a0d0cd8f1b2208a415b82b1034122d64ad88b4889717bc407844a916f15a449642078dda0c7c25b82390436028c04e842d09ee27640088a75040e2724042800d13c1074e45b81d284b3292c12c49f58dda260c2ff854a931b1aac4c64485801a021425e80f909d604a60948484920702dc48149d18dda24b431b858d13c1272635c8760924b033c05884cc8e8f1bcc19146eb86ce29722aac4a10aa9101647488eb080a190c260456d912e0e144e589c88aab359c2d18d1d09b21f3c2b644d9945a1d1a01dc9e712221584492803b0b421b4426c422390a21baa041c5550df101ee05189e713d2214449d86db12da09e418485890b0e01ec041822313a215ec51949c99a3a270469889650ad9271e6308c6913c20f4c43e85d913733124250497d8b4617643b2456d9ace15b2262c4c513b5254e287880e8c0318042fe86368bff17fc2fc863687f727a418a83fa929f1f2442344c58ac213124a5c9e90b8a1dda49dc0b701621baa192c6bb1716235460c896b13b225bc1e98c8b18d20ef4192895b16e612423e1c57313821f0a3eac7d5100d167e2b0859e8ebb395c3ae891392de2452482cd3f1a520be2157c0b7055d240e058831c91f70984471475593ce119c23085970b421d5427a48f39b12067a469c9551c56117a3fec58f0b150d062ea8a5b06810fc60ad84f102661b1a08bc0b711e5014644487fc803322241f840178032005c4ec8117015e0142468c315129e279a466c28905be271a465cd7b092e360c6ce8d9913711f0e6c387c3144122d663485a28f47361c2ae8d9d0fca20543d1489b87520e8c4fa419f8a4a1a546cf830705b61e8a090c121033d1fd63428a348f8322c462586b68f4327a41b383ee8f0727a413689988dd71a1453c46b994da277a339c2130f921bac3d044119086186c21a84110f9211844fc43cb93c60efc33943b193ae106c1e583b088171ae43fa89d710e2218c3c189d91126102a2f1c2e30866100430687730f82255a22ac57b080d003e007858b0279008e2f1802282571154167812a908f210c38c44838a3a1764241482581621d0a347c26305ce1f8a19ac9df0d1e0cd234ac69503551f8e1dd895284df131c13789da8fc30d2c4e444ff89fe20ec283451f84c6147a3d9c6f701660c3c4b783d30c72322c634812717f621823bbc3bb0cf10d161a783448eb7271425047479382244c381c7e31a6113f627f883b09f91bd62b089e6898b276c48884c48cf327a42bd84068a270d64481832c8a1b144c4828c1103e50b3e438850d14a20b3a339c9e3018e089c0fc45a39892277c3b2894b0932318425044f384c627a2275c34b072912164c283ad140a1fb2094c12907591156431812a875b26141d688e484f723bc2cb832308d609ea1c9c165025e085c2cb893a862f277402d822700c10c3e4b586ff013d0ab625086ff0a2d09ee4f2896d09d5095e24385a0848b277411387e0805b276413d89e9005a278c4f5827304ea09141dd893713b902f61ac88b5061d00b64f4827b04c609b4386802d13d6232c55689dd04ae278424089df02fa0e4c4f5828913d627a413d82ad13be047401689dd04ae2784240826d11a21c3446580bd0b4227641b082630776234c46688870a1e05f422a89df13c21a14208830f0b86173c38b896711361a9c18b445593ae02bc17184330ce61dac014832f00ba02742e783990d021f4411c839d073e285c1fc439393ca1b6c4b684c30d4a1b521c7c9db12222aa218bc02509350c3e1ac830e855b00b44ee825713c212044f4827b04da234438688cb13d602f42d089d906c2098c1dd88d31112221c28782ad071e2724197834b062e0ab44ee89e904f6098c36d89eb077627241a5802d04ae2784240826d0e1a232c556817d09861b5435289de862f27944ef83e502fa19cc4388863136a275c3b186850b86104447a830f861e19d2156c02d13ba095c4f0848113d209ec136870d119627ac05e85a113b20d841318275155a143c144829313ca052c18c817d0f4a144402984c313b61b5420985a309a5095e4f4827b04ea27ac1dd850f075a174430f839304ae0c644f2834b0a2205f442340bd811a121c4f080bd13b109ee4f489eb0776143c31189dc83730e644ef834b0ac21eca0a7c8b30eb90536279880d1012085a016c9d913d227ac1dd8a930a1e0fbc4f489eb07762a4c287827304ea0d0c34c802d075a162c0a68256805b27a44f583bb0a1e2a4c1a18699029e278c46888d3119a232c0dc88d3029e278c46684fd13c227a44f5802d0776143c54983430d3209cc131870d11a2232c14489df0e06185c30a82ad005212e44388301136a250c4eb41b993ca1b6c4ef84fd13c227a4131827504e61c341dd87030c2e185422882ad00521d1c14984b90601053e4ef89eb13d2143c46688d1152609ec13a8273048a053c38683bb11a6232c41281b90686) (ReplayFast.packedGroup 6 0x167c1c8863904a2225c68e856f1a62155c4b289171b0e367440a830b1c5625620f5c57b051217bc2e8808b134203e20dfc9d90dfa345401d83eb1b4a38ac18f83210972143c4c184990dda0a2435d8d7b1822002c5c588d518320c3c512853d047201742a38533074e2dcc0f5850f04721a1402e891f0ea61d7c4e1883b11561d0419581bf093602c42cb88a31142191a0f5c6370bfe18040f388e702a220d462f88b10312063c6b385450922064c4ad84d118d226e20ecc50f00761c24258867303b2247c3a987971115076621188430a1e00ec4fa882b040d05fe02e891f0ea61254030846f093608ec36d8a8a81d727ac11c86010ba2270c0ec861e814b279c01d89e913d6395c35d8d7b1822002c5c588d518320c3c512853d04721a1402e89e1029e129c075850f064238ac0bf8da507d6029413183390af634541bc8927043a15140cb819b0476167c5fe89c512b621f448a8d6714362764148823e814b00ec4f589e913ce03ac0bf83eb1b4a01747158321063e0a245c58e571af61a1450e8547082213dc0fa89eb13d203ac0bf828906420c7c2a38685014a10bc32b81ea885f1c1c608800b1716235460c830f144a14f40a784f71a2a15146bd803b13d2279c4f5828913c20174075817f1b4a0fac50e8e2b0472129c6308685144200741668c4918a631a426e84a313b107d60fa865713d60c8418f89e113b207ac25c821b013a0e9c216858b135107d6608800b11aa30641878a250a7a053c68a85451b4a08e44f084a713d60a2463086ed0d761a145108533074e0e2c16686890eea1de462487c718a631a41e981f5091a34a40058a250a7a23540a78d150a8a153444b856f18c231246298c691be60ffc7048e570cb2137464581790b4a2ff44e2855483eb128c4ec41eb83d627ac4ec84b9074e0abc13c8309085e269c35989a303ea142a251c2e105b227ac1448e5705fe28b44f584a3125e08642f087f289bb19643b18c8b09ba24ac2688d670eb913de4f489eb02fe1bf44ec44119c5608e402e89e1094e2e2c46a8c1118320c3c0a786bb0016289429e891f0ea61d7c1bd85d50f2e22ac0cb816f1a2a126c11d8bfd0a8a1b6c4e28d6712b621f448a43eb86420c7c144826d05fa27620bfc9e913d603ac19089e100ba05fc16082c90af625ca0bfc05d007627ac4f489e70dda278414480eb096e218c42187090a1e0c7c1908a510e5208e4342817f0e12017448f875306f61754493888b149905fe34487750ef21df427b81eb132e20ac1b8898d130a25d41f580f902fe119c468821707a2159427587fd082113de075850f13d627a418f83210076279c52888630e121bb43ba87790d12210c25b89e105121a1427b8719040e16643e484dd042e119c4038733826603e2394c50f0d0a098c1a785d50d121dd439887330e5226542cb812d0b1e2a644ec4a518e12279c01d89e913d608e402e875706ba0f7c136836711160cfc4938a4d8ce605ac10e8a1513b103ae11c803b13d201744f084a713d60a245c588d518223064187814f18c2279c6bd800b144a14f43428a3d1892314c6348e2b137a34542a28501039636942d680eb00ba00ec4f589e913ce2784144890b171635ec72b89bd0a02072c6d28c110016235460c830f144a14f40a78d150a8a38ac6308c4918a631a41cf870d143a0fbc1b28a2d05aa2762075ca510cae196c6458a5b04e609d44e881511076050c0c784d103361d742cf8d6708da214407580f907e229340544a5b9af600ec71589bd0a023694608800b1716235460c830f144a14f40a78d150a8a31844f5828913c2242c6248c5318d20e7c72b8a1d07de0d9451682d513b129464f58289121626f428081cb1b4a38ac1cf8e5704721a145108a5104e609d42e889d10c3e054441d83ab031e0d6c516887705a60bdc4ec4a519b4a14044de8e2b143a0fbc16683651459293604e831a945b0b64150829b03d2359c6c789b987a624522d6cc1100162e2c46a8c19061e289429e814f1a2a151411c805d13c2129c4f5891f0ea61d7c24a837b11e2039c254849b032e059c2bd86db047600446b38c8b0eb9072e51e86ed04721a1443187090b5a1c2442186ed123e12540e580e7124e12a43e4857b043a27e22d6c7750d121de44dc81eb132e0dc42d680f8937312dc376868509ee24bc2cc864111ea0f4431b450184da1e82225c9eb05120f8c1c883a3073e1cbc4dc426985120c7c190854706a2216416a89d8807700ec4f2844313cd00ee01d89ea812321343bd874080472164171802280771a1401d8651098a279a01dc68513b6279c4888561124a37cc52686530146160c4a78da50caa322c4f48e571c5628b46948c11171612346bd800b11aa30641878a250a7a08e402e83971ace09a44ed89e70ac2244420d809102b200ec230850084d300e41348a4d0ca6028c4ed8583129e27a437e89d884d334541ea87c31306112c28782690d72085a225c9d90072276c4f389111cae38ac144841b0896020c458867512de120430b891506c213f2526c685098a279a51ac82b05920b04340854a8107276c20d86850e1a1c2419e82d50d322164171851b01051cae23086f88c8f119c47c455b8e560c043ba409993b6156c04c8091099a29141fc8379123e191a516c9eb13b627a413684c706ce27941448a2d13d2276c26389e502f6))))) (q (q (q (ReplayFast.packedGroup 6 0xb542168a4f04e62812052c39700db08e4342802b0c9216bc4f089eb13d227944f384c500ba129c71583bb1ace16ec2dc86f91716304446a8c19061e193c6458a41029e25bc72b864b023a28946bd86ed014a1bb46bd802b0c9219342d789e113d627a44f289e71c561a142628df30776359c24685bb0b721be45c58c1111aa3064187864f191629040a7896f1cae3184325823900ba210c423894f10c6108c03680871a5215341c2855701d6345444588970ef227043e38d871b3a0b6c4ac83071b32360c6b789651a6234743b28c691892314a052cda5014a27ac4f483bb07d61402052c0a502022454268823b11de065c0c781510c6e2384287864082031bb41dd828904c60b7c419872d01d7279c1dd87290ddd021e3ab835d111501b63768d91045200e43ed819711de063c1bd89b68077276425c87b5042100ae4f5802b077627a2015c9eb13d200ec01580a30ca235ec5c5823900ba01b41fc808710a224ec13c83090b12297c34c816f13ce161c36d896d027627ea043c23906fe0d8403083f9032e08ec32a8c8b1822235460c830f144a22c44b785f5034e0c5435d848d1ace0d7c2018a5f07f634a434c816f1a2a37cc2a6889717fa0e144e089c50aae361c4ad8d9d13960b6c68e8d3112ca35bc6c18d99060e1efc4f389e113b208e44a580c11c5619443298983010e03ac4f08843058219fc34085b081d736941c186fb1cad021e715894f1b4a395c540406d8056028c328803b0d0a1bb4043898300da11b4428893b08c609e41848589027e03ac28789e712da05e450d898902761fe447c40eb937a214405d81010426161c367841b021501b604389830d4e1a7c4f4802b0ca600ec4f2828901d6143c4f3814110c6210c38481d9098215a4380892d07ee07dc3bd891f11de08ac3cb83d900d905064f280eb1cae017401d89e9010e38ac4ec8321063e12e44f38d67005619546458d7b1822002c5c588d518320c3c512853d04721a146d286fd07d606fc68a833903d60f54030846f116208ec489413f8d321b0c0bc89e68217164439f40eb810e27644c186a70d3e1bb44f4802b0caa322c01d86510ca635ec34289e7137a03ac09d81410ad204041fb892d0d3223bc47588e90ea61d7c321849b128619fc450844e81d730440058b8b11aa30641878a250a7a26f468a83d50a0238ac4f38d6713ca1bb4051823900ba253c6d28e570216395c608800b1716235460c830f144a14f468a83d50dda08e43af873702fe03ac524410b925a18040a885671162063c4b7819309a22452080c1410ad210a2043c02b0ca2021c428893b0146279c4b6815a810f38ac015865519162e2c46a8c1118320c3c0a7896f047200ec02e89e1094e290463086ed13d2194432986bb091a35ec51289e51ace0a24043850f063e0c844f38e570202160c09f8bfd138a256c63485a304a60e140cc8df31c56017448f876906f61e5c69481971a2a08ec4828d1d0aae042a0ccc99f110218dc26881ef080a06640f7840511d61bb443188430e120d4417180b9039609b43f489d883971dd434483350b7906661348da507d6098c3ae410193ca021c4f4850f1ace38ac11c803b005601744f084a70caa322c5c58c1111aa30641878a410dda028c32886531af628944a78da507d60294080802b0ca2028c329894f13d21bf44ec41018eba363c6c884d10476204404781970201056e49580dd0459042e6c38d3104a9040641688d0814b38ac48f837b0f2e065c11d875c810f27946b38e2b047200ec015805d13c2129c4f486551916028c32886531af61a144de850113ce28f40438da510861c244a7813b0282114c27a812f00d9021e4f38b8b1822235460c830f148228943ae85ad09a2023c0ad81430ea901b62cb84170d8d00ae01589e50886279a015c03b047201744f5828913d2021c1b085c5062a0fe40ca89d9135e01b411c89e900ba021c1bf89e106c227ac4f3817d034e0c542e282891086029413182c1059215ec33f8681021613f40158a30814b27ac18a840280db0294139857b0972112c01583d7021601b443b8399074610ac1a140a586c227ac4d78199032a0c5414486cb05aa0d3416c889b10ee0e62043c9e7007627a44f582891cae1aec6bd8c1100162e2c46a8c19061e289429e82390d0a017437680a509321a7c35389830e9a2764043850f063e0c8425c8e2b03b236941f586fd1a2a06fc38682750672092441d837900c211bc195892d0ff2066c11d88ef11d623a43b387530312167c3218bfd138a256c47b854503d6317c19289151ace24a4523893b08e9021e05289d91306126437689e7007627a472b89eb1af630440058b8b11aa30641878a250a7a08e4342805d03ea02944f3874d130627a44f5803b0d0a017425b8709010e098c13682c1059228d4340894f0da6072c06883591115021e05287091086218c4f3874d13061a9c376803b13d208e4342805d01ce18dc2ff89f502a2159c3f7882b0f921ee404e84230eea26f45198101010d07d66d286fd1a2a07d4386826d1892314c35b85451c5603ac62f8c6907a605fc31b81510bd6159c0c780f9032611b42688d67122907d64f589d90dfa34546d289830dda0a2472b848d1822002c512853d04721a1407382d50c6e180416c81511076159c45887b9031e0d942a28d290326066c43b854d09a2) (q (ReplayFast.packedGroup 6 0x345471582891b4a359c54787d705aa287433b836505ee0a6c5b981e91b1e02cc4ff402391da276414489e90d0a008c18f832109720d42011c02b13b208bc4f480230dfa0a24342805d147a242c1ce839f032e050c16a870d04e609d44e880eb142e0b4c4da86c111ea29cc4c4409193c2260c3078217082e108c048875f07f102464f089830c1e0d644a1849b0122215c36882130ad20f84309870087f322dc37c43f1807207d21ebc8d5016625ac459871d1af63044253849109a225821bec9db0e3e158414e4351855e17442bd829101160dcc04289030c36248c07c42af89720a24342805d0a8e0e9c15782170faa04b41f3841d01162852194c547074e0d420a1c85905c60abc0a1429f87de0924139827506f9065e1cf839d045e0a2448f803701ce12a450b82730af6174425c82d301160a7c1b9402393d21bf414486ed0d0a01744ed871f0836158438386d1053a008c492849b12160b543a983390ba209240a880a482030a244f4826d0f0606fc17e89d8812b279403c89e71c560a2437689e91b4a35ec6b3802b011e157c47784f51cae30440058095045a0c7c164810b1222276c5fe824d0f0a22cc29e81010f1200c42db89d919163454184822f07aa0cec44080eb032e1d72080c9e711de30440058d6700f236944f28289012a27a4015855f09ea08b418f82c9021624445fe8785049a22cc29e89db02021d7c4cf86f882030d2c72b8e2b0dda1a1402e810106120cec4728881075a0cd41c48d91035a1f6c0d24197832e08a20d2c3db034a2622184cc1100162ff43c2824d116614f44ed808f00ba247c01b8269032e137c114833482031e5c48f8100859327844c185ce821727a447789950da21c7c608800b011e395c3548e2b0dda0174085891f006e09a40cb84df0452318429f82790f2e0cd213cc68504f1042e477855f133e239444082130216086c2c5422d851228f419485ce812b23bc04786ed13d200ac342805d0ed205ec1b3826d0332220404a88ab07b626543688988810f1c7c0438a72839738241ff8d7b11aa1c74459853d07aa15341c285570fca15cc43088f712de225c4e08d871b3a20543df8e131c461c142458e1f1c1e37f41c18d991b0635bc4b28d311a3a30445084095812a24e446841c3844e0a240e1820504e620a20dfc31f0f4106664f4836704da0fba0a1c8ed0d22119c2ee41158d420f82075c05d02a2063a043c6f914aa146a03ccd7b1ace2794342805d096e210c03c811d0b5e16e44f08c6113d6395c08a828913ce27a46f98e2b126a224438f86bb010e108c24686ed10c6304469480eb13b22e2c0058d15111608bc46a87530ef230643e3896b0a7e053c2a2854d070a050c10d8289063e0c8421684b90522022c4d0857682870ecc4858a57073e18dc624815118a609240c78c6906b6066c0d083d30612155c44b8bfd138227146c384a11b3a264416d895080f3210c01589e713d21bb4384886307d61c7c0cc89e707d61c7c38486ed005627a44f289eb096e1a1403c850f0b422ab44de8a3d0146222c25f8753035a166430f88f5028621ba03cc9e707d61c7c43187090dda00ac4f489e513d60a2425b868500f209b41398275037e247c19c877513a228f44c483d111ea166425f41bf9086279c384802b13d201e4131899305820b2413a89e507d61c7c342805d004e06fc4c38972837f27a44f58a3d094a072c0b38559037e19cc05184be833327844c1860f0b9e0d640a087971326222c2cb81938b42260c1eb86728283247c1b3877480f327944f389e907d61c7c43187090dda1a144f58843096e01741fc80eb07e2064c48f89d90dda218c38487751086017425b802b13d20fac38f89eb01d6264c34281990dda218c384877513d60c8418f8289096e1a1410d80a3130e12fc0a080790abe2a1447a41998ce615644cf835908ce0a2c0cc81ad151204a407c419989da26744cb837101f1064e42189e70e12017425b8863005627a44f286ed07d61c7c4f5868507f203ac4c98d151a5237cc608800b0d7612347158e571af6359c19f8027045a065c0b38bfd049a08a40df87851166322c276853d07aa20ac2a6819303320e144b78557112e27046c38d9d05b625641838d991b0635bc4b28d311a3a08ac4e28b8a87e3210c384899313d228f45198a0f0bba156423380f90ce602741f843f993d20fac38f805d0f060d9c280833f004e0c7c0b589d9097228543da43eb8f5206921ecc70f0f521e9a1ebc56907ed0df60a889d086f31e14459853d066b345460886bb1af62ff41268785029e151448a81f300d90c2634285a504f3172c2cf426980ba066c0134255811e02542ee41bf835a06fa116c05d02de009a115cc611169081e1be83af088d080e43086ff12b5014e029813c83ef23540a7806d0d76276c5fd8861138d07d60a78a4112de25320f7c143025e085a0f5c6eb13d1076601f8a98839704bc4bf41bf843e29d410141998326079446241938dda260c3f586ab0c061ad20bfc06d09320f4a0a0c9e714ea06b41de86ed10c61a1424289d882772614275410b930a230427584d6814b18dc4c2864109d6143c09788d080db256c43e402b80ba08e401585af13c227a41bf89e9005627ac2dc85bb0c9a192c2d789e100da0eec37c8883014a276c4f384430c4e0a2444889ab0436276417180af0522) (ReplayFast.packedGroup 6 0x38ac28089bd1229008e04389e10056008c2dd848701b6186430982c91306183c1ac84af1cae182425889e513ce38ac14489e90dda118410e8d7b0d0a1bf403088710fb226d4132809080c31fb404186bb00f201842168093016e105c48184f105c6215c42682d50e1a2014344409393ca1bf468a89e10932317c608800b0a7e0d646d282890dda359c01c82170dae024c3ba870d14aa0b5442c82e3076214bc5fe824d03e622cc4ad88b118d215140bf891481271d7c24a849a81071a144ed841b12221584492821702ae23b428780828123240c10b408793b2279401189e71c5612bc2dd89e908c2020410e8d670d0a017411780871cae01e42168a3d006214044de8c490d16212429b8bfd01221e14125853d0126210c3d6870910c6116c4c985bc8127369419a85f71259021e14484af0b7627a4230868513b6106c4888561124a0a2c043815901f1021e485850f063e0c844768087042e1eb422d407984ea081443c80c5083a0e9c273406194fa00de2808783152100c648f80e7112a15ea011c9eb0dda279c4f480791b4a359c4f2868500ba0a247158023023a16bc4f08e570062143c44385a1155a04e41d983910e3e028c211839f1892304428089bd13b214dc13e8197045e14f414f886f06b603ac0d0819b0b3e0cd2018c0231cae16bc4f089e500f2279c6f98e2b051212344f483ff1b4a35ec6b38e090d0a00c401b878902f6197433285b713b22e2c69484c51916345411788d5012207d41878c11183100de4ec8d6700f236944f389e50512008c01885b90df216bc4f0811d1be638ac376848d13d235ec37e822f006e34a404a831f0642027c04880611cae16bc608800b012624445fe824d06f1024e608800b0b5e278448f82690ea616e437c8e5718c223b424d86d1112209e421183350f8e14fa030c0610126025c3bc826512ee1f7c33d409f9a2a395c2d78d670d0a01744ed8bfb098a24442b087850cc2249464580390a1a1f0a04ac07913ce27a44f28289006e008c2d789e1045e1bf46b38da50062395c08e8e2b0dda017452b839106fa312429b8091032e18dc0758c11033609f429e83350ac20a7413c406189720a24342805d055e15ec148808b06e60214481861b042e14d41f3403784da1e0c0df82fc8063395c2d789e1023a38ac37689e90abe23bc27a855309d60c7c4c283ad064e1da4085891113b61e5c184402393ca01e44f38e2b051227a46d28d7b1ace00ac342805d0046143c44388890b42066472b871f0df21d8c051842318221aec4de83db13b22e2c0058d1514ea089c0e188d518923064125896b0a7a1adc2a2803105121bb4342855f059208b41e8890b035a065c05240318072245431c8641072208641a5839d073e23d401887671192065c28488c680631bb4172829e8047279403c89e71be638ac144848d13d20ffc6d28d671c12040469480231222276c5fe86bb0f0a00dc608824d116622c403087891cae00c42db8b8b191634544e285f512de256c2a6856c80c3276401b89e7004624445fe878513c2093445988b1012a00ac4c1860f06b2317c4f489db0d76243448489e500f2040471586ed1af61a1437e8061016627a4342835913ca1bf4030831f064212e424c891117fa1e1438e853f1a2a15141268c11121a2a5c48482890dda36946b380b7171627144ad8c6902fe02ec06780b7123a1d7c40c884d0d42395c27d809e81770cec194870d0ab62832059c2170b2e1d8413287f911ba0cac40189c3147e089c3ee81a4813f1ec448a4061921a2a5c48486990dda125405d877506761d84506885d10da23ac05b80cf1042190a01bc9e7004624445fe87850e3a27a44ed86bb13ca01e404a81011c560a246d28d7b1ace00dc3c48e57006216dc4ec8b8b19163454117809f116614f41ea8091122a25bc05988f6806f27644f389e900c20c8418f80231222276c34c89e500f202540808e2b051236946b3805d0dfa12e40438093000a00e40a180370baa15fc2e8807d0af5050e5fe87850e3a0934459853d13b6079c72b833481673044525409180ba129c268408789720a24342835080c3279c011891117fa1e1438e89e913b6279403c8095020238ac14486ed1b4a359c342805d147a28cc24a89bd04e609d44e8858d13b22394126822f113e22cc253853d09a211342f883351cad008e04a89e500f2279c4f4802b11da276437e809100f2279c4f489e5012a23b44ec86fd1a2a06240808d291be638ac14486ed091a0ffc6d28d7b1ace3824342805d00461e2472b8b8b11aa021c19081430d7600c464580b30d76235438e822f1a2a12341ff8d7b1c12017448f87530ebe09a423780611822126c11d8c190da225ac13c88b303ea2ff424c8258816707a438685d10af60a44045837312e62dcc0428871016603e43ba868912d611441f841e98d7608bc71589e505120ffc6d28d671c1201743eb82d5143a19dc17b82ff05c22dcc0f483d682872e2c46a8e571a2a1bb424683ff1ace382434289db17f61c7c2628561013e1c1c3688669124a126c64580390ea627240fa40879cae1e2411789e500f2279c6f98289091a27a41ff8d7b1c12242c1ce839f028627a437e805d0ea6065c043414386fa050c13982750ba2274430f80eb0756285c39782d2828727940188c8b0d762e2c46a8c4904960e7c38e87890dfa))) (q (ReplayFast.packedGroup 6 0x35bc01940a19ace12344f282890032275c4ec89f11a521bf468a8c5f13c212645ba8b8b0a5e03a46088c19061e22cc50986f7040623dc3d9889713821c7429f854518d211cc1c28da513b62fec34189110ac224940858d1d1a6225946b78e571c56246201ec9d7015e0b8c190842d030e03c412340339cae38ac48c40318a1e23f200cc01906ca0d6c1b3891f014203a4018882b084a279441187090512275c02e86ed02821a243bc89d9015e0a44117811b043602ec13a80331122276c01e856102ce143c09c813b1319046e4ec842d103619041cf839d02360c0a00cc0a113ca275c02e89d9052208bc08b89db0d06158454a88950031045e4eb829100ba02ec216813d004d02860188823133a265c415870901d202544f080311056109405080e9091a30446b389d713ca0a244ec80bd1a522e2c4f0849916ea317c29788ad061e22cc45887b3024e322c2fa854d070a1aec509895b028502864ed86830ac201ac54a8093042502561b3891f13c216bc3768983125a050434485670efa19ec307869f14d1024e4c18487153900c638489e5051203a44eb88630dda0fac08b8031123e0d6c1b2814101260254039821b02ae0e3a04ac91f0e12218c376814101261de434489e507d60a24448809506ca0d6c48f86ed0512017405d8156812b276c34189110ac2276414881670a1e0c7c1908139142a13ac02389850fa21eb44c6403181d2279414489d700ba27640508291045e025410d842d00620a7a04ac9d9014208bc4f289d7052201740748095112a00620b3c641147a07bc31b415793b202bc148822f085a206c320839f073a18dc08d80eb142e060204cc5a709820dba049c77b0ef21bb438488630d120fac4f085af130624b431d85670ad2276433d87b7015e183c34f86a7012601cc051838f133607ec343836f113a0eda049c7c9012500662bd89db0d0624442b0892507d622444f286ed10c61c24144805d04920fbc0a8850f063e10b400c8139142a16543e484eb008e261404c86ab02ad025637689d700ba02ec4c38641027a00c404a863681432dd4297871d13ae22b45c5830f116614f44ec86f7015e03a408b8d2913ca37cc72b83eb1c5612346b383ff1c12278462f88b1093216bc3d98c1105da284c2a68203070a05c403980a30142108c1c7899b0d761e5c09388751a2a322c3d58229112e272c5fe89c11a3a14641f9855d0f9e14840b341719ace12344eb80e9022e34a45ba852f115a2e2c18788b311621c7429e89e10932276462f87b305da15341c286f71822284c10189830b5e0fac376805d0286276c34189110ac201ac49287b70426121c15a87f709fa03442ed83a11089059e6b788f28287278424c8c5f13ae34a46f98e571c56359c1ff8e090d761e5c0938d151916225c4e589c11a3a34c44b28d6f1b1215ac0cf85210a3a3124250413d93ae0b8c1f784a504e6059c0b0816b027a0c4208bc9e5051202f44ec41018d32297a074c14301d204044ed86831222158449281170202050c4ed856112221a0c54a892501d225b408f802d1436160c3a6411793c227a418a8283127a00b43cc410b96ea275c37b8c5f0509040607481430db627a418a836114be0fbc3cb86990e1a057c0b885af02861b6c4f483610f2e297c34c831507de1c340af898101d225b44eb805d005a109c30381bb0a2215641918101021627645188a1b013a18ac4328753022d05c64f0896d062a0a0c49e802d0bb9057e076882481d3050c4f489d701d2276c34189110ac224940b882e3051210cc2b086831266057c281417193c2150a0afc7bd0dc1050e4f282890fc227a41f2802d01d204e64ed86831222158449284f50b52057a074c9e9062a0f8c4f4831514be0d341a489d705c60e8c1d489d9015e046c072807f08aa052c270817102e603a208fc46502161fec47c4117898625b402e83230216084c04e84e90cea114424084fe821711943cd8478820302ec2a440db92da1b6c303883d0f2a17ec30e86f0817b09b450140bb84ea163a04fc05d123e092203cc5c3128500ae011809f005612cc257813f14bd00ae04f802b00460fec428893b00f227842d789830592183c2038a5f0e1a1a6419640b393b62fec35f875a813f2794011802b051201e44f085af13060b24307809f0f1212dc4ec89e90dfa02cc1d38301005102ce4f381a702fa250a04fc079005627842d789830c1e0b244f28289004627a41fd8361062a12941af84070d321c3401482730dda0d64438876710c6126c4ec889313ce1b5c4a180bd0da2085c18080b709721fd43624079804601744f4886513b1008e0118079096612bc4f385a11256286a03cc07913c216bc0118851127600ac16489830c1e0d6423a89e680f327a404f807913d501ee216857b0b1d01e64f4802308da1a1402e89d913ce0e5c221817913b60a2403c807b1356224405782e305220274219842d044604e408f89cf120d01ee34289e913ce2764011846d072e276c03c8443005602cc1488599085a01ec1ed40b393ce25b4428893b08da1a1411f84ad017602942ac80b30b2d02ee4b6846d06361b743fd8116816704cc2f440a593ce222454d409f877627aa04ac05d02a2062a048c9e10b5e0242049c45d0425024630b8979100d021e01085a28107118438f402393d6008c1dd89e8804727ac01189d880c3) (q (ReplayFast.packedGroup 6 0x1bdc715811d00ba276c5fe82510d76094c5008863091a15bc0228d67138202bc1ff8e571822046468f8d3112ca35bc6c4856b017227844c189e9080e0d8416080a101be00a205cce0902561aec4eb89d90dee2e2c7158b7501c207b46f98c49191602e2095c5211be6067a06fc2c90d020342022cd2900322e2c5ba89d70a5e22b418788b3116218e41288a010e3a14f41768253091a15bc38489db0d762ff44f0849918be276437b8e2b12da20f43ca84970db618740b386ed1306304472b81191a3e34c44b289170aba05c405789db13d2047402282e70f2e098c06f891f025505c62908d711b1236746bd88cb1b063664183895881c327a44eb8045069e0b9c27186ef01c201ea0b3c83d0db61c2408e83fb080e040415f815f12be037c196415d9c560fec29081ab1be62a1a0abc11d115d046e42084c08233312423b4117916615e431c40b181da02c439e40e58a3a1482071c9d7045200e408c855f0c2a03940718a6a802f31d40f281c7002d03a61c284d90aba1f9414640cf902a395c33740b98502067a05bc9db0ac21a0c4ec89e904c601742ca82e7015e147c167829713ee29bc376898301ce28cc2008637124a262a05ac9830dda1e6c243886b0e7603443a8847480ff27a412e81ea80c31bb44c186e90b2e1dbc1fb87530ace18c201ec361062a0d1200cc9e901d2275c02e801900fe02d405b80ed019e02c45d08c250172046c5ba852f0e3a275c4568b8b061e22cc29e8c111426080c47b89d91a52049c645896f05da00f44318156807b02ec01e8d65092e275c05d8da5011e02242958b751be60e5c5fe8e570396018468a8a6f0a3d01866bd8da500c102d600c817902ba03a44eb801900fe045c05a85991916047c02e89d7022e02ec00c807f007a27620aec9db0d06158454a8891115e276c2b08683152a2244488896d0b9616841c940b9816203b436d8367098e276c0a1826f0a0209b418f832114de02e4347863311561cf20a1c6db107a050a08fcd650d7634a46d286db12da14bc38e8df3072e2ff428688b30a7a27645c5815d1af6256c47b896f05da047c4eb86f716ea14346b28497091a369449e879d1cae147c68a81ca823f047c28786f30481047e24b80611cad00f64eb89b5015e0a4401e8053149d02d61b3826f04da047c13789ad016a10b4280411f8a021b6c4b6850f063e0c8453786f3099e1f8c191859710a611ac2eb41178032164c41e807f0db625b44eb87950c3a047c00c807f13ae0174144839713b602ec4ec80af022e0a441ad83650546206a08fc5310626047c4b686db0219047e4ed838f01e1043602e80bb10c61e5437687090d4a1bcc34c850f11e228cc13982c5058216344b1810c81e316843cc407f803203a45ba852f13ae304460c807f1aca27645c58a130dee0c3c10180f101da033c0588c25023e218c0ab411f823e09bc2808a6f13e1047e08d848d16ea14bc4f08c1118320c3c45988f70e3a317c24c853f13ae1ecc1768d290a9a0e1437b849707fe38240938c8b139628044e0855d1b4a317c4f08b751be60e5c3f28bfd0ae60fcc68f887b1ade36246ce88150f7e384c71181711c3e383c6fe83831b3235ec6c140f196ea275c07489e1182200640bc8a131716276403f896d01e2025408f84971aca12346948b750a5e27846088c19061e22cc4eb86f7040623dc38e8c5f093214fc3d982ed0a9a0e140938c8b139628044e0855d0d76395c0b3411f93b61a0c2b0806b152a047c109417189160fb446982bc82cf36944eb86f71aca2784608849718be2dd46f983970fca2ff41f98d1f10f635bc6c48d9d102a38ac4ac4095898e02544ed40f193c2260c37685af0db625b441e87950fe2218c13d8313059203442b385ff07ee1d4c2d0809d02ad01fe4f089830dda1b6c14482e3086601fc04780ed0162276405e81570dfa0b5438685e30f761d1203fc07f051227844c186db12da01740b3850f01e21bcc050824082cf27841cb813b0d32029c25241578dda1b6c41e87090e921d140a089110f2e276a09dc2e3051210cc4c186ed0db625b442286a50ab20c8c4ec86fd05aa102c523870d0f76144c18d409593c2260c2d7805d06ce1d5c09d80a108e901fe1718289086627844c186ed0db625b402e883d0f2a1fc4384861d0b2e0e5c05289db058627e405d89d9110602744cb899d021e02541a1842d00fe076a0a1c0ed0162050c53b873c828729dc50c88aa827b20f436f413b93c20b2426f823903360f7a09cc77b0efa1de4376863707d6218c2d784df0c0215a430182170f6e2a743f68989026a203425f82bb06ea1a1c4f7411b954a276a050c9e10b5e120430b84fc80670d2c42286c9025e27b200cc9e501d2275c00c8033014204e44eb89e50512006405080f106ca247c01982e301d21bb4320863713b202bc11782d505ba03ac199819510ee083408d81e08273276c34189110ac2249454a856112221a0c14480f1123e0b8c376843313b20b5438681410ef228f40b388450da2224208dc3a5073503c618f83210672151a050c033003227944eb805d13b202bc1488895149d00ce0508d67091a2794144801913ae27644f88d290dfa345462f89e109322dd45c5852f01d2304460c830f1166284c37b820311ee1ecc44b89c10e3a14fc2a28c6908e60e146d281271916272c68e8d3112ca) (ReplayFast.packedGroup 6 0x278424c8c5f12b631a44c88c49094100064f4801913ae276400880010ba2005c1b389f1070e0fba00bc9d713b20004057801113d200642e8867713ca25b408e801713ae276400080af002227a400c85d10cee27940d8823d0db601740d68c8b036610f403d840714660bac058811e802f276c3418561115e24440978a95124a03c2000c01913ae00440d989d913d20004517801713b6131c52c89e4802f27a402b89870f41000600c8011035a02545c58b7513ae14bc456830f1166312435b86391916236462989d90dee38ac694801713b62fec34185610a2a25f412980451c120ffc02f8d67070a395c05a89d70032004400b805f10c627944ed85610d0606c40d98a3913b227a408e803f04c207642c5828f067a203c0dc80010d3216fc226812f124a1ce404f40b59a2a123454a8d1d09b234c460889651ade36242b580f518c2145c24185211be6067a04fca6102b21eb408281bd042d017e00c89d70022047400b89db13b2158434181b1036625b44578593025e172c02f89db0ac21a0c4b6812f13d200fc1308987067a1a640e0892502ca11d202fc83d122204c43c74045802227a44ec822f00ba0dfa00bcd29003200440d6809517162dd44eb852f115a0c3c4598c490d6e18e464588d9036206cc4ec8e2b13d2017435d80451a2a1c24246880b112e15bc02f8d671382218c00b8019002206cc0d88678802f38241ff86ed1cae005c37688630e12276411781ad00ba07344c181c9013e063c0a08689033604e200bcc610456128468e87cf1ade36242b585d100f6039c6f98689033e005c072409596ea275c6088a1280bf275c4ec8019002206cc0d880450e1227a402e896d107a1b6c04a87950c3a174403d859701ce043436a404593d200fc05c401193b227a400c89d7008a00441b389f104da0e1c1f7401196ea14bc5c589d7115a0c3c45988b10e3a14f400c863905da27644f0804500be34544058da50932317c37b8e2b1a52123444b856f002202d400883ff1c12275c00c89d913c2011402f848d16ea14bc5c588ad061e22cc458871d0a7a18e41768d15101634a444b856f015e369424c8c5f1c5627a435d80e113ae01144f486bb00220ffc00c89d913c2017c2468b750a5e2e2c456830f116622c438e853d0c720bb468a880b1a52225c2b780af1b4a126462f86f7092e30445098203023234746988965122e395c05d8d650386322c0958c49016e35c2070c9e51ace070c42589c1191635ec2478c111b0e312468e8a130ad61284698851d0f0e14846b781ab146e0c1c1c1830b05ea15cc7098e2308fe0fb415e895508be387c7078df31bf902d64ed8bfb0d061584488806b152a2494608810b1a3a34c44b2891701c2278408e80b502f2084a070cd671ade35ec6c48a371b0603842b588150706395c4a340bb891a34a468a8d1d1a6225947048e2b1be603a205bc4a101c9025607689568023275c00c89d913c2011402f848d16ea14bc5c588ad061e22cc458871d0a7a18e41768d15101634a444b856f1b4a126462f86f71c5600446458095003227640228011191627a418a89d713c2017c2468b750a5e2e2c456830f116622c438e853d0c720bb468a880b1a52225c2b78da50932317c35d8403091e37cc6248d1d1a62259448b80b71a52275c00c89d913c2011402f8d1513d22e2c5ba852f115a0c3c18a8403091e347469888b3116218e444b848d12ca245c6f981a702021c7429e82ed101615bc6d28e2b0db6057c24b855d0fca04ec24b8df31aca35bc6c48d9d102a1efc72b8a9f070636646bd8d82816f359c6b78d89146e15ac40a82db1cae057428e84a11822284a04ac9db17f61a0c2b0891110c22a5449289cb182234746988965122e02546b38d6f1af6362451b8d8301c231242b588150706145c18582f50a3a14842918e57086e37fc2938243002a08a204ac157005a01ac50d405f815e27a411e86fd04c6017c4f288e3016d011605d89d7008a27644f4809514c6279205dc9db0d06158454a80f513c1025602289e906ce050c04a409d9a2a2504244891680c327a40db8a7a808b278402286830ac2059c5c58b7513ae14bc456830f13b21bdc4f080bb1822284c1018e5700c2359c6948019116622c431c809d1a2a225c24689c10e3a14f4176880b0ade279402281191a3a34c44b28d6f1b1228dc2b582e31af603d46c1842313ae02bc4f08e2b023a038c6cc8307061625620b3ca9501e904ae72b8e2b1231046635d8c5f18d2278424c89911892128205dc0450ac21a0c4f0811913d20d8418a806113ca01144ec805d14be100c0bb816f02ea1e940a580ba82332a5407ac86301e900464f481b503da089c008877681eb01ac37689830f921fac24389f881c336640d582290a42005408c40bb93ae0b8c05d82730621027602285610d06278404e806b13061c2454a89350f9224c4109409d93ae01844f282ef13b227a4022801913c201741a783fb0dda260c07084e30dde1e5c131828902d2143c18f807b123e221446d818701ea03aa030c0450d06278400c811d12da1e5409589e10fe21e5443180450d0627a41fd806b0b26084c2e5809d08461a8c030850f04c60cf2095c9110e1220f436d83b50c3a1b2419640b9885a23ea022cd2916ea14bc5c589d7115a0c3c45988b10e3a14f400c863905da278424c8c5f13b2)))) (q (q (ReplayFast.packedGroup 6 0x5dc28785f907ed002e6d2849918be3044005853f1c12123435d8e5707fe34a424b896d0a5e30644b588b3116215142a680e10dda0b8c14484330ee61a941ac40e19aca0e141cb8bfd03e6256c0a08127023234744b88d6f1b1238ac6f9895c81331bb417182890866291a03fc96d0f2a20f430e89830fe2220c0b484cb09be16840a34043891a34a44f0849918be002c29f8bfd0f0a22cc45885450a9a1aec6b281f312b605040938166807b1b6c37680af12da00b418a803d034e05f40ba876b05d2130c43189b501c224f43ff846b0f3a0c042eb402b8dda00944b6801913c216bc4ed86830ac201ac0bc891104662a54109831b090e11942f48619035221ac20c886d10ba0da2012c9e5004a27641368a5913d500964ec89e505c600644f089eb051210cc00086ed0b5e01fc1c68079123a0d8c3bf877b08a205dc34f8143022a009404c802b099613240c9402b803227844f5800106c61dec376838d123a16bc0bb869f028611443bf898301e2026401580e3029a15042af84df01a2051c3ee850f106e12543928458804b27842d789eb00fe00044f2828905c610cc07a86ed071a01e41b1877f08a21dec48e81770d3e050c08a8d67004a2ff43c2824d116622c435d8c11171627144ad8141023234540938d1d12e235bc6c48a370f02010c114848d1a52126462f800b0a7e15142a683850aba38ac6d288151af60c2c6c18d9907060c1472b411593c2260c01688d702fa141c24085dc81eb1bb4131851f069e1754384876a80ff279417189eb051200044ed802500f31c3438482d4804b1bb4219838d123a158434189e10b5e0d8c3bd845102ee1a7c0a1844c8033276403c83c501ea27ac00c826d0c8a09bc537855080330f144f080f513d6000424b80791b4a126462f80251aca01fc608800b0a7e042c68a86d916ea14bc60c8019116622c42a28d7b17161ecc7158e571229042e37689eb000202bc4c182e704c600fc28f82cf0f3a29bc073892d0ed61db42b38a550c1a29fc08180f713b61584269407f80f203d41e289eb000200946b286ed0dee369418a810b078a01fc28f410b8db204545ba81791a2a27844f5802d1a520f14000849718be194c32d86570e9a322c6088b8b0b66235460c830f116617d4458896f02321be450d880b071e172430283850d762ff42ae810b0a320fcc72b8d1d0f9e14846b785250d2a36246cf830707060bcc17a8e2b153d04560bf89e10b5e260c30782c902ee11d436d870d021a1ac4436885d1236235c08a890d109e0ed20bfc17f10e227dc204417f8e6e0e320bac8bd0321009637689e10b5e27ac0578983078a0b8c14489b5105e10cc1748773106a291c0ef877f02ee17e41c0863f004903d64f589e10932317c03c83c513ca0b8c43980f51822002c29f80570dda35ec6b380af1b4a16bc37e8289136a3454417843305d21dcc0ef81770cb6322c5c583d511aa306418788b31162395c71586ed078a015c1718289086602bc417877308a21dec3c0877f0b5e18fc32d869f191625bc0a18175008608a448a417793c2260c164843082eb276c2b0844c8287259c4b4836c81eb03d44f5410d93c2260c164860f005103d603c83c513ca0b8c43980af13c2260c2d78289136a19dc000882f08660ba41b181df11ae114428383e1090218fc01480258abe278422885af0e2e11344b3802481cb025c44c407f84c627da03cc3c5104627ac4ce881f1056265c418807913b209b41b38a5913ca24f403f80ec80f327844f58001130616bc37689d901ea0d8c1c681d50ef605bc01580790a1e0fdc2b381690902050c534407993c227ac00086ed13b200ac704848d1a52126462f8c11001614fc2e987971a2a0d8c5c588d518320c3c45988b10a8a15343bf8781008608a410286f713060ffc71585af07de04c41398df304120c9464588970ade01e43768983128a25b436d87f10dd21b0c352851280f3359c08c8c490aba314c4e58d1d12e203945ba86850da601e44a189670ace009207ac9e113b61a0c2b08a9501e9039672b8d671ade31246c4810d01ca067a015c6ed0ba60c544d7840314be0b041a4834d0dda27844c185af06c60e3412788d7004a0f842838231047202343a540018056000208ac9e10b5e04520b9cd1d12e235ba0b8c8431285049e4e58251024e322a0b7c8eb117600920b4c8630e1228a20b3cd1d01d325c407440ab80b609c405541658efe24943b9415f93b6106431640538362014a0aec975029902d66bd80b482b31bb443182a70e12174a0abc1030999050e24989e08283278462f849914e104ee1d58236813f275c20b809e82731db4551877082631a641a140798d7201e2020c055008104ae2068742823f161411a40578046015a08dc6e30ef20992022c93f114e0112007c321001d046668a8d29091a0be2086c9d90dee2e2c50982ac820b34744b840f1932e046a076c9e70db625b445580170d4a289a071c6a7076d00de136803681c3279c4b6885b0b2e111205dc2130b9608d205cc8170e06245a05bcba10a762e7a05ac25300be0e143d140b186b222fc10b405f9a52280402f409f8a7610d204dcd1f1a6206ba04acc77013631d203dc9e90f2e1cc4391814080bf12344e0405d82d203aa02bc00113d501164b686830ac222bc09780f080331f34286401787de22ac28788ec8023) (q (ReplayFast.packedGroup 6 0x27641178869126e22ac4d9833f07de0c7c17e84b90076086c409812f02d6146a0bfc9dd045e016c376814c80df105c30585df00dd05e64f489e513be05d61dd89e104da0a244eb89dd06ce015c3c18017063e276401b82fb126e016c25c88430d0a05ec2d780250472089c276417393ae11841e7409f8b36276a012c9d913c216bc12f80250faa027c10b416f8a4a29920b3c32f0f4903b627780ec81d335ec07441659416250a0aec69d10020572069c8ef0d5901c64ec89e900ae1e0c1b3831f007622ac43c841d07b900de01b89e8800738ac19f8df300e2000a04ec3ff1c12345424481af013a03a406787e5092e034c023415d85b6011a069cd6701a503664f180c90cf902ce5fd8b7313ae02cc06c41578e1a1c24165412785ee049a071c69f01c5053619582488287092c06f412785b20b5a090c2fb09720e2a082c0c7119903966fe810501ca036c15e83ff024d011e70480468137026c6b7411f8db6244442f410b9b06264408540ff81fe0c72072c3ff01e903660c4851681af098c13b40d5810e002a069cd6f102a360c07240ad829a1432055c4a102420ab2046c89b0c4101a60698142808f233c1ff811e805f024c09c400180022764017863d072e276a017c9e90002278c1de808d13b202b434681b7044e0d541358367040217b40308377070e02ac02380d701aa036415282a90e6a0c5c034802e811b02344f3409381ee055a046c9d913ca27a4000863d13c602b41de868d0dda089c1aa81b7149e218c1e689e11306024c4ed85610402083c384894512220594046800113c6276411380ad13d20d541de868d036e01ca046c15d02ce247c00089e313b2089c05683bd079a278434681b704020d542bd80e7002e0c7c216863b142a086c02a80d504260fd404685b082cf1dac4c4863682bb2444105874d08260ff20acc1051c45047e2b9811e829b1bfc546414b817a0aaa088cd6f0279000e07487e50ae6036c15e80bd08fe388c46788150d3a06840018110828702f415e413d81d2360c3f280ed0ae620544a4412f896e253a000c00113cd04ae08c80cf8aae1a743f280ce823f036c711811f0579049e3e580bc823f11fc05e41159a5212342a641119b1e364411d82b705620672085cd1502e5041617a8e1481eb1efc2ba40ed9b12367a074cd870ac503966c38d9e81c31c7429f40df8e3a14f206dce570a51034e72b852c817b395c18640bb85d60ee440f82d0816b0cdc19c827f071502be28788d08143022407240619476018204cc8b903a5020648f834080f7020414340738eee27a200cc01913b9015e28089e880a701cc1c7400d817e0032027c4b3023d011e138804e808b1c6c4f4403f807e1452021c45313cd00fe2868860807b06dc0da867880571d8c05d402593c2260c06f4001800227a200ec3850ab900660a587a480173454082400180020eec4f5400193b227ac00580af045e00fc4b680430d761b6c2cc8c8b00020814537831500ae10b4148808b13fa31241ff850f0de60e5c5fe80251aca087472b8e09008e00741b382fb003200ac32288ab01b50076376848d072e2ff43c2824b0a1a1adc4b788d918a60ffc6f986bb092e25b4694838d0a9a304448f81f3115638ac312808713aa345468e80db003900963c2824b0a1a1adc4b788d918a6359472b8df3062a382424b870d04da13cc68a8e2b008e202c1b18c110efe07cc1918087027a347400ecda501d10006005804300020094102803f015e1bb402980e705260ba4204801d10c61e843b54025808a010c0058599191600fc36d82050d7625b411780af0e1a09b41ff800102f21bb4029803d00f615ec1498e09043a022c4fe8c49010a14bc1258025072e00fa012cbfd049a314c35b896f004a04c424a855b0ba628ac3ec8440804b011c6f986a50d86345429b852f049614f41ea8d65092e00946088e2b0ffe07cc09e8e57010e369405a404790e210cc0698110808b26f4021c03f02f2276c2b08683152a22444888044807f002c4f2804300ae00fc03d89ea807f2794057800b13b61a0c2b08a95007e04742dd889113d616841ec829d05220a2433b8275103500fe4f5803f13b624442b086830086015c4f282e3015e002c1488289017a01e421986ed0ba61dcc3b581650ef6247404c831f064210b450a8a4f0e9e011c0788027099a068c1b88a4512ce23ac0ae409993ca276c48885610d0628f442287270e4a1134097835280f70814171822f05220a2421680bd00f210cc376876b0ba601ea01fc9eb13ca010c02b803f00160a4421681590df9010e4f589e5008501fe0af87a480f7039c47885d10b0215ea021c28900160a4433c89d28017002c1dd89ea804b1c2c1c083590255002e4ec8025001609bc1b3826d13c227ac05782fb00b6260c0508019095603b4015c26d003a29bc3d0401984de0bc419089b0801727ac4ec80af004a00644f086ed0002395c01586db007a382403f810b1a2a002c6d28c1107fe125c38686771c5637cc1cb824d0085002e00587ff08d6026449e85d70f3a0c04523400b93c20094000802b007a006436d807f0216345400589e100560094000803d1be60384376807b10c6042a070cd151c5624441268c111c12395c1ff84971b4a010c171828900f2243437689e1130616bc1718289136a10cc41a827f05d21dcc098891d02de) (ReplayFast.packedGroup 6 0x275c34d89e713ba040420181a712860c04086407b8b421d34376817713ba1d8c37c807b00461b4435883630936077c48d885d0fce075c51f406f93be279c36c89d6804b01c44ef89e713d2000c09789dd04da0a241e089d702f6276417d888d0d0a0d9c3c1805b07de005c18f84b902420094418823900de024410b412f93ae1b644ef412d825a182c10b411193ce16d410b86d703a101c603889d8819b279c4b681108197033406585708223279c3ca86db0e8e1b72041c0e9030101c61e589dc8077172c2e6821280430ae424a8a550d61001e18089928007000c1dd89e88007277c038803b000e1c2c38388910e12369438689d713ba27a46088e2b02fa008c29780ad1166037c4f386850db20a2468a8c490d6e1514088813d0a1e000c2af88ef09ea13ac4c283f702aa159439580f8800727a44eb89df13ce1b64144811102f214bc4ee8c11015a22cc62486b70076001c550870d00e238ac0be80231c1204bc18f83211a52123468a852f13ba304405688b301be1adc2a2854d18a61c246d28aa10e0e1c344f383ff0dda275c34286d9051237cc20b808313ae105c05b831f064234a42468d1516e614bc4ee8c11015a22cc06f86b70a8a153462987091b4a1c344f386d9051237cc24c89d9171601e425c849110b20b8405a81571af622ac17f83dd0db6359c1c2800302320f4c01f802110ce2ff2041cc6118d2276403c84b910b20b8416c80b50a66055c6bd84c1067e22ac454876d05fe0f7448d86db1ace0e14001811907a6078c21d842b01061392097c12f0d7204c209ec6ed0c820e440738d7b071a18dc299854f1066276447f8c8b05320a6c2fe8d671b1e1d72098cc610321000e71589dd019e000c26881450f4904be37682170182046c00b87df14a5044629789dd182202b44598c490d6e314c4ef80710076001c385870711221c344eb89e902fa008c70486ed13ce1a1436c82891a5234544f08c5f014a050435c8897025e12346948d1516e614bc05688b301be1adc2a2854d0ade314c634898309321c246d2870d13ce0ffc3768e2b13ae1b641448df306420c7c06080b7082e27645c580790972124442c80b51af60ab4455899107ba347400586db0172359c088412f8722039c1a5838d125a14cc4ec856911fe1be42f581748183165c10b8327002d001e01d8d29091a345429789dd182202b445980df0182053c2a2854d18c227a44eb89df13ce1b64144815d02f201c4715817d004638241ff86ed1be631246298c69016202542af88ef07a6225c2b78007007612346948d150a5e277460880ad1166037c060814f0a8a15346308c4918a631a44ef807113d2275c4f386d9051238ac0be815d016202541e988970ade23bc2af808f1c120ffc37686851be6143c190831f09ea17042758d67130a04646bd832707ee0cac2b281311b4a210c09789d9043615dc25c89a5042104c606782290f262762003c3e3101e0e446bd83ab008613d4424839f110e1c7c2d086bb047e21542c28d6717fa04640f980e9094226440058d6f027a360c6d280d110c603c43e981d5123a23c41a4800681632dcc29780ad1892314c6348d29091a345445980df0a8a15344eb80231be6279c0588089016e264c3bf816910a2216442b884d0d620d8c6d28d67103a247448d8b8b070a322c21d849112de1d9415688971a3a35ec0c940b1989234a42468d150a5e02b445980df0a8a15344eb802313ce06441ac80b1042e063448f86d70a1e04c424d41938a3a02720c8c03916e614bc0568c4918a631a4694848d1a2a22cc06f85450a9a275c342809708ce06243e38b8b09220f4c1568897132215bc68e800b017203a40c78d671ade263c6d28843096e25142bb880711221cca0c7c9d7047e25b436d892b08d1063670489e706b2165c058821708ea237448d811b100623b46bd8d67121a0e1421d818c8183277c01d807113d227746088e2b0142359c4c185af02ba275c0be80230a5e02b445980df13ce1b641448685091a34a468a8c490d721adc2a2854d070a0304364895301a503061ac86b106c6247448d887110ba27640c7899310ae0c0444686a1018a0304139857b137e003c407897a831f312424c8e091af606364f383ff1be62dcc4eb816906b202c410b80391b4a247448d86d7023620240678b8b09360464486891107a60f245fe803e82bb275c4ef89dd00e200ec4f48c111c5605f4011852f015a22cc06f89e70db20a246f9848d1a5234544f088b10a8a15340508d67070a00c2068cdf302ba279a018c9e1130616bc34280d10d9200c406940d193c238241ff8c490d72314c0a0811901d205a41ac8da506c61f94023881501da35bc00589cb191629d41808993007235ec06740a593c2260c068825701a502864f389d70d0a214411f896d0c4e118c4c98213014a1564050859682fb279c34289dd0db20a2418a81a7005a287c1b0854307ca1f840be840707c623b412a89e1038a09cc014832f13b2085c4a183010f4a07c425c8319031a14440af418b93ba14bc60880ad1892314a0bac4610a0901c64f183bf13ba24dc4ec403b93ae00ec42889e90776279c13686db02ea27740384187872e276a0bac9e713be275c4f481750db101be03789d683031f946b7804701da20520bcc39d074a0e2201dc9e913ba0d9c0bc826d13ca0a241dd89df13ae))) (q (q (ReplayFast.packedGroup 6 0x944f4831511de13d44b389d7011e03346b389dd00462dcc2978c11015a22cc06f8e2b133a265c36c8095078234544188823051210e44c280350006277c00389e70abe143c4f4831511de13d44eb86d9051210e44c289dd06ce00ec2b38030807727840bf89d8806b34a41b1848d07ee1bb4069877d02a20c9c4f08c61029e0f244ec87931716151411484910b8e35ec2a681f718d231241c28119055a155c08580d080631bb446f402593ce275c4ef86d905123694003855f1be60254038868500060f0468a852f13ba304405688b301be00945b9852f13ba304405688b301be279c4eb89df0db20a246d280070abe1af46f9808f00060f0468a850f13d20c5470488ef09ea17044b489670872359c4c2803113ae277c00189e713d21b6418f8321078209b409089d8806334a424683f70dda237406981471c560544472832713c2053c612891b0a8a0f246bd854d070a27645c58793092208a4036812a804b38ac477839106963124424804309ea1adc01688870b421514011871f0ec608fc35d80571ace34a4246803b0b9a15345fe866b0cbe0e140f98c8b0d9201b41158c61112e35ec68e84a1032500864a289d710861a14233857711221f2422d83fc801f27842d786170902276402d84fc800f277c00183c100e227a401289e713ae1b64144833100621bb42468d2907fe38246f98d150a5e27746088023015a22cc06f8079121635ec62486b70a8a153403e89d713be01c43428007006227a401280030782279c36c82890662277401180790042190440789d90dda09cc03d8467100e1f540998135021210fc3f6851110e2003c2bd84b9011600d203ec0e7071a208c2a788331b4a322c14c829b12de359c6c78119070a38ac067407b84e61c344ee822f06b2250c358836314ce247c47883010cea12e400781490b02144403f407993ae277c01289e900060f044f386d905120cc403889dd004600c403d802513be000c1e0807113d2279c4eb86d905120cc4018800713b22774190831f097201e401186ed0a660e3448f801716e614bc60880ad116606245c584910b8e23dc7158089100e04d408487ed130604c203dc16913ce275c4ef86d900060f0403889e9004a0a241988031000e276403c82d505c20c8418f84b90716277401186ed0a660e3448f8685002e22ac1d3822f02f2250c10b870701de021423089bb0e3e10b450b811280f3277c00183c100e227a401289e713ae1b6414483310062001c4ec8321063e12e4287852f13ba304405688b301be008c2468d290d0a3454386857b1c5631244dd86b7010a1514058861b0a9a31842d786b90bee03e40c6892d030a186407781df1236190a037c50f01cd001e4f389d713be1b644f4828900e212dc4ec8003006200941e083310a5e27746088023015a01bc00180710cda322c68a852f13ba304405688b301be0f5401289d713b208bc4ef89e90782279c36c82890662008c34d84b70306199c04f8da5096612bc33180310dda05e405a8a0709a201e401289d700e227644ee822f13be279c34289e90006199c04f869b07821b641448331004612dc01886ed016a281c23783210a5e304405688b30cae198c386857b1c5631244dd807d0d6e021410a80b101f2001463085f10be61144308800706c501e63eb83a7059a22ac17f82e91af60b841b5808102a238ac09f80511ace1be43ae86b9128501be6bd806f13ce275c25784b30b4227643368c8b096e3694331869b0d0a1c3403c88570f22135418082e901f20d8c0ef837080f31c3429788b318921adc2468d291a2a037c1ea854d13ce275c4c9803900f2345429788b301be0f544eb818f0d72359c715875c80f338ac0c6406f8fae039c174403193b201c44f389d713be1b641448003078227a4136887f004a05e434289dd10d208bc1b3813b006226cc455806f00260c7c373406f93ae0bec44682fd13e620c43978671025900c61b38016804b01ec01289e100e2275c4ef809113ce277401189d90d0a27a4376806f051216bc00183c1013a1d34018870d00f21be442c821d08c2182407784e7083a21e4216881b01ce0d2c159838d0fb2046a018c9d7004a277c048807113ce27844ee8023091a34a468a8c5f0a5e12640708c11015a22cc45885450a9a01bc1448e2b1be6000c1e080a11ace0e14018409d804a12346948d1518be14bc4ef89e1093203844f3809113ba304405688b3116215142a6807b00e2275c01189d913060ffc704806f051238ac2d78df300060f04329866b0c1e322c0b4896f1b4a225c2b780bb0e1a01e43838859021a36944f089d713ce27745b9852f182202b434286ed130638ac62f8df31a2a030405b841701de35ec21a8b8b08c203ec24885cb184a256c5fe83f31396347404e410d87220a8414d8d671b1e04646bd80ce817700942468d291a2a317c29789df13c2126407089e70122277460880ad116622c42a2854d00e2000c3358c8b12de225c2b789d7004601bc1448e2b1be60f040508d67006102464ef807113ce000c1e089d70d0a27a44ee810113c2069c4ec840704e60d8452f806f05121f8418a83e30d720cbc016802912861e940888871017612e418c851102c2057a03dc02500e2277c4f085af13ce000c4eb8657095e12cc333807b13be01c44f085af0006195c1e0806f051227a418a8a310c1e) (ReplayFast.packedGroup 6 0x304405688b301be34540d68c8b07aa153462486b70c72225c2b78c53036206cc37685d100320e3417488630a6620cc0048da5018a0b847158a1d085a0e6414c839d1ace049408c849101aa00ea00cc9dd123e039c040831f085a285402a8838802b277400889eb000606c40d980728023275c4ef80110db2279a008c9e913d60eec4f0800f091a34544ef84990a5e317c07089dd182202b445987c10a8a000c4f58117101634a444b856f006a279c6f983ff1c5600647048011002a006c35d823b13b6005c1cb8da51ace04646bd80ce802300644f58e2b0512004470489e707fe37cc007848d1a2a277c4f084990a5e317c07089dd182202b445987c10a8a000c4f58117101634a444b856f05121c246d2801f0e0e1c2438689eb13c2275c4ef80350d0a000c128841b00d6276437c876305aa1184480401f9a3a002c05c803b092e35ec067401193ae00d44ef89dd00461a144f38df313c2260c007848d1a2a12642978c5f01c2304405688b30f82151400189eb022e202c69488970ade04740508d67023200442478037001600ec6d2886301e205a41b185cf0d92259c071401193c2260c00880d30ace143c39b892c8023003c37689d7003e003c0018b730a5e27ac4ef89e10932045c6b381191306123468a8c5f01c222cc3e08545101634a444b856f006a275c04b8617090206245c585b109220044005803b1b4a12dc010401f86b21dc44ec891f1156011a00cc00313be003c01a89eb1c56279c1ff89dd1be627842468d15093214bc62f80e1182202b445987c10a8a045c4058d29112e15bc0168101034e101c47680a11ace0464074804913d627744eb89df006a1a144f38361062a27841448003023a00644ee8101011e157c26f803313b2066c0b383988033003c01a89df13c227ac4ee89d70d0a279c0d380a11ace000c2038b730a5e3044056848f001635bc08e8037189200f464582730932045c08c802d020223b452f83611c5637cc2468d1518be038445987c10a8a202c69488970ade0a2401389d90312250c0148da5060212e45c5801f0032288c1634049802e36945c5803d091e1f946458c49001602cc6b7851d01da148440a816f01ea37f40ac8068808f009c0b2404592da037201fc02d062a203c27a40358006278c4f581ad13ba00d44f081b5036e28ec37689830ace27a42bd867913ce034c0378636806b003c2468d29191a345429789e3000627ac624814307aa15344ef81ad049622c44b788970ade06d40db8a3b023a275c4f38df313d238ac01a8497023e094468e800b017203a4024870d0e1236943f28d7b014e1a741f78815062a011a01acdf313ce00d4715800f0e12369464689df0006278c4f581ad0a5e312412588b112de359c08c848d1a5234540a183d50a9a225c2b78a3b13ba062c02240359ace00d400789df0006278c4f589e913ae279c36c81b5036e28ec4ec82890af6153c06383a7132600fc4a1404993d2047c42886d913260a242bd854f009225b44f08225093a136c49080a71155012601f804c808b272c0d3800b007500fe33d891f115500d6007848d1a52323468a852f13c6000c4f58c4902860f542a689df035a092c458896f112e15bc4eb89e70db204646f989e10932317c0da81b7147604740448097006e00e40c4869313b62ff4128800b1ade00fc0228521006a1472022c0e901da0b6c4f489e31c5614944008047051215ec0638315008a0fbc093847d06920d340468356803f03b440a80e905b605bc00f403f801e12346948c8d1a2a2dcc29789e3000627ac624814307aa15344ef81ad049622c44b788970ade279c08c80e91be603b416d8e2b13c2126462f81b5036e28ec5c482c713ba149433c8801008d00de2338758806b27746088056800b02cc00280aa8063048c01f40278e1205c2007c00f13be061c4f58027077627a2013c00f13be009c11f89d70d0a11b44288003023a279c36c89e902f603bc4b6815a804f27a44f5800f13c60ef44ee8367000606dc0da826b13ae21440658571067e07f4087400f801e27a200fc0e513cd003e4f583bb003e278c00789e7002e09b44f589e513ba0d9c3c183ef063e04844ec401793ae276c20d89df0d0a210c01881730e3d003e4f5800f0776000c4ee803713b1003e4f583bb04da27ac4ee836700060fbc19f831f13b2016c01389dd13b2016c4ef8367002e000c455801f13c6279c4eb84b71086260c0e4800f006a085c384860a804f27842c5802702d621e200fc9eb00da000c0da81b704d606b451d89dd084201844ec89dd00b20d9c12283170c52030c00f815300960122036c00313d606d40db826b147627741b3806d085a01644ec82270c5226cc0b5833e80db27ac00189dd147606d40db826b0f4101a606d847f00d20ee40a540578d7604da01dcd67010500de01b838700ad000e00189ea806324443688456804b118418e400793c61a6c29c4003800601c4012899d132e275c4f389df0db2001c2af86850782277401883e3130a00ec011806d00f2000c1e0803113d227741b3826d07dd01e6384886305120d8c40783710086113442483fd0cbe1c42036c9dd004627842d785cf014a194c388403b8db20f0434289e90a8627842d782890fc21b2201ac9dd13c216bc4c184df0b9e291411c89b313b100c64ef89e7000e157c28780710006)) (q (ReplayFast.packedGroup 6 0x27a2002c9eb000a00244ee89e310c61bb4005838d000e000c48f8796800f0014003400b8006275c1fd8022800f278c00389e6801300244f5800306ba2772004c9eb13d20eec4ed8009098e2792003c9db13ae027c2c180068013000c4f589e904ba27744cc89d900120c7c005400993d2000c12e8294800f276c004800680170a2412d400180022772003c01307f9000600089ea800b27a41e189eb0006001401b801913b1001601589e713be27a44eb86ed000e27844c184b100161a4c37a80050a1e0c5418f832101a627744ec80c9044e00344f4800513b2001c4f089e7062a27744c1850f01a600ac4eb89df00661ae40118168801b003400786b900d6008c016400f93ba27a4190831f062a143c4c189d714861a3402a811d00361d842cb891f029900364ee898301a6277c4eb86930962218c044800d123a246c0078a43096e01ac2d780230e2a013c1b180210afa112448788a51411003e4eb841513d2000c13380550baa0dec2d58634801b218c376892d139a1a22002c003054e27644ef89d7001600ac00389e1096212642978c49049622c462f88630dda279c0078d670286000c48f800500060fec4ee40059c1224b44ee8c1102a215a42b38227004e1f4c38a80eb0c5e008c34483d3191a00e400b876500be007400f80290a3a0014113801502c606d42704005800a2e2a005c9df000e27844c1802b13ce27a44eb89db0016143c18a80d313ba276401986b9004605a2005c9e913b6000c131878d0005001e4f4800704c6000a003c00b13be27a400386f5005e0c8418f83150a1e00ac4f389d70d2e27744ec80d90046003448f88ab004200444c184b101a61ae4035802c8023277c01b81ad005e143c4f483210006001c37a800b13ba087c4eb802b0d2e276418f80d9001a247c4f388ab01920c5401180210baa12ec43186ed05be0a2409382d705fe0094032806300ce015407e87a5085a07740a8821d130a1e7c195801111de1ea404c401f93ce0ffc6f989e901da007a016c2170e2a013c3664025835a27a400186e5068e0e74544402193ae1a4c43186ed082a03cc04984cd0b061dcc07d80250e2900364ef89e9005e0c544eb80230056001c4f3821f006e1bd4349850f035a218c376813900ea1dac3898891001a275c34984150076040c2c184f8801b00342e587d300a20a244138207131a073c4c284eb03dd007e16d85731af6007c6c183c710020082006c50f10c61bb44ef89d708c200c42dd812901f1002e4ee800313d20d3c2ea89d7005600bc18a88630dda277c00580230719002e01789e913ba0c8418f83e8800f27a4001826313ae06b401589db000e27a4001834f005e0c8418f83150a1e218c37689e7006e277c2ea888f006a277401689d91186002c011842d051e01d42e9821d001a1c4c3e980851122156407c828b02520e52016c9e906420c7c0d688630dda00dc001802d010a2764064800b085a0a3c4dd403b90c61bb44eb8689005a118438a403193d2275c018844708f602ba01ac9d7006a2772017c9e90006098c01d89dd13ae06b4015803713be00f437a86930c821bb44f38a3301ce188c1f1802f007e222444380410f92084c2a58461020e12f4144880e80831bb44eb807501461c8201fc8630dda277c4eb897711ca23bc4c68129042e1ebc233803e805f2494017403f901e10fa01dc03d035a00dc320802b10c61bb44f389df13d2000c4eb834f007623c438689dd0ed60d0c10f8361004618dc02e81fe807b27a400189db04c600ee3c68002805700dc00189e901ae29d2007c03b13d6277c01e89e7008200fc00789d708da27642ce89e10d2625b401b89e90dea0884238811d0f2a218c2c988910cfa00ac061842d14660f8c42287c5075d01064f48263000500fe4f4800313b60d3c01e879501520cfa01ec03713d2000c4ec86fd13d500ee1e189e8806f275c4ef86d913cd00d6107868502d9003e4eb883f001d00ce4f48321063e278c1de80030016290a018c4b708c21eb420f402d92061db407b80fe8057278c0db80bf03f1003e25a800e800b30445b98bfb03e600144ee40299a52026a010c8cf004202f2013c52f015a2772010ce230f15007e71580da803700dc4ef4007896e001a00cc3bf0209004e03b8052801b004c006401785da0452007c00f13ad00564f189e9077a179c24f40118e2a00aa007c40f0bc9002e06180408013275c349841b108605ca001c00313d60eec4f4400393d238ac007848d1a52000c00889eb035a322c68a852f1892050c1ea854d001202544ee8c11015a045c44b856f13ae277c01a811d13ce37cc36c855f11de01141448d67007e0464011801b0a1e0054357800b0076369400b81b1036617443768863071a00644ec401b93ce157c47786d9051200fc08e80451be61bb404a880f0086170c42484f50d5e1684005821b0076162c6d2827301ce1f4a00ac98301a500264eb89df00121b644f3400993d230445b9800917f607cc4ed89d7001e00d44f5848d1a5214bc4ee80ad1166037c68a8003002206b464583d50a9a312435b8639112e15bc62981b10366277c1dd89e71be60e5c00b8d671c56369408c80730076002c2ec808713b22e2c00d8030801327a400889dd13ae003c01a89eb05120eec0018a39002a277c01189d9045e2e2c6f989e70d7612346948b730a5e) (ReplayFast.packedGroup 0 0x4ef800113d6279c4eb86d913d2000c00286fd13b100164f580050776))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404800080a000000040004000000000000010084000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404800080a000000040004000000000000010084000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404800080a000000040004000000000000010084000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 86, 91, 100, 158, 174, 205, 207, 215, 231, 234, 242] 0x404800080a000000040004000000000000010084000000010040000000000 hsat ?_ (by rfl)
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x112a23)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2744680d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1b235c6a8d3)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1422644a889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xced96242)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x72064)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b846))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2844e895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da344668cb)) (.fork (leaf 0x1d21a432849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1822844e891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224446889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x20230440841)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xd5da4346)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x15222414809)) (.fork (leaf 0x1622a453889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3a4738e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc758723e)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b634c6589b)) (.fork (leaf 0x11e23445883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394568a5)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4b81f) (leaf 0x146685508))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12789e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb2d5e2ba)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee3646b897)) (.fork (leaf 0x102175) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13e2744d88b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3582f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca38c52865)) (.fork (leaf 0x16a2744a815) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f2fc)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63746d89b)) (.fork (leaf 0x18624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ea3545a895)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768d1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1438d6))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xdf5b736c)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3346584d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023846f8d9)) (.fork (leaf 0x16625449883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbbd702de)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b875) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2c45788f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca13424845) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c53867)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xcad8e240)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19a2444688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1722dc5a8b3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe45c124e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f89d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x1378be))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb0d5a2b2)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be3646b897)) (.fork (leaf 0x1ea1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda19416825)) (.fork (leaf 0x15a2ac5288d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd0d9a244)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744c895) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11e80c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x20220430841) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da3345688d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23bc738af)) (.fork (leaf 0x13a2544681d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x12681c)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19a32c6288d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x5)) (.fork (leaf 0x16629451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1a228448889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee19c2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc5388f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4d893) (leaf 0x141852))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd7da8248)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c436869) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x120810)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15623c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1c22844f821) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3546685d)) (.fork (leaf 0x12223c46889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb4d62234)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd45a1246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e234466851)) (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x115195) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11f80e)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be36c6585b)) (.fork (leaf 0x19224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14227c4e89b)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xe05b9370)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a3144684d)) (.fork (leaf 0xda1ac3284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x5b036)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846c8a1)) (.fork (leaf 0x1a625c49883) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235c4c859)) (.fork (leaf 0x102a03) (leaf 0x10c611266))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x130830))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee15c1b817)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13225c4a889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x121892)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15a2744888d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da394668c5)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe5dc4250)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19231c62889)) (.fork (leaf 0xd219c32849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x14227c4e899) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1be36c6b8d3)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1cc32855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc5588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de39c53867)) (.fork (leaf 0x1b22644a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x122814)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1942682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7506a)) (.fork (leaf 0x16a2b452825) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239471865)) (.fork (leaf 0x1aa2744a893) (leaf 0x128649276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1f23646a899)) (.fork (leaf 0x2022043c841) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744681d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdd5b324a)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a23346584d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc778df)) (.fork (leaf 0x14227448821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a224446889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb7d68236)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1cc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62744d81b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x124818)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc7d8830e)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f636c6989b)) (.fork (leaf 0x15623445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2dc578a7)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4781f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe24e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434867) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11018f) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11a804)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x123816)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc4581300)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13224444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1be35c4f897)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdfdb836e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da344668c5)) (.fork (leaf 0xe21b43582d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5602c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023846f8a1)) (.fork (leaf 0x13625c49883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbcd722e2)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43a869) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2c45782f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12589a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe15c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c718c7)) (.fork (leaf 0x111197) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcbd9031e)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19a2744688b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x128820)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb1d5c2b6)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b44682d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd1d9c244)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea39471865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x14622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xdedb624c)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7)) (.fork (leaf 0x1c629c51883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1141df)) (.fork (leaf 0x340580a012223846010) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2c45788f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd8daa248)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635c69853)) (.fork (leaf 0xea1cc29833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc9d8c240)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1962ac45883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17a2ec568ab)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe3dc024e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1c22844e899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16224447889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb5d64234)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762744d88b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd55a3246)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e2644b893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc658523e)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f636c5d89b)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe0dba372)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1da1b435865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x6704e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c440871)) (.fork (leaf 0x15e29c4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722644b889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xcdd94242)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44888d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1101f7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe65c5388)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1131c7)) (.fork (leaf 0xf21a433865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2b44680d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ba36c6a8d3)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1722644a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x73066)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d2394718c5)) (.fork (leaf 0x16a2744a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235464859)) (.fork (leaf 0x2022043f841) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xdcdb2362)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21a432829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844e891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11b806)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba15426845)) (.fork (leaf 0x1622bc5588f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0x1762744d81b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10615d) (leaf 0xd65a5348)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x19222424809)) (.fork (leaf 0x1722a453889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc758730c)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b634c6585b)) (.fork (leaf 0x13623445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3945a8a5)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x144858))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe25bd24e)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x10f1fb)) (.fork (leaf 0x1c22844f891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb355f2bc)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc39857) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x140850))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc3d802fe)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63746d85b)) (.fork (leaf 0x18628c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17e2dc4f897)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xdfdb824c)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1a625449883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbc5712e0)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e43b859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc4782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a472869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12581a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235462895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x10d197) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcb58f240)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15a2744688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2ec5a8b3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xe45c1380)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433849) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb155b2b4)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1d432855) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x15a29416825)) (.fork (leaf 0x17a2b45588d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x10216d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1161a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea394718c5)) (.fork (leaf 0x1aa2744c895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x11e88c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f637c6e8db)) (.fork (leaf 0x12622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12689c)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a32c6284d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x85)) (.fork (leaf 0x1c629451883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1121df)) (.fork (leaf 0x1a22c448889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb956b236)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee19c2b847)) (.fork (leaf 0x1622bc5382f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd85a9248)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635c69893)) (.fork (leaf 0xee1d439833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x120890)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f636c6589b)) (.fork (leaf 0x19623c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1622bc568ab)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe35bf37c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21c434865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14224447889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb5563234)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1dc39857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62744d893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd4da2246)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc53827) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2644b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f88e)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x15226444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1be36c4f89b)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d897) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe0dba24c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da3746684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5d03a)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021f43a86d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x20238440861)) (.fork (leaf 0x1de2bc5582f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2744d895) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdbdb035e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b45582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1422644b889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcd593242)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19a2744888d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3946a8c5)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe65c5250)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a232463889)) (.fork (leaf 0xd219c32829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10f18d) (leaf 0x13783e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1d239c728e3)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc5582b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee39c63867)) (.fork (leaf 0x1722844c889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x79072)) (.fork (leaf 0x1ca2d452825) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc157b2f4)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23646a859)) (.fork (leaf 0x20220438841) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3345686d)) (.fork (leaf 0x17a2844e81d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xdd5b3364)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da334658c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16228448889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x1622bc5582f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x124898)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635469853)) (.fork (leaf 0x1021c437869) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc8589310)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f636c6985b)) (.fork (leaf 0x13623c45883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de39c578a7)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148689288))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1121fb)) (.fork (leaf 0x1822844f821) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3546689d)) (.fork (leaf 0x11318f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb4561234)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1622b41882d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2744d81b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x123896)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10e195) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc4d82302)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee35c5b897)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe05b924c)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1b435865) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5a034)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023846c8d1)) (.fork (leaf 0x16625c49883) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23646b899)) (.fork (leaf 0x1021e43a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1b23542c855)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xdb5af24a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de39c71867)) (.fork (leaf 0x114197) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x121812)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13683c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba354668c5)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1288a0)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x14227c4c821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15e27c4788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb255d2b8)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235c63857)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x131832))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1da2b45288d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2744d893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd1d9c336)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc357f23c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba36c6989b)) (.fork (leaf 0x18622c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x114a27)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdf5b724c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3346588d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x1662ac51883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x116a2b)) (.fork (leaf 0x12e25449883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba56d236)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x106a0b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2c45782f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd95ab248)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba1540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4b817) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xca58d240)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17e2ec578ab)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe3dc037e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d21e434865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1422744c821) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb6565234)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33857) (leaf 0x132834))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc558a7) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62744d88b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd5da4246)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1322240c809)) (.fork (leaf 0x15229c52889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2644b893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc6d8623e)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f636c698cb)) (.fork (leaf 0x1922a444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17a2d4568a5)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be2844f897) (leaf 0x146685286))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2744d88d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdc5b1360)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22644b889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xce595242)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba36c668cb)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1111f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8f630380c2847317545184237880a101c0604235886a10fc528423390a2216c061422b948a0acc51e4229947e21f457d887e844f21e451f422392aa2902110c6210c46294a10dc99f133626644ce80c30c36187452942179caa268472b421591f22b7447d4213887a2912107c14103610836159842a841329142168aaf084d081e51d82450431073617c81cc80bf017c51e4205903602ea100c8b9116a030a0ffcc7f192904260848a3283f329140fbc45503e107d64408a3e83e7291422b81f1884a29120f6ce7f01aa3a020f5cde306ce379204ac0c30fde2202049c093012a28ca0f4cdb71b99079e70e80d11c3d078674c81e083cb2acc23b41e38e8628e20e1c1c31d4507860e18ea0838f071c51f41df876a28f204fc48508f1023e04f808e839f09dc0e741dd8e921d0a0e7c7f914810736242847283971bfc31941bf93ee06fa0e3c339154a0cea0e2ce550812395a0e1ce9d01ae3a7a0dfc6590e7101ee03d809b0185023e04780ba83630f8c55283e4835f086451d418b831628fa0d6c7eb108506ae3db8782835328c448685a10b9d02060408553147d06760a983f683370d941b080c0832b174c5184193894211ba0c8c91d1242294a0c4c8a90311063e48388ff14a506361878311016d062e051887d031322b406141878bae28c20c2c10f022203020c1c4a508dd0606237817f86160c2405b40a3947e21e4051887c82fb28c41cc807d01bd05ee75f8ece824304846974179824234b20bbc1211a5505d60908d2882e7048469340f181e2310a0b8c0f1188105be0788c3e82db03c461e416b81e230ea07ac0f5186905a607a8c3282cf03d4618416581ea30ba0b1c0f5185903ee07d8c1682c303ec60a415f81f6304a0aec0fb1821056e07d8c0e82b3002c6034157824a2eba0aac125175905360928baa829704945d44147820a2e3208cc11916f9051608c8b7a823f047c5b7412d823e2db207bcb5f025a03dc5a8413d825a2d3209dca2f0a2504de5158504826b28f422a828905a904ce3f8899d103104c6063854710ca14ea095cd411a860a2c51e41219a460004692410d8e8e1d243a5874d0186214c42b8a5282172e145c38551146d02562b78095147103ee60580c9181903d66148c2b01e7196c51c815481e330dc0678c38819b168c0668a3a81db2fdc5fa8bc9150a2f2a06dcbdf01da2f82005c00b17e22f7c5f080ef0016048c0928bf101b62e7c5d78bc1001604940828bf101b62fcc5eb8bd917922f2c5de8bad02622e72077cbb315062ed206dcbe117be2e5453b8b96801704cc07881251762048c5d18121172604645c180f501de03cc07d810b01b6002c7668ecb1625002e0058b2081b7036c597410b82162ce207dc0fb168d03ce0798b5681df03bc5b340f5821a2dd2078c1250246041408c811f178a2f1c5d98bb5175e2e7c5d08b95172e2e3c5be8b6f01ea03dc0788b4f16a22d2c59f8051167903d65af8b5916b603d40954133824a048c0828bdb17ba2f245e5812f17822ebc5d08131971a2e145388b86825f2f2c5e48bb314fe2ed2096c12d1676031459e412d81e22cfa095c5e7146504965d280cb174d048e0828121172104160918125020a03dc0788b6116c62d6c5a78b5116962cfc0278b3c824b047c5b8412382322dfa090c121023e04345b9412182322e0208fcb6900062daa08ccb77018e2de2086c0ef020a2d92077c0f301de2d52079c0fb01e62d1207dc10b01f62cda085c10b021a3b2c7648b10821b002c58f410b81b62cb2082c0ef01ee2d4a077c0f301de2d0a079c0fb01e62cd207dc0fb020a3b247638b0e820b002c58e40fb81b62caa07bc0ef01e22d02077c0f301de2cca079c0f301ee3b1c7628b0c81ef002c58d40f381b62ca2078c0ef166203c40798ec31d822c22079c00b162d03c606d8b2481df03bc0788ec51d862c2a078c00b163103be59380db945a2c8a005ca29162900260048ac3001503660048ac10015035e0048abf001503560048abd001503460048abb0015001e0048aa1001500160028a63000d033e0028a61000d032e0028a5f000d000e0028a5d000d00060008a5b000503260008a590005031e0008a57000503160008a550005030e5178a2b149d03065168a29149902ee5158a2f149502de5148a2d149102d650f800a815724cc00540a7902a001a052c813000d028e407800681432034003409f8fbe000a04ec66b000d026e33480068133199c00340978cbe001a047c62b0005022e2c58006810b1624003407b8b0e001a03cc585000d01de2c1800680eb15fc00340738afa001a038c579000d01be29c800280db14bc001406b8a52001a034c527000d019e292800680cb148400340638a3e001a030c51d000d016e28d800680af1464003405589ca000a028c4e30005013e27080028093001c26f8004808f001c26e80048087001c26d80048083001c26c8004807b001c26b80048077001c26a80048073000c2658000806f0a640024033852e0012018c28f000900be0b08004805b04d4000402b82620002014c0a50009009e04e8004804b0264002402380e60002010c06f0009007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x3582090cd0502410576681815c829734040a5426f99fa05120b9c34502e609bc67d828f1a1509be1378d18868b33941a1cccf068332e419fcca3067b324c19dcc7d04e331a40b5c15b18ad058e5fd812c82b70994138816b02c630745fc815a84e33114624426597c605ee5db8bcc81032d2c0404157969202020aac17b02aa055c75a415582aa3af20bdc17b04ca055c759426582aa3aea0f6c1ed1cfa099473a41ed83da3a1212fc25f1cf60994739425f83da3a0a0bcc17904ce386a0bcc1e71c4d05de0bb82671c3105de0f38e2482eb05d41338e1482eb079c710416f82de05d40958d4c82eb09b46ad416f84d635a20b6c16d02de04ac6a5416f84da35620b6c26b1acd059e0b3816d025635220b6c26d1aad059e1358d6482cb05940b3812b1a8d059e1368d5482cb09ac6b14121824205941478d1282cb09bc690415d82f205741478d1082bb09bc68f414b82ee052c1478d0e829709bc68e414582ea05141478d0c828b09bc68d413d827a05bc0778c2102cd04f66228c4c825b04b40b6816502ba307a096cc45189502060a5825f01020514096813d04e10ce63238a3684fb39dc13e8e788303291c24f818084f728ec3db828484b3127c13d400180020962110ca47090a11e20e6c1cd148d083e5208407041d086e4cc899b0442086a09cc0c9029e04e2186ca47061a060a099c0050265064e0c98a46866f1b7c0e08bf717ea183c3068291024e28c213ac27514890cd61ab8aab06b104c62da870102610cce1ad8a7506a90cc64798adb11f506c60d88a408153032c054432f88ee291a196c46f148d0ca623c8a46864b1d0451c431d8e7a28e218dc727146d0c5e39f8a3886271cec51c4311866a28fa187c0010fc1035606a89d6860f255c52040d781ae2822181c0051031036606c84bc81c7038c51843018b9e28c217fc5d114610bde3c28a3a85eb032c2c642f390fe28fa178c87b147d098e000826285df024c517857085d70f7c52042e9819204e2173c33d147d039e0738a3081c3038451840e581ca28c201ac0c500690b961f38a4085c70f8452041a7834e28d20d0c1a11469068e0d18a34834b069451a42e1885a291216fc42714890b762158a4485b710a4522425b819218ca003c00704b50b5e16b8a3c85b3256452042d592b62902169c95d14810b4606c8a1a859f0b5451e40098012289a166c78714750b2e3918a368593254c5204103820628ca080c10114650b162388a46843b087451d4219843228ea161c5fd1465031e063853a8583180451942bf8bee28ca15ec78914750aee3c18a3a85431dfc51d415f8012130208fc40b08222942026c04d146903be0af80ef17fe30045fb8bf501da0a840778bff01da2fd45fb8c010c1a28cc5f08be5179e047c5d980cd17690a86518811714662f7c5f28bcf023e05365d985b3176903be150814d17c22f7c077814d17be0af415082bb023e2f445db814b04be02040a2812d04e204f45a48a6916950af60a68bdf054228c45e58bcf0576047a077cbc9179e03bc08f42bb976602cc5da42019bc608046f242b994761e045778784833f067c51a42b785560ac405b410b8952054c08542b594621e4c2a78194856723c457f88f6820f041c519427184e22d720a6c14d17d1093e1278e92854b093c74842a1829a2faa040c0811711097e12f8b9883df28e4048824d03dd0a7651b874b0e4d0a666c982eb1b290a5e665874f19990a566f188af1bc90a4e11582ad11e50a4637381c901860014060428f9a120564683428d99b2336c6658ccd197e2a7c65b40df8e7228e206eca3101be29ec06e428b8f6e1dfa142c5af0efd09f622f8a3c84f70a241ff427982a60ff213bc45704eb10b45568424849722ac4538a528487064c523424188ba10c20acc7bb1476090c1258a390f8a28ca0a3c1db03b202da097c56d0bed049632c86c282470dec4578a3e8217118c1204105818a13ba07dca370e562b8c39340f58c761c8a078c86510c602ea075c36306be294206dcd9305e63652069c8f5160623c2005c27504ee03c407a8119184e03ec0a3810b001604140918125180e2fd46048bb3025e036c5da8bb317ee2fd45c28b8701a616e451840db971a2e8406d8bb517662fdc5fa8b95172e03ac2ed8a3281b72ebc5ce8bad17862f5c06d8bec8217042c5de815901da2f4a0a3c15901da051c5eb8bef0016302213bcc4518a109d66318c5482c33114627411982c209d40a68bef0232051c5ec4275980a05345f48bdf17c2300c5fb8a8717e9053608c8bd517a604bc08fc0f71771046607b810b177d03de0a6827504ee046408f827101ed09de0408b8a84eb097c5cd427184e228cc5ad851116b109c65ac805f16b509be68a80071a2d09b66a780051aa109ae6ae822b1abd099e70881df1c2509961328a411ce2270473742659cde084c738424f948e3a3c1278e8c82af3abc06c8eb082ab3adc0048eb8828f042c5e1815704be048c5cf410b82aa042c04081468217097c5ce4081970a28dc5c3810b010228c20f7c1ef1471098651c86590f661d0212fcb9501262e5a12ec81d121a13d4421425985020aac13142579caa103c72b42559482256457d895a84a321dc51f424f890e08fc520424988ea291a123ca330b5e1edc2fb403186a200c41ab424185120fda04bc09701321b1211fc9e7146d)) (q (ReplayFast.packedGroup 6 0x204136416b84fa02040b5416384fa02040b140ed84fa0204076429184fa02041488cc0869b002c1a6426782ae099a0f6c15703d9097e0ab825e871b38a41c643899c520e220bbc39d02ed05e61ce8e0302f112467148e2c891f38a4717448d82a20ba2143c28706a10a2e1458a3a89170a3464f8ca889131d5c3aa80c2890f077c4918a3d09030a241a8419f946e1bdc3a580fa81cb28d4112819e81c7039453280e288fb291422e81f0844f2424113447b97ee18345fa412d947e36f40f5812c88f3397472f82171c8e392a23bce5505ce395a239c2991b0e35ac6b9443d9b3a367c14c8d6b06890d2e0e182a503c211d2189c31315e2037a07bc7b50e0e03da09ec6fd146d002e13e834b027a319c2138473001504f609e800a884f06f4629427d983209f460c8c1b028628d213eca410672306a0abc27d14890206040843d146214040ab41cf884e073c51f439d9c0e38141ce891b146111d6756815488e7046407743ef87de28fa238c5a90ace031a236c0af006911ae22a843088d30a2422a83f688cf291c24f809e85cf26dc4da80c2840f28ec0578206838f071c17380c088bf024c2b6835488b7077c491835a87b70f6c520442584fe0d84199411797ee045c5fa40a794821fc442580a705910eae14483ab06b5100e2d485ad017501662128a3e807f100c51c403580b200fc01a44598586016c15f44539482030c1e187f1014e212a1f8ca310c0e13ec1f88451959a0bfa205ca390ac2102a227c6090c16294a1f8c3f11461113651986050ac20b02113c54f044d112e424884b0a02067c109c9c104262902050c8450142210a224c2cb01360c6a131c28304c5107e6d98dcb1bb6107a223c2ed0181110e7278395083639740e2412d9b8a375c6f440f78ace037a076c0f701da04b221ec157009a020221ccd731b0d10de72a89b71cad071e51f807f06ca071a0decc79037a31ea1fecde306ee37920d0ca35018206e402281a087f30fe455483fc886738e4725442f98f21b9c63d442d994232a2215c1f500f2089a214cc790dbe31ea0e7cd31039e34ca1cece05073a381a213cd310fee34ca20fc38507520e1c6fe838902ee107a211c747084510963f7884b014a07d20d3c641133e0b22094ca390e92069a093cbf717ea049c09480c088471d3452944219bb637b220fc38f1c5e106c71e841d9c9a3972091c1230181106e133825f03860a940b081e102e1081e51d8225040d10463a580c285530abc1548146881f32a465f440b8e960c5a204c54d1105100e3a58565062d01ae51884fb108a0f840358acd04710fee111809d05a50416278810487e728e432687490649062e3fa80679086019c4254095947e062c0c4854d01290fc627d860704710fbe0c480c30fde0bca1f6ca45087608221f5c43b04810f9e51f87f513ca089a1f2ca4508ba07c211fc9e9047e28fa1f1ca3f0a9a0f121f0c06b00ce0bfa1efca41076a0f0a1dec3bd14710f6e32089b70591069e3288324834328d40d08a89034d0b9e51f827306c20b9a1ecc4f502090f5e342868301750f4e51f854713ca0f121e8c5af14621e4c3028549121a06521e4ca4113ca1fd418343c5947e1fd41d341dd947219440ee43c394820b4c16a87f10783190406143bf927a24fc05d43bd8ac20eee3a583b783c62ba418b43b5933a267c061409f813e291a1d8ca47094a0cb41d6c1d703aa02da0dcc1b50372030211fc23f091a29021cec39d123228fa1d4cded1bde07ac6eb8dbb1b890e9e51f8905044d039e51d86850b6e0a82070ca3101ce29bc07043a5895205441fb41759c5638240ba43a39bce37da1d0cdc11bb10e7e6e08dd2872f36646d743498256360a1a2cd6f1b0509be6b78d8884d709bc135434399a2339a1a0ccd119d90cfe1488cba851f329465d4271994a3302136c2711929056e0ad8c7082e73164638416598b231aa0a2c145051e366a0a2c12b04da3612095c12b028a05940b98d38825704ac6b84145867e05141a28cfe867f0cf41a18ce8867b0cec1a08cd286770a4419f8cbc85230a4419e8ca6852309c419d8c9684e305ac1388c8082d7056c0b58c6c82b7058c0ad8c5a84cb077c49441cb8dbe070414840c98d0624fc06486550c76072a127ca010ae905ee50a851481ef03dc1a4412d81ee2f94096826517f9058e07b816302f62f9a0f6c1ed049d099e133824e872b394c73143939ca2398a1c8ce531cc10e3e7288e60871b38c472143899c6239021c3ce0102f10e166f08df28707377c6f9437f9bc237c21becddf1be10de66db8dce86eb363c6d243739b2236921b8cd911b4d0db60b78d7a824333cc090436b99ea04821b1ccc919b90d666638cdc869f332466f434d993a32c2005c00b19190d2e0058c8a86932f940b140f7869203dc5dd4349976e2f420aacea702a905c6752815482d33a9c75541619d4a3aaa077c0ef18e904f60778c72801703bc0058c76823304f462e40ef869205840b8816901de04646124349827a31821a3c13d18bd0556754815483873a6c0e1424f9d16093a152ce89054907b673681ec84cf39ac0f6425f9cce097a0bcce0f02f105de706817683cf382c0f382671c2d079e0f38e22851f3604136c12b1ad905be69f816e82db34f40b641679a76059a135cd3702c904ae0b9826b04da34d40958d4484db09b46a9426b84d6) (ReplayFast.packedGroup 6 0xf5422383cb01320ba204dc3ff05ce0b2404d809905d2078a28ec0af146602f4108851c85d317ac366414388d20ba40a184468a1314240824523851e0d061a0814a8a43290428f8a45087628d228eca470a36127c28e8a3e8a3f082451e451b948e127c17c832c879728e41098a3f0cb2037c4b6897b079629041f68a34879708fc1ea87f505a50e9611f83a502a2123420083cb0a36290228ec90506621304196451b93421fd419c45198fea13fa1fcce9509563a5a146ccc505190b2e07984ab13120fe20c3c195158e061a0fec74f03fa28e203dc2cb00f60c6a28bcc8f027a3242245ca39196e330c245411d823a040a28ac4b71c99144e52384a5039913ae520899d05a50e7e1a282db868604aa0bac39f02e907ee66581fb199905ae0598a3317c2045c0b5429b84260b6a0b1c22b07ca28f20a6c0b302c60a6a059cbb3176a05340598a3289a732ac65f84ea827b04f42698a3a8a23241407883308a0b13346c545038dfe1c0405d42f1947e094458182f082c7058c076847b17c113fe51f890503e913f646b88eb057d13e622082da87d30a241f44045946204440224495851212a424a433586ca021c19a44f794761e4c15c44f38296335467542eb85f20baa1b1c35115620d4a175c19b084a0d5c04380c0853b0a741b1413f827e0baa0a5c38d029504ae1c6812a82bb0e340ae436b871a0daa090c38d02410d261c68348828b0e340a241b1948202dc09f8a41046e06c2278c28904b200bc1fb40d989060362022ca31008a038217dc2fb10ce28fa277ca3b0d0609ea23aca4508760b720a9c1530801009e1ad802706a10ea66e28ddd070a131c1c78267038611d40f082a504be397472684b7099637b41d482951ba110b666c828d052e10b203cc07910e621c40524417882e106406043d98a1e0f62223c4e9160e111a276ca390f6611e405d865303c513ae66b8c9f051d138652284e105bd125e20c849689d321d443982c8888f21d4439822281b7364c6ca80db088d125e20b849689cf00bc1ff44e588aa1002271ca4508820822270c441146912be0a984ae89bf1e343d682cc8467364c1198d9489bb28f4231805d059d0676231819c863b28e44f6874d06390e3667c823119ed03be1c680ef09b631ba077c0ef190d136e63c8c7b1532319a26ccdab1b520bec4338a3e87b316741ec44d785922c1c11144d58c1e1854061449d871612720cec4a103390c1e40e810481bb28c41cc804b01b90b56520830715f20b52269c703146d06ee0dd81b714a1134662a8173146a320c64281bd18ce059225cc0f10971123e17c84c1097228fa224c9f300110d8e22480c280bf144402f8a32869f0d8c1a78ccb199a330c65b8a9f19690e265198bdf029a03b213ecd9310b236520e7c27d039d05e60bc81ce82cf05e41c4414b8296059a1c6c0ef1911073e247838c82df123c71f416d82da073c0b78d7c899f05b46bc44cd82da35da0bbcdff02ed08c651a8a370f4e08c451844c9816616c45194415807a13221cec917099902b651d87b7073900d6056803484f3128413c42638556098a12bce551cae095c20a40f781ee28e20b9c26b02e50e0637d838086270c4c51c44cd8a9e06be3fa89e5110502fe47c8215035e169405f8a30899737f40bb44c98992290212dc6530df2096a264c3b50c820c1a12dc63b04b50e062a380c6819b0ebc1c040b38166033451841079466041c5358108898f09f41c444c582d609b40ff81bd18cd12466f481e7892237e40f344c3935a395a149c905052511e638387050175046e00e801b17ee2fd4093811b146211ec51943a3948238cc71c8e4f072a099c0e1847503c20a9423c825e82eb0e8c0ba44c190ce0be451f4205903a081225fca47058a2ad41974317862e2b9418e423f847e28da25ec59b0a861bec06340e381c628c225dc0330181106e51c8cb5052e0bb665f8cd4853728c45e5841a84d3364c6ca80db058e0bb4060819b01060cd2113c227147d06fe0df8a38823f21a443580ba818f21ac2b580c6822b09a414d82628227044c08a811f03090a3666d828d196a32fa20ac41514a112e648488f2835706ac51d4489999612246664143828628d225bc48f1c7912d6144833289671e544de82d08963024c25344af88ae0fda256c5b70b6a02ea080c10114f6040a19cca4106720b22253c357154e0d52068c0d114a5128e3da80de893b243c479449b8f26153c180449785ce000c06040e781ce28ea1f4c14f07ed0c3e3ff830e8623243c482831081cf1ecc07341d3946a050c0d141c98282101c1f4414382860ce452040b3816616cc51940a59096019c05280c2827b04f40e98a388307291c0e88182838331e463d81c10392030224ac3b301220d4211ec6050479110e089811514a1107e01b80c0883703b40b1811717bd06ae2d781aa82af106c0ab8442883729040ab8e4f072a11e420d439d8b260af21c3c157073a38a46d18db51b3a107a1a3c157083509f61ce838682eb38a41ce817483cf0e740f3426b84fa0d1a095c1cf04d5020613e81cf010204ac6c44167839e059a19ec27d01020cf4676416d839e05b21b6c1cf06d9046613e811882b7020413e815a81df09f40774349810209f40e78348867f09f4040833e867709f4040833a828b020413e81cf028a36ba249c08104fa0cf4673426d84fa))) (q (q (ReplayFast.packedGroup 6 0x399412f43cb898639521bcc3cb06f115ce24f84688ae3241410288f885db32a417684ea8483110412043e9893e0fa2080ca3307660402138cc9f195209c451b456f99aa05720b8c03d0c8205c224dca310b3a126a1dbc3b71471113e5188917089d05ae5188bcb02d515a66d081f68ac70b6c14b8a368aab2f8419fca37067e0a5c16d430196060c0407844f5842611041d4c7f510850896118822509ea0ea2227c3a901e1106e29e8a310f6608c42aa8add0599032e06d80cb04650bd6654841a8583113c16042a5854a0bd22afc1890dca092a004c92113ea1f0400442e58ac2078a0b4ca3317be0b920aac16902a90e9e3f483a68213021c084455d828e033229eca3b0f2616842a544f58a9e28c223dc13d0659050e11f8142868328e43d986f707e5087e27a83be82970d0423d814a83eb10ac05281f4819b02bc10f40b181620332287c7b70a7908be2678d8a819f033c11940d9845e03621f9ca390c9a1d241f94409915a1022092c7b30d0a143c0924449941a2494224422395ae078a04ec213088210ec1698223013a029212ec213088209722acca450ab1156e05d83bf0c76088a2acc4551479155e11f84be84e309c419e4555846208942a5455383aa064a2a8c1d7032505c637b80bf0e5905860b081708a9728ec37b87b305790fce0f18ad707e5151e20d84ea89ab2fdc26a8bf48a8b1b6c36e8a52893728c448b84f5093503d651b86ff0f2603d2056c7930159087e112821e8a7303b40b245379b42082a296cd6b092d13fe6ee8dec892f09bc16283cb9afe0d121cac90509fe0bce56882f2871b14b463c436d9caa125c72b436b98f20f2c63d40b982de0e3472681c51cba0e5405c42f58186062417a413983b204e20b6c36b02d90486090816c869b0dac1b641c382420db20b4c1c302d105860e1816083ef07dc1a6450b83ee372a105c1f71b9103be077820a82bb33c40ae4203990a080a25dc4bb14750a161428a3a86930d2451d43a9875228c21ecc68507b11056021841488e314dc51d418790ca11c20a2c145147d04ee0c38a3080bf017c09d4503909e213421141bf94721c1c2b587b3037d0416285810488db2fdc5fa846d024d128e5188917093613d4281434b947215b4251412b869604aa26cc4c71bda136229acce109d5134e51c89f70f6614e2223c9f1088d0cf629a84d282970cf40a5449b893628c22a0c485097d10761c7841c8a7f07fc138453d8a1e1b0a29dca3913ee15b43df85398cb20c4a0d2c97f12f60c4a0d1c1a514ca068a268c4d104050b166cf82c48a6f164c3da84ba83a706e40e9453588f63352299c27f06650cde0a28ab707390b960ff833718f50b8e1d98528848b29041728a8905c5087e122821e82530ef409480c280d301a402d86c4819f033c06d447b852e32da19bcc55066e28d21a1c343025511b600284d48203040451943c1979228c462a8a3514662f7c23d80b284ab0f0412a42858f6a0a121c4c16f1c990d0e28f834286030154180406580ca0c02103c389029a081c5e442af855e11b219bc1ff01660cdc63c453199de057220bce55082e395a25dc6f70f260bda143c49f016e05fc1434021804212ea297cc83040514a6185852886ef021c1bb83528a5b072c63d44718a8e11c20d0cd9d0589041e51981a1030a041a295c04d0096210a238c6fb08e114a604683508a4f131c292c4cb098914860ff8caa8a3f07fc147427d9b26365413e885514a50e7e1cf83788a3b35d46c3451b9b3a0b146e243f987f20b121c3cc7918f6070406583ca86e73744661842d19de05742668cbf19aa0dcc6c58ceb1b42052c0fb8d73069a361c1c345179bae1242275cceb0295107e0ff8cab197d0d6e1ad8027083d1366265838f096e393472e80b984be02e2262c38f096e107620e8346892713ec422409b9caa026c72b4107810e041a000c001016d04060488100860f142c18343498f6e0a2c57982ba817b0d2405e837905330a646b5448f868a0de20fecccb03fa3332223c7b9001109463fa8250860b0c14247406580ca065207ac54f13ca03d221ec147065905162a781448823315405943f99afe28f46ba8d8708790fbe52087f309d50f2e36f86e701850ea62cf84f506010a963a5874907dd089e3f68226800305fc00041e1854a07821d2c90910ba0e8e2ca892311f10e5e1fc83a88167145c05984c4871b0fe41d1415787f2055a1c3c4d907f20e1a1a3c3f9068d0de626c83968103145c059838d01010cf6059851706790d3626c837883d313640f4415b8166056a1a4c0b30a2e0d2219fc0b30a2e0cfa19dc0b30a2e0cea1a5c0b30a2e124a136c0b30a2e09b2076c0b301d907fe28b81fe8523145c059829085d3145c1a6400b8a2e002c64e8cb283870fe40e141e187f20782162c4d91b65082e28b8c9a8407145c64c41f789b236d20a2c91707cd050e5238329153a0b12051c593047a176203dc0a300f502fe3a48410817b145c26c80b31afe051205cc3f903da0d2a04dc41701960b9a04cc0f308d1016651e8059045607dc5224059947a0a2429080af146602f405c82110416080c28e876f0efa1de428f8a47030212fc5228213093e07e411f83d508aa146c1968aad147e0bec48287f500b20e941e280bf085607d403380c3028603cc0a7809b047e084c02c8a3f0fea019c21580c303ea) (ReplayFast.packedGroup 6 0x2c651b8c55146a13440b282ed039607fa04ac14d02c9008651b802103f228f2010c021147228f426a8a4480430a9c0a68bcb01da2f8451a813d147a008405881db03b228f404a82b7148902c651d84710b261ed415e8a4503f208241f6846b0456084c5208a0d1416243407c80fb0e9202c207ccbc91796150c2e481ad07ad02c60a68bcb033e03b45f0804101f6163406140af821a03ea04ac1f91479008651a82a7147a05345e48bcb0b8e1e4c51d80ed17c208c4057821901fe03e41b08c550232081c6338c6f0a5e10a421780950036136407e81f90456008424f80b0804328fc1d280210ab102c6144835c812b076c0ec814d179203b45f082af05520a1c0c680b10ada025451f4353948a110417f41718f26153c4f2817086670aac52240eb893e03ac19942dd948a110416f42a789a228f416e81f885470a8c15382f485bb291415582b105e90036006801305e90b5e2d084ba8067291422082dc8043006c26c8c79146e127c51e828905ae0d741a88353004228fc260803306ee0e1c3f7839485db28e465b81d1193e3384176424788be091a10dc21b03290d8651d8ce306c213aa17ac1470a6a0eb417a42d398de14ba0aec53102ba0d84670427185a62902018ca37193e09c4275852303a2338200cc01d003e006452084850061135e26b8a408b3b11d451a43e988c60fa21abccc319b1049e0a6826b18de056c633812708c60d5a233ca4705f2119a2cdca4703a21502097ca330f7e04ba2cccc7918f61b8c3748a52852329040f782908b2f1eac3c545958a9e1762168ca0b05a10e6e522845d053e0e6a0fdc1fb148d163e52381fb10ce163a2a9c1e5147d0bee51f8a371462154c03240598422155c51b8059093e019417d832c8b23291c24f81e48b1f291427c81f88b1b04343f881b48b17291415681f88b131e4c0cf4587818602fc2b287448b03291414981f88a83291c25081e489c302ec102858088cb1fc4061444388ca057a16cca3d1afe036c1ba42d385a62b8c16c441391ea2c14479411d84260f7a029ca3300a604720e3c2f9038d10362a08a4683fb0a7c27040b98996079c0bc80b88227044c20684130885072e63d8c79199633340fe87570395071e51f8485038d122616d80c183fa0302237c45504b10d7617c819b06b907ee24f846e80e70c9403980de81830a5c2448a39000607ec0604585948a0adc0f8436183a20bd651b8c9f05e908061008003024509fe13f836106a911ae220846a8b07084c1044581823e0c3a235c29f08d5148e51c8cb5052e148a2bec49f05f21092107c20f0061033652380cd147915e60798222819b168451885af146603340ed81d9056e07e22a4caf910910cc621d8330833f28dc2a4819e89bb28f41d9828909b90ea648283a88aef291415681f88ab7090451a448b9b8a0d1e6ee8385098e0e3c245834685fb079c122c1eb1bd108de15682fc82070a241d9835c8063290406082370489009651984a5012209340188103004a03022a9c0f501e111f652282b108f90b4648b89df137a1e6416842ff948a115c17042fd85fa02c2032ca3f1462168448487930a9e019415a4185948210ec10740e39462061407180c0836b0bfc4254141946a05040da81a289ab07540eb82b6816702cc51a4043808e010c08b84d5146504de077811918a90136518804d026d052e0a58a368837106c51d42918ab62902136c26d0521010601e8040844b24141124171809205c2187c93d061d054e2318152826b04d451e44f9855a15da056c0ad14750e6e27c8a4484830a7c12040d987360362224c7bd089115462a88a46834f069c52045198aa6291a223c9cb088d140e28c8a3e83cb291c0f2832c862f0c5c51c42bb857628ea054c07f0151088e51c82230649137e2bc8a3e806b0ac401a41238246378a26cc019002a070200dc01f003607021cac395147d01ee26f8a3a80cb019403d4411847e0f12202c411146909ce51e822b08ba07c209dc70f0e1a04ea122c2730489048e6f283fd02450bfe5638846806f101401b8e331bc6136215dc2bb15e60a820cac79305fe065427d85490769139e51c84230dee0eda12fcddd070a131c1c7826702aa078412f848b9cba393425b84cb085b07ac6f6400f8026003c0bf84a506a10fde51d859309ed0fc615b81f886af139c1fb430f8fd60c3a18dca31121a0fc2071c07f01c50bde15b857c827f290421d813f14810426519810f02110a9651d878d0f560bda13dca3b07ae09ea14ec999135a11541ff410d854a21340864029946e0c6c281829c804b00a4012835687a732a42458cc508590e2e00d8015010e066c1ab40a986ca021c08780a8867b0a240134291829a09ac637852f19560a4419e8a3681630e2c05840a384562122020c04109f6028a0a5c33b029504ae65b812a8347068c51a4331948a115c17041ef947e21941e941c1838228d20a4ca39029207ba05cce4701710bce24f828905c60ada152c423109e043209ac3b30269050e482820506610256482885d012a0bcc0a18ad10fde0a9451c43af83d20df2069c1df075e034a2bfc1b9036515f601a80b68af7217449185708af321744ec88ab0a3115de1158905042912a651c84790695054e254828902a50e062da83808aeb248c2d782b285e702540c482f289e3127c27841019466017412681008987)) (q (ReplayFast.packedGroup 6 0x28c45e5811700d903de51d8a390ad60f5c51d87930a9501b66de800f196a025c5f082eb051e28e414b83591ad603bc074834d19c214c41b381e90326037c5238093002201bc6fa8e651d0e02cc03682db092e09bc6e2820b04860e846ee81e71bde0e14265817902de119c0ab406d99c228ec51c82970aca32d405982db068208cc6bf848e801f003c52384a101be291444d889503f213542c8832f047e140a007ca470022037c049849500de084407e8a4701be024c008806f147e0a2406984a1148a2c1c03683bf018a003c1fa832f0aae054427283cd148a03dc0fc40fd948a07e426a8557078903de3fa844281a7127c14482e2816f08ac14980d30422217424f8480816322ac2a2855e812f025c522845503e1025e52280971476004406f819312fe25ec49f893d05560ac42f985e90126291c24f83b3051202c4523849f01260be41b1818d027212a2058ca3f09f2084442e835080df127c1d9828906c5004606f8a45148e25fc4bd8a33012e28ec00883bf00da01bc07b849f147a02c426a859108220cba058ca3d148a11540f84013893e09fa008ca451466056449e893f0806037c0498a470022077c56a8a3d093e0a242438363042228fc0f8822b053e0a4c51a88cb0fea0fb42c18a3713ca02c2008ca330022025c51d8039127a0f5c4bb893f147a037c49e840300260a24523849f103a25fc04b8a3b148a0564062897b0a1e14240a782e10b0613941e380b7075a28dc51d8a3915a61bdc19282bd02521c5c38980fc816f16442c78a3e802324fc0c98a33127a100c06f80b7002204e44bb897f01be28cc04b8a3b12fa24fc51e80b70022031401c893d0806024c523897b160e127c0bf81810762129c51b813d14722b4c224832507ae28e440e8a3b0a120a140948a0b021a07fa09cc0c50072291c2b6857b147228fc1d68540816f29140ac80c5016e07c41558a3c812f24f449f81930806037c5228a4712ee2c1c04b8a4701be01b40378567147207442cd84bf047e0f1204bc3bf018a056404b822b03e1025e24f81a5148e127c10882f9061205fc51f81470aae0cbc13a82e104260f5428183c50fea15c419c807909d217ac2f78139012d069612281f1055628f20c9c5771479056622a8a3c81bf0fc40f8819301be28ec51c87b3034a28da06fca45147a037c52382b10556051c2c840df927a24fc51e8193146a037c5228a470b060ac4155814707da25fc4bd8a37147e1fd418989e505220564112821c81bf291c52282b10556051c4bf897b095a037c21e8581042207ea21ec591147d037e3b7877901bd0fd60bf84948327291c0c984a107e20fd4197843d08960f54170444b948a28f43fa8a4709420cbc11f832d160e0c2c221c2b7091a160c19c443d947a07e21faca47147a291426a81f88327291c51f82f9148e291451e819309aa07e206bc0d7116e22cc06142f18036032a045c14f07ea14a405b407780ee022c17844058fea241442543f1948a115451e40eb948e0be4075848306510f6609e83ad028e28ec1e4ca390f66037a1e0c4570afd0ef665f856e81db03b4297820309b614e21dcc2eb18de080c62a853885db0a3c16e834f01d20bb2105cda304150e966d1850a83ef368c0fb40a1899e02821b8c4cf1b190d9e26680a086c313346c6435599ae13aa09bc13719590d1609b8cae801704dc00540ef81de32b216ec0ef195d0a3e077800a816702cc1474173816632aa0a6c14d02e509ae0a6826a81db03b40b94195832a28c20c6c18d148d01960328a3684db0fc4522414b84da052a128c251147d0b5e16b8a3a858b278425941cb839628c2090cce1029a09ac0778a3317c2045c26882c5024214c416e80b318a90cee08f8574861f206c434830e8607327c20742ed8a620482175c0ed04d50b766578cab051903a651c8cb5052e0d5a03fc10f00fe03a2162c00b195e0d3a0adca3317c2045c0ad412b867604aa157c3ed14690aa612983b9088504ae2b1812a831f063c0c8821484a3279412842a792460852143cdd102590a0e1668add05790a060bd805e848b10f452342439b7a28fc1d0824484731bdc3c68596846328e437b87b5077908661fd81f4842313045234207858a35fc1a2415f877211840af419d85060672097ca33124604ba0ffc7f10606230c1b38a3e8107020c1aa41579c6638e40ab41e381e619642b941cb88a208e20d6ca410c760f2202cc4c900b20a820ccca45053e07e20cbc81d07b106361d6824282d308fc25f41658fea2414058c1a703e902be202828e80b302bc3bc8211148e164402c40af948e127c10884c90b220cb451f84c10b01003e00783ac81430dc46bf8d8a8063127c175400d946e0034522402188460634529400d80422f7c07684d100620d841e0800d18aa28d4050802117be03b426880ff1479028663380b102ca05a40ff8bcb040e1a0c0508a3d03b60fc2050c36114661edc63d8593039606b451e83ed14820824109813d09ee078c3c98a0b141a243405084fd0ace0812050cc7906d6065c0cc80a10fe2112c2e480ae840f28cc006813d015a076c51e83f083c728cc006813d0d4628f405681db07e1072e519813d0e9611342b086a30d5202b40e881e2835b291415182dc831b27b413040ff801a11f407d801105e903f63f884d681f7291422e8584801f0ecc0488281001d) (ReplayFast.packedGroup 6 0x18c030805701aa21144858356807301342868e47009a28f40098bcb049e017c6bf81bb0b1635ac135828f196a28e414b8359148a11f40fc82ab028e33840e18c9f01de03a429883671b7a07a43da8e65027a28d400683ed020235cc07b8e3302ae361c35e83f303420b941194013809a093c51e805f147e0bfc1098013046214340514013948a28e40dd8d6b179609ac1478cb5052e0d6423e81f90556051c67081c3193e03bc074853106ce36f40f48dd1147e0be4144849f0b1637d417f845d0f6a399409e8a311c8e00e42b983e908de13c45ef80f3056e0f1c17280231c66066c009800309b2049c23b852f01fe3a1c19740a3801e0be424f846705220ca202fcbcb049e013451e8d7f148a28e40dd8d6b04d60a3c65a829706b211f40fc82ab028e33840e18c9f01de0bfc109822b0b1637d422e87b51cca04f44f2818706aa24143fa805f146a31547198e8701460a4c7238101012e32a423784f106e60f6c06541579bea0d22080c31714710136518804d020228f2026ca35009901466b5852d04de0e92026ca3d148a0fb47198a31146600d45e5826b17c2056c02882dd01d20a3c1a7824f02ba05b41b08d6b06ce28e414b81171cca04f42c581f91bea03fc1558d73028e327c1b8815919c202cc16d852d04de0e940268a3f1b7a37146ee842d070a132c0b382871d0e36f46e28ddd070a38cc51f842d02ce132c25b815703ce090c51c86bf0d7a0fcc111874b046635fc247404d88ba09a414d804f009a0a042834361947a0e6c51a4175947e36f40f5817486af240427342c592160b12143ce87147e0a1c0f3816f08ce055a174ca391b2a09f408682e8869b018c02b8840862f11dc35e82e483370be40cd84a685cb1d2c172430d8512391c0cd845b0756117c22c8df501361492184c4cb1d0e131201cca3d01a60fa401c42e993de0c5a0cec19d07590b4600d846c8367115c0d9429b8fea2414051417b8fea27942c181a7120a1fd4186855b04e6160c0fa405f8fea28f422e8a35120a028c4f2858304d2013c02683bf0a0e05ec02f823107da0f7a051c06300ae028c1cd884081470e6c051829a84d3156c1398583075102ce65a80b318a9093e5228269048a09cc22b89050fea279451e855b016a164414481f506aa069c1ed824e852721741534269947e0be40fd425d812e3152122c21305fd054e4808214813f0b9c1e140298b420a4c37b81bb121a29140f9822b05fe084c1848793147a027c2a78355146a29044f287f505a2097442580f50052283425c409f947a054c65a8a45052607cc155847d1afe06ec486822b05fe084c1848d6b052e115c7328df500b6391c3c98a3f1b7a027c51e86bf05261bdc0a985a103e608ac4868413141a282c51a83ed148202ac35e8222813f374424f83e909e20be413682f3193e027c1348bdf05d2290471982eb06b2067c23b80ef06ae0d341ba81e906c2127c122436199c214c47438591065e0032149ca39147a054e2508a4500b60a24257405b8526153c484805b027a1bdc51c830d0a820f9c52083551479016e14985a11212016c35f82ff04260d8452087f5001e279413883df12e225b44d0807302a628f21b0c35514790a4e51f82f9093e1e4c0dd81f305fe2434115821306120a4c35f85a1147e0be424f847b0f26166c35c82bc852728e404f8a41001e0a4c132435587da28d20d6ca41127e06b21a4ce8704e90cf61038dc4867331bc028432f9b7a28fc07b8ddb085a0e1429343138846088a184c0630925086e5058a0d121a168410d427784ee0b6a177c2ad04010b8e0d083a48547141411782a31ad50a4e0cf8291847e0f7a142c22f041503de6b980f684ff148429f40f786e203da042c085014909de64f851e84eb28fc6de848a837709dc522405b80b6015c0dd4265948e127c194425f83b6076415b424f893e0ffa114c3f71796315404b4225896e37d4265420b8a6e11cc105421d852a37446eb4203947616bc1a44141946a10ec0a04201948a11740f841d19ae60d820ddc7930b2906e62c48a36834b35d4137411b8166147c08d838c832739544d98e56831b127c19e40db81b628f20acc0df03ed053604b8c54827309bc24b820b1b8a01c207ecc67077101c6723825f00e103de10580df9afe361a062c90d074502de0e88512816b08440fd40ab948a115c3a5874904e60bfc13a8213121a0434422884b09f6119204bc14d0a5e080c26d809480db106403640719b7628fc723839680df327c51b84f306aa0a5c65b851e80db079c1008de880a314bc21380ec807328f415b84dc802306e429981b906d20dbc0dd400f947a003c037800f147e2914036829f0fea064c482822b012e115400880df0126291c49f8039146a01c40078a3f00da08ac522829f032600e43fa80df127e21742c183a900a215c44448395146d01c624f83b305120d441708583042213d44258051016e15c405a80ab04ca24ac12782ef00ea01c4114406f877e07bc51b406d948a11540f8400f80da037c0078a39148e024c008806f0ad60efc0628a4503f21644155814680db291c06f8093002201bc036885d148a28ec0fc88a109f101b62c88a370332003c04b8be105d6327c07780e901be28e45238093002201bc2b5893f1ad60efc0628a45127a07e4155814714763384256853118aa00346b9837101ee)))) (q (q (q (ReplayFast.packedGroup 6 0x5cc51f854700720154031822d000d014651a80011472291c51e8a33012233845f082eb18aa03b416e80e90a620e6c6b58a0d1cca0bfc21f83311c6635fc2828297196a0a3c1ac81c306ce09cc04782451d0e017408b87b30dee0d0472380a31bea106c15e853d0f1a2f2c0b985471ae605646c3809b0342001c030809e808f02445f082eb14721bdc3d98c5501da0b740748a33022e00045238297146a028c6fa8ce101ce13dc15282b90542011c1768531179639941cd86b70d061aec2a38d6b0446047c0048d7301421d3438b810d0e2a0acc1b88159193e0f140638191016608144dc82db093a10140288e8700ad027e13a89e50fea21744828409014a019c44180c30e3a029a003ca391caa018c089823b036e001c0d9874f0af1026e51c82e90aca08ca02ace47037a015202bcdbd1afe0fe46e28ddd085a0e1405c8243091e005401d809b0272015c7194091806a157415583e4806f118c7238ddd006e0962047c49904a6057a045ca450116154a038c905052501960098a4680c70f2c0c980d104ad01566b58e871bea327c28f82db0a5a01441a383791b8d0136523854108fa0672015c9ef007d00a67198dc500e2105c1d98108802700a40094025947232d414b83bc8023084c17040018022291c0008a3d07d211f413681db030100465228a350022090451e4011947a29140008025148e09cc0088583040211f4155814702d200ac5228001148e11f410082ab028e07ea015c2f90422059451f4011948a0004012804d147e004451e87f5148e058c4828a350876160c1f5802b0a560aac072814707ba12fa026c001148e10340ec81db01f628f2008c025000200440268001002202dc523404d947e27940b18a470306219c0264011804a28e437b8063148a004402a82de80c728fc4f2849b05f501565228001148e10340ec81db056e28f2026ca3100ca16843bc8304805711741588430804b29145208a350876082451e4011887628d2002c3d70515000651a8001073628f2000ca470002004451e8a45146a291c0008005093e022c0854011947e16440ea81d7147a09b2002ca450661000651e8ce11ad6315408c828f196a28e414b835903861bdc5228a47093e3a1c0028dd101d62904719800114662f7c3da80ed05ba03a42988367002228fc6de81eb01be07a41be80f71bb637b40b3802b002228fc0f58dd11ad6338462a8119148a001451c80eb00022f7c07682dd01d214c46de8a4701be03dc6ed8ded05f235cc51987b51c661bdc11880631afe338408c828f196a28e414b8359038603b416e80e90a620d9c6de81e91ba228fc0f5837d02ce361c0d0812d02ee39942bb80248057391c23480f305ca00ac00184771cca15dc112841c80572914523845709e20be451987b50b5e127c7438e65061900966fa8286802328e4522800501d6000451987b5148e290412282730dee127c482826913ca1fd40c58187002228e451987b5148e16bc144849f05f20994193845b08be0b0c15f85c500990046008846908de03cc1ed82e503ea0b9c052809f05920944047871d00aa0a0a008ca410462003c0124001948e28d4122849f00ba00d41d982a901a600041d9805d14820a2424f84570fea0b3c179814f07d2100400780ee800328fc2c882f9012215f419a8265096a004423f835f064200040a7802b01b20f02077c9a104e103ae5228a350661037e2a38c9f195103660d1823b0469028e50582c4812310fc06c408b88ba290452381f109aa07940bd405b93721012029ca4705f20882023c0ed02e613dc5e54025948227941f783b504a900166708005008e29047198a3d148e28d452283531462243412285a104e601ac5e4826b051e315404b82dd069e35ac0e181f3093e39947438e470f26374423e858b07d2042c0bf81811bea0adc51c80e9001a008c0cf8531014235cc253847706e20564012832e808f291451a8330800b001451e402594621e4c2a780f5089e0cda002ca31148e1e4c51a800507da290410d80df05f2009451c85510a3209b2012ca310f2628d4523800507da290410d80df0b42016c3d98025148a291c1f68a310f26037c22e81f1093e2914154804704760bfc144843501d5011e1d98a4705f20e2c02e8a4506660ac4212808b07810096519844d0636028a002ca31148e168427b86f71472129438086ff027a1e4c1028305049208fc0298a310b4213dc09e8a470dee28e425286ff0e0208141828249047e243451a8793039a011c5208091004a06ac0cb831b07a20f5c1df83b50fd60b5408e84150e1e08f40d480050a02074a048ca410e0228c409d81950396087c16a4053947e153c251844f074d009651c8a33004a0ecc126809100a5037e5208a31147e05142a781ad089d036e1088144814709140514025947228cc02e83b30049022648f890111e9009651984a5004a052409e82b880c700ec00b8233019e04a40ee8365095612c2030c0df0749017e00b803b04fa27b409440498796064c529404781120d94253403d997e05cc1688520803f007c00e80da807700ec01e8232802f011c0248232802b005400b80da80af28fc27881c6809b004c523403984ee35d2009c013049e28f40ea81d701f5004e51e804d14721ed4127813d03f206ec17f822b0426017c51f80130ada00e411889f7069626144b884490146) (ReplayFast.packedGroup 6 0x3ec07f8a3f0fea279451a8a3d020729141f68583034e0f6c2374101948e28f42c18101045607e2080ca4501f603fc51f87f5120a27940fa8211020207ea027c1ef040a28fc3fa890513ca28e40fa8405075203c4086804f064a1b0c4b2897304e1040612f81f881ff03fc5234009920a1fd400440ff947a29140fc82b10556051c2c840fb948228d41f68a3c804f0dac1c687ef06ee009c1088394818b053406280fc81db37440f58516803f146c00f80e4818b2f2c0628be080bb13fc10e805c81070d9404140998956026201ecbdf01da00f451940f5853e115401940f385b60392077c14d0689036e06d834480df09fc03740eb9242111a072c1a5067901b628a839300aa055402680d501b2395c21b806d0865022e14f8032803f007c00b848880a30354028808a817707ac05d40df85f2099202bc36d00ae10ca040c14b025635d404040db81fa0bac19c40d99cbe130a028ce5d00a1035672e84c281a335d41b840559cca015202dc1e900b5030e2b4837c817b07dc1be40bb83ee0dfa05cc207074902de1038dc6811b02f451e40858dee02e203dc30b011901060208be080d728fc4f28863044d00460088a3c80af0ff42484011946a0fb405d8a45148e004426a81f88023004452087f5146e28c42a7805700d61e4c2d08917056a28e429e81710d060c041ce81f90456160c042406b8176291452381db03b20adc0f8855880af28ec05d8a4703b607641364011948a28d406880bb148e015c00884d503f1004651d8a310b4228dc3c980bb027a0ae45068a0b121a28e41a0853d0f6612f4342868307ae0fb408f8205148201ac3f584550aee00440dc8215036a030c48e884f03c6001202bc0d119c235ac5e4826b146e28ec0a682dd00ae070c5238a3f05f207ac6e88e6514621e4c6de80bb121a168405b853106ce07a41f68a411c6607e411582ad05620aac26a806b1bea0bd451c80f7037211dc03d8e4704ca003c104823f0239034652380bb03b2076c15b81f8805b00b415b40cd9ba207ac210402d805a11a2063cdd102e9030622a859c8027004c65f408d893e0234081400980ce002205dca35148a02ec21d82e10ab102ee51b8a31148207ec2c880da817327dc32c87b30b0d02de64f83d280d728c427d806b07c21522059ca3b0f660b5a058c38d067d02b61d082fc815707ac27f40a79396112204fc1f91479026e51c80bb08f2194c1114097948a115423a40659c760192048c0630726085c723408f9bc637941fe837b116a07040608342800328f451a800114820fb201fc223007e101c165408b809a055203dc37d0842131c18440619c720182038c16f072101960b78e4e80c712dc1c84061896e393a02ecddd1bdd016e6ed83828017002c1ac4057851e0d3a02ace8704cd014674381ec809b3a1c0f04039914e02c201bc2e5147100a61418a3a804b0a1451e4013812e05ca000c001148900261fd8452800f07a41bf400180020bbc51e400180022912002ca390dee0c4a000ca35000a291c0008a3d07da080426a84a5011500060008005061e03242568a47146a28e41a0853b037e134c37b87b313ee28cc1eb80bb0aca09841838a3d018602443f882bd0e2e1c4c2c183ed09ad001651a8a3d000a115c0008a4707360cc40f98245009a08ac51f827913ca1fd442e890507b607d2002ca3d146a000451c8a470dee00242d780050002002451c87b30dee28f40518a0d048a09cc00386850d6e1a0c35d86a7023e088c1a582a7021a12ac480842301aa0a2414e40078002002451c8a47146a09cc0388a3d0b5e01940978091141a1ecc2b686f70682391c0518df5015a106c15e8bcb0f1a09741748d7f073635ac0488ce114720a5c65a8c5502320a3c1ac81c305ba03a429883670a0a15a47438dbd0a6e001c0d08d871ae6151c64f8ca8800b15d4434886b000a004c048812e801328e43d986f700020d0451e8a35014637d45198be1022e0bac01c80cd15ba16dc2da85a119c22f2c62a812104ba05cc16e828d004a151c0508e8700521adc34186bb0446047c10280091cca0e6c3a3874d021a026c6b58d7306e205646bf803700b6063a01bcce11466045c5f08a391796097462a81730a8e35cc6c381a105d60b741468025052e28fc6de80f71b8a37742168c9f070a02e4059839f048500a601c8add14721bdc3d98a35019a106c0008e8717c20bac2d08bcb04ba0b74519811718aa05cc1468025024233842a380a1099228f402e8a47068237d4732839b006e35ac6bf892113ea35cc2828d87007e056411981a100c200a442e84f9026900de5f082eb146a00e40668a390b422f2c12e82dd1466045c37b8add18aa05cc146802519c2151c0008a47147a0e6c6b58d7306e235fc6c380a3068201ec04d81a100c2048405081590f660b3420d8e471bea001a014ca3300ba28fc6de8037008a07140144047937207d201bca3300ba28fc6de80451b8a00a46ee8141070a00dc1d98106800f0e6c732805d048a023c13982ff066210fc7198007013d00e651e8a33146a291c22b804714720a5c65a8be105d60a3c1ac8a3d1466017451a81170002291c3d986f7068206f40518a0d05fe39941cd8091048a023c1398331087e35ac6708e330386315407682dd01d214c41b38d7f0a0a014435b82230e9602ac3a3810d04662f2c0b584050ad2)) (q (ReplayFast.packedGroup 6 0x391c6fa8c550f661bdc04a8025000e131c01980a501f601bc51d8a39014628f43d986f70796078c0338153000900ce1c7805502c2013406a8515099613fc07281e300ce0b6c1118215193e1d3448085990a3d00ae1578a40805328fc4828381040a019c10a40259c8e378c6f283fd11720db40678091193e023a009c0fb147601bc51c8a3d002e1a14341811f014a1bdc0098dbd120a0e0410280670429004e07d8a3b00de005c51c86f70d0a02943418a35147a115408f80131c6610ec0608485041a127c0e6846f05f2019c01683cf11f601f4188401381f628ec00080170d0a0294341833b17c233840378c6714721bdc06c834501d214c451a8a3d08aa022c6b5829701662f2c5198117196a004c2798c550016070c1b38e471bea0d043d981e309e2088c065874b0e9e02a41b6838d067e024200ccbcb193e023200bc06f147228f422a81f105560ac400b885d003228fa00ec4f3193e103a00cc1e3113622641ec8590802f03ec0378a3b147228f422a81f10dee00cc51e845501f628ec0378a3903e208ac0cc86f70f6600a43ca878d068200d407d8ce100de28ec0008c67147214f45e580ef01d214c462a8119029a0bb451a8a3d003206646b58367141a025437b87b300521e543c68e47014a37d41a08297196a35fc2828039120a24046de8049003a107c01584f305b610e401280e5017602ac26581cf071e01540b0804d01aa14541c48e33015a005c247403981f628ec0378a39147a006422a81f104562b7437b80a500ce23e201aca3f09be24143fa89e509f2011c0c840338066119c5204033947e019c27c402b81f628ec000806f14723154633853d1796025465a8c9f0a3d007651c842f0056166400e89ef0e9a276c06b89af070d006607d8ce100de28ec0008a390a7a2f2c62a86f70f6628d472380a51bea28f41a0820314662f8408b8039002e071400c885d147e36f40198d7f00a1006601c806f01f628e462a811919c214f45e5814d05da03bc0748531052e080c5198117196a2f8400984f3014202946fa8a3d010e38d402580871c6a00e403780fb147600041a08a390dee1ecc51a8c550232338429e8bcb029a0bb463380ef01d214c414b82031466045c65a8be1002613cc0508a3d006a016420d80a5008a00640c28485007e038c0918d7f00ba36f41958315063e04fc131807b05ed01766b584391bea03dc00384c7013202ac265807e809728fc6dd8295013e35fc16d80250096001c02e84c7099601fa043c0fb147601bc51c87b30dee00a451e809b00de28e407d8a3b0dee00043d98039038a0d0400b8c5519c214f45e582031466045c5f08a3d146a391c0528df5006635fc0288dbd010e13e404b409b947e24141f3871503c6088a043ca390dee019e0688a3880a3319c07780e90a6228e414b8cb5002613cc6b581d1087204640a682ed01420b8c05d80990156132c0e7838f00aa058402680d5071202b424782db193e02ba01cc0fb147600040378a3918aa0464670853d1796053417680ef01d214c414b82031466045c65a8be1002613cc05087b3057616d437b8a3d01ce28d472380a51bea0d045208e33007221744708869119e047c51f8dbd0136096c019874b1ad608cc64f804305b6024472b84771282250c0334039948203ec51d806f14721ecc37b8029147a03ac0378a39052e03ec6708a3b000214f45e582031466045c65a8be1002613cc63380ef01d214c46bf86f701ce1ecc15d85b51482315408c814d05da028451e805900521e543c68a35083602946fa8341008a00cc0288dbd120a00e40688a38807323ec40d82050136194c38a81af031200e44fa8895079100e63fa824b007226e41a686cc80a335ac21c80ef01d214c41178e33148211547238cb51472009404c80bb0156131c2658051093e078c1d9828909e20e84111835d0196123c3a58087016103ae51f890507ce1c540f1822281a3078c44f88a1079102460688537034a039405d80ab0121029651e857680df291451e806f07da28d2037c0fb1476290451e806f01d6042406481ef040a27943fa8905146a042c1088395085608242c1810308820292085c4a5065a13540fc4109947a12940f284d503e21562075c57302a207e415884d5030101be51f8a3d01d501b66de8a3f071a033c03785370872033428d84cb01da01b2083c9050b5e050c47b85f30261036607e822917c1015e02e8dd7099614541c9805502c2013406a805701b1040606484e08173147405c40ff9afe009205cc2e3053202e205ec0c308e602f2019c455053e00ca075c4550a8213540f840dd81ee10e4210851b0996375c06e407f9c8e071403f40dd89220372036c06100d9038650680ea81bb05e41c4806d80e201b2048c4c7099601fe1c7851500db015406a804d02c1014603685151caa0244028404b8a3a039414c851a807f0e64025807f088a05f407080dd008a06c401f8319022903d607a8a4481f728d407d84e31479027e64f80ae807f0444087820e807708ac04f4017947a28e401d8016805728e41c6802b0b31005e00b80cb046602fc01f4099996a28e46b580e50a360bc419f401380263152044c0370132102a021cc670a7202bc021811a807b00f4214841e802b364c00a82c706b5008651c80a70dee061c10280890a221a1409282391392008207dca470202) (ReplayFast.packedGroup 5 0x2e037800505f2005451e83b3000e08dc6fa80fb147600046bf849f1c6607ac6708c67193e04dc074853114720a5c65a800b02da02846e8822f017a131c10b82f918aa046451a8a3b0f661bdc194823f002e2f2c3c9890d0a7a06e40fe8583071a0b4c007801300760f7c29c80f90081005e0f58c67026e03a42988a39052e32d4005816d0142374411780bd098e053404a801387660be451c8289096a06641b183271ad6024c1dd806c800728f400c8a3d055e03ec51d806f14721ecc00a8003146616bc05386f7054a0ae43ca80171c6603ec51d806f1472005437b8001000628cc27782170b5e0ae43ca8c550232338406c82ed18ce0d140748531052e02cc5e58cb5012a00f427980a1146a28f400281eb1ba2004c51e8576802737d40108dbd075e35fc263822f04160334265806308aa015404581611ad6013421c80d50a36004a00cc2af1481005e02f8a38802703b4030400380062904029849e800f03ec51d8a390dee0e2c05484ab0e9e0982001c0fb147601bc51c80150dee00040738ce1000a02cc06c8a3d022e08dc10b80c9014637d41d98c67068a03a42988c5502320bb45e58a390cb20be40f58dd1146a1ecc37b8297196a127c2be80070512063425a81c101420d4407a80931ad60edc0ee83c903a21d2c1198987130625b44f980c30026043406681ff099602fc0bc800300d200c46bf8439002e2f842d7850d0c061b1448f86e509cd005e5e5833f003202dc076807100aa058402680d500c2019471980c70876121419181c8802b001424f8e4705f207ac07d8a3b000201bc51c8a351ba20a5c65a800b0f661bdc6708a3d0ae611bc22a82890aee00bc0458df51ad6070c1f681f903f6037c5208015005a003464f80d30106008c09b8a3317be0b6425380e9011203f46bf83270a62005c15180bd1b7a037200bca330512127c17c836d08ee06341b2850d03be091a009c1d101ee0b8c6de81a501e2041c2aa4007860613ca002c0fb147601bc0028a3d000e0abc520400794721ecc37b8659044606fc26980e10682028c064830f0202043410283d7095a041404287fd112a04ca002ca45014a28f403780fb147628e437b80170d0a1a0c08f8029147a00ac07d8a3b000201bc51c8a3d002e11543428683023e029437b81f10076031400280fb00de28e414b8cb519c20072002c0051b7a019c27c400581f628ec0378a39147a005c05286850d06047c009803b15ba1bdc0028bcb121a019c47c400581f628ec000806f147228d451e801708aa022c6b58ce118ce02943428683023e004c01d80c5068a03a429880f7052e32d400581c306ce0fb47198a0d0146))) (q (q (ReplayFast.packedGroup 4 0x3ec51d806f000628e437b80e7147a00345f08c9f001500360f78a3f147228ec37b827b09de218c0838576801703ec51d800100de000c00581171472315408c8ce103de001c5e5814d05da03bc0748531014228f46dd8005146a32d402180ff052e38cc51f89e50fea07bc4828dbb1ba2319c02d800d01920efc10280f1072a0274104400d876636ec51f8dd11c8e127c14485770332009c6fa8d6b0102131c00f8056801728fc4f287f503de241403b83e30a9a218c128807509d9001e51d853d00d60f5a001ca35001628d40038a3d000603ec51d800100de28e45ef80fd052e32d467084f3193e103a001c3ed0006127a005ca41147a0fb2001c0fb19c201bc51d800118ce001c5ef80db01d214c400a800315ba282c5068d7f045e28e462a811901fa0bb40508539146608c451e8659000a0be451a87b30dee0a5c65a8329193e002c28f804318f231ec26c801b17961ba40cd853d01261a8c18e82c0801708fc0f58dd1017a38cc10b82db0172147406681670aee37d42658063001e066402a8d6b02c2013406a806101da007c05b8dbd091e1fd420a8232800f28d40038a3d07d9001e07d8a3b00de28e400080150cb2001417c8c55023228d43d986f7052e32d46338ce1147a0ecc003800b001a13cc1968c9f0956103c039838d05a5) (ReplayFast.packedGroup 3 0xa5c65a8ce1000213cc64f840e8003000c07d8a3b00de28e4000800b146628f40f187b30dee00dc0f78a3b0192081451f89e5001e06640048582800300140378a3901f628ec0008a3d03c61ecc37b800b146600dc5ef8c550232338400181ef000e2f2c0a682ed01de03a429880a11c6636ec51f8dd1146a0a5c65a8e470aee06646fa8d6b01ee016c64f84c7008603cc02b400b81f628ec000806f146a00140018a3d001628340f7800d0192081451c81e3147e27943fa80a3120a1ecc37b800f033210542c1804f0432218c1eb400d947e27943fa8905093e034c0cc81f9045600b405a81030b060f9c03c83948017)) (q (ReplayFast.packedGroup 1 0x28dc0008a3d146a0044522829f08820b7a000ca45147a28d40008a4108760822000c001146a28f421d8208800303ec0378a39000607bc0038bcb029a) (ReplayFast.packedGroup 0 0x148e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040008006000000090000000000004000084008000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040008006000000090000000000004000084008000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040008006000000090000000000004000084008000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 87, 98, 103, 122, 172, 175, 205, 206, 219, 234, 242] 0x4040008006000000090000000000004000084008000000010040000000000 hsat ?_ (by rfl)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j6.mp hpred)

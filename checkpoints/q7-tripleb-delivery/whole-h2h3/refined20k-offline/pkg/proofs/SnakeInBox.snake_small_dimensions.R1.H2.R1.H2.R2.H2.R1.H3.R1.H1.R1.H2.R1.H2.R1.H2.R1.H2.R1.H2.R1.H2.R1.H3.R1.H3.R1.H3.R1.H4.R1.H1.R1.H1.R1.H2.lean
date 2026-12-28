import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xcbd9031e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19222424809)) (.fork (leaf 0x1762744d81b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4888f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x128820)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x17e2dc578a7)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11562326a)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca31452865)) (.fork (leaf 0x14624c41803) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12589a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xde19c27847)) (.fork (leaf 0x17e2844f81f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf25dd256)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xbcd722e2)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13a8c4)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1dc33837) (leaf 0x140850))) (.fork (.fork (leaf 0xce12423843) (leaf 0x123816)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x153876))) (.fork (.fork (leaf 0x10915f) (leaf 0x105e04262)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224446889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeadce252)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11a804)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x11c63126e)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x15a2744688b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb836e)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba3344e88d)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x110619430)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x6b056)) (.fork (leaf 0x1722644b889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfadee25c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc4581300)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x10a16f) (leaf 0x12be50278)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ea1d432855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x122814)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xba1540e815)) (.fork (leaf 0x1422744d81d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x102dfe3fa)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63cc69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe75c738c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235c6a8d3)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11862926c)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1922a444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdd5b324a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x20238440861)) (.fork (leaf 0x17e27c4781f) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10de14266)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x4e01c)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12d8aa)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13b8c6)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea39471865)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd212422809) (leaf 0x124818)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x620bc1682b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x108e0a264)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee5d53a8)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb7d68236)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x139842)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744680d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c4f897)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1358ba)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12f82e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x12fe5827a)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 2 2 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1d439855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcdd94242)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xda1341680d)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x101dfc260)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4688b1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe65c5388)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3946a8c5)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x116e2626c)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15224444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdc5b124a)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b3))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10ce12266)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf45e1258)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x11d88a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x125e44274)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 33 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd55a3246)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15a29416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x107607262)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a22c448889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x106151) (leaf 0xecdd2254)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb5d64234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x11e635270)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe0dba372)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de33c5788f)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11161b434)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22644a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfbdf03de)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc658523e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x12de54278)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd1d9c244)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x152874))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x103e003fe)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224447889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1298a2)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb1d5c2b6)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11a62d26e)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13623c45883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xdedb624c)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023e440879)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x134838)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x5a034)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf8dea25a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc2d7e23c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x129e4c276)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3b472865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd8daa248)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f89b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619431823) (leaf 0x109e0c416)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2744a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf05d9256)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb9d6c236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x12263d272)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e2444788b) (leaf 0x1458da))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe3dc024e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f636c5d89b)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11462126a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfedf63ea)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc9d8c240)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13e8cc)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21d439855) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x121892)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xba1340e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x150870))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x130830)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4778e9)) (.fork (leaf 0x15e27c4788b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe5dc4250)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f63cc5d8b3)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13683c)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xba16c2684b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1338b6)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c470881)) (.fork (leaf 0x16a2744a815) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c8a8)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xbdd742e6)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x125643274)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d6394718a3)) (.fork (leaf 0x106a0b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd45a1246)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2744681d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10c15f) (leaf 0x106605262)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12a824)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb4d62234)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1388c0)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe05b9370)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x17e2bc4f88f)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110e1a432)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x79072)) (.fork (leaf 0x1422644a889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfb5ef3dc)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11f80e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12ce52278)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd0d9a244)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1035ff3fc)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x11218f) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe7dc838e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb0d5a2b2)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13783e)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f63b4758cb)) (.fork (leaf 0x13623445883) (leaf 0x143856))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12681c)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10e615266)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xf7de825a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11e80c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x128e4a276)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca38c52865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141852))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd7da8248)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4d897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10960b414)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b826)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb8d6a236)) (leaf 0x1101a7)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12163b272)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10e18d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x14227c4e89b)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x113e2026a)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d88b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfe5f525e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x120810)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x130e5a27a)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ea1d439865) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xced96242)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744d895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1025fd3f8)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e27c4780f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xe6dc638a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1a233c668cb)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11762744c)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239464869)) (.fork (leaf 0x15226444809) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10d613266)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf55e3258)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbfd782ee)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x126e46274)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d2394718a5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd5da4346)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x132834)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x112a23)) (.fork (leaf 0x13625449883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeddd4254)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb6d66234)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11f637270)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12789e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba3544e895)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x111e1c436)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22844c889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfcdf225c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc758723e)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13d8ca)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd259d338)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1318b2)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe9dcc252)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x105169) (leaf 0x11b62f26e)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13a2444688b) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdf5b736c)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023fc4087f)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10fe18268)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5d03a)) (.fork (leaf 0x13225c4a889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12e82c)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc357f2fc)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x13c848)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(bitC h 51 0 2 (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da39462865)) (.fork (leaf 0x14622c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd9dac248)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xda19426845)) (.fork (leaf 0x17e2844f897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10a60d418)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16a2744c895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf15db256)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbbd702de)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12363f272)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2444788b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe45c124e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1da394568a5)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x114e2226a)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xff5f73ec)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcad8e240)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13365f27c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x10ca17) (leaf 0x121812)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1005f93f0)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1288a0)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1722dc5a8b3)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x115623444)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18624c41803) (leaf 0x142854))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdb5af24a)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xa213c2684b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x133836)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023e470881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12c828)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xbd5732e4)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x124e42274)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x123896)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1422741081d)) (.fork (leaf 0x13a2544681d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x10aa13) (leaf 0x105e04406)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a224446889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xeb5cf252)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb4561234)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x138840)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19a2744688b) (leaf 0x146685286))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe05b924c)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1da3345688d)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x110e1a268)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x73066)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfb5ef25c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc4d82302)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x12c651278)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39867) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x122894)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13a2540e815)) (.fork (leaf 0x13a26c4a81d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1035ff260)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x14785e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe7dc8250)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63cc758e3)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x118e2a26c)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3b47586b)) (.fork (leaf 0x11e23445883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdd5b3364)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xea1cc32863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10de14426)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf75e725a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x128649276)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x124898)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10960b264)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13a2644a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb8569236)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1398c2)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe37a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee35c5b897)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x11361f26a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x11620c05803)) (.fork (leaf 0x13e2744d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12f8ae)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc8589310)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13065927a)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xce595242)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x10f19b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1025fd260)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe6dc6250)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be35c678c7)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11762726c)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19224444809) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdc5b1360)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba16c2a853)) (.fork (leaf 0x13e25c4781f) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10ce12422)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x85)) (.fork (leaf 0x16e27c4c897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf4de2258)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbf57723a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x126645274)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac71863)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x107147) (leaf 0xd5da4246)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10760740c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x149862))) (.fork (.fork (leaf 0x10c151) (leaf 0xed5d3254)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb6565234)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x11ee36270)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x148689288))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12781e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x17a2d44e895)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x111e1c268)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2402803004003004)) (.fork (leaf 0x1722844c889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfc5f13e0)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc6d8623e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x13d84a)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xee1cc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd1d9c336)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744a81d) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x131832)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16224447889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe95cb252)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb255d2b8)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x11ae2e26e)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xdf5b724c)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023f44087d)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xea19422825) (leaf 0x1348b8)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf95eb25a)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12a64d276)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 20 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da394628a5)) (.fork (leaf 0x12622c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd95ab248)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x20230440841)) (.fork (leaf 0x14227c4d81f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10a60d264)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf0dda256)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba56d236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x122e3e272)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23bc758af)) (.fork (leaf 0x15e2444788b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17a2d4568a5)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114621440)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x12222408809)) (.fork (leaf 0x1762744d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xff5f725e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xca58d240)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x132e5e27c)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1d439865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xcd593242)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1308b0)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4748b1)) (.fork (leaf 0x19e27c4788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe65c5250)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba354668c5)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1368bc)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdbdb035e)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe16c2784b)) (.fork (leaf 0x13e26c4781f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10c611266)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x20238460881)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf3de0258)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x11d80a)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x125643484)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 33 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xd4da2246)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xda19416825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x106e06262)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x12a8a4)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb5563234)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x11de34270)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744888d) (leaf 0x144858))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe0dba24c)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be33c4f88f)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11161b268)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2102202402803004)) (.fork (leaf 0x1722644a889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfbdf025c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11f88e)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12d653278)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1dc39867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd159b244)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x13a26c4681d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x103e00260)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x129822)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xb155b2b4)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1378be)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1f63b47586b)) (.fork (leaf 0x19623445883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x12689c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c440871)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10e615428)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf85e925a)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x12964b276)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239452865)) (.fork (leaf 0x1021fc3785f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd85a9248)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227c4d88f) (leaf 0x15687c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x109e0c264)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16a2744a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12b8a6)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb956b236)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x121e3c272)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da394668ad)) (.fork (leaf 0x10f18d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x17e2ec4f89b)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x113e2043e)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfedf625e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x120890)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13165b27a)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xcf597242)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x420740c815)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x102dfe260)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe75c7250)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de3ac678cb)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x117e2826c)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d239454869)) (.fork (leaf 0x19226444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdcdb2362)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b9))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10d613424)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x87)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf5de4258)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xc05792f0)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13b846)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239471865)) (.fork (leaf 0xf61cc3585b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd65a5348)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xee19c1b827)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1328b4)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16626c49883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee5d5254)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11b806)) (leaf 0x34c3985b0ae15029c43026)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11fe38270)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744680d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe25bd24e)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3545a895)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x13583a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22e44c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfcdf23e2)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xc758730c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x12f65727a)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 31 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 36 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd2d9e33a)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1422744681d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x10815f) (leaf 0x105603262)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224446889) (leaf 0x148860))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea5cd252)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb355f2bc)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x11be3026e)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a2444688b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xdfdb824c)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x17a2b44e88d)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110619268)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x6a054)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12e8ac)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc3d802fe)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13c8c8)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da39452865)) (.fork (leaf 0x18622c41803) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12581a)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xea1942a845)) (.fork (leaf 0x17e2844f88f) (leaf 0x15787e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10ae0e264)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2744c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf1ddc256)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xbc5712e0)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13a844)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe45c1380)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3945a8a5)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114e22442)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xffdf825e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xcb58f240)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13365f4bc)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34140c78d0681cf039c46942f38d6a2372177c1790df21eca070c8d3122a0382176c2e51295020e04188d285d730fc62842e9993e063465042e39a4a0b8a173c67911b50b3e1678d2e85c70b3c69642e191aa1ad446a85d30276174216fc6c50bf217c216ec5f90bfa23c216dccd7071a336216ccd190822346a16ac76712d21d92167cd29032e34aa166c70502d9066e0cd88d68597042c09e817885931db43b788f0858f174446a42c58ffe237c15742c396b2078c5ad42c1916a237214ec29d11bd020e04188db09b6238215fc8d50d6a0ade46a846d10ea174203ec07d098e237a15ac35f06ce019c1c4816e8487092c12142b182660dda0cac19511ad0ab634582a885571adc35e88f085531dc43b58178854f14b4468429b8fa60a6a151c2b9057605a214ec2850f5e0a6e3eb81788533235c42985ec8487090c0b4429391b6106c040c08103a50a4620d841d0ce90a3e07580ed02dd0a36451889707f90a2e3c7879302d9077646d81dd125e0762108c4c304220bf4468428591be1eac0b187ae84ff0a5c14e816e84fb351c6ab420b84162ef2137c20b177509b61058bb884d7082c5db426984162ed20d9c1b3159d099e0d98acc84cb06cc565426383662b22130c1b3158d04de09b8ac084bf04dc55f425b826e2af212cc1371575095e09b8ab8837306e4551423f83722a8211cc1b9153d08de0dc8a9c846b06e454d423380162a4a118c1fd147508be0fe8a38845b07f451b422b83fa28d2114c1c7143107be0f78a08844f07bc50341f183e227ea101c1f113f1070e4f5820303862772110c20313b1086e46785b0842f233c2484215919611ca08fc8c9023d084626384c30421084e46b85f312d217c2108c8d1007a02e2107c5f70b32175a106c0e111a5082e5d880011765082655285a1154d081e33e867f0d021a0c0bc87890f1623c20c8c19111ad07ce138803504f1074646a85d712be17520e6ca111426071626288d883732a5c0c28a98826f2ad455b8135826a16b446d813711c504d646b813511c506d65528929154d06ce561818b158906c628088dc81a72a0c5408a551246295a005c00b14fa29b2005c20701a607f451e81fb145e07cc50f81ef141e06d40d981b9038a07340d8800b1aaa354c4cf400b801626b20d8c1b1137507360e689c4838b07144e941b98372278a0d9c1b313e506d60e88a0081a707f40fd81c703de07c45288a53147e290451d8a2b145a288450d8a0913f6034c0e181b513b627744eb89cb015a2722069c9eb13ca034c469420783fa07ec0e38a6714d2295452b8205149a28ec5168a191422244c509420594ae295451f891d1481080e10189c702fe2722101c1b5139507f65188189146507ee0e381f31439071e0fd81fd038e070c0da89ed13de279c4ed89dd13ae272c05589c883fb07c44fe41fb83de282a0f9c1f303e207444ff41f383de28320f8c9f5000627da0f7ca03030628120e8c1b3038e27c20d9c1b9036627820dcc1c5037227420e2c1cd038a270a0e6c1cd03a2354c6a8899c83a3002c4d541cd836226e20e3c1b30386277a0d9c1b90366273a0dcc1c5037227020e2c1c5038e35446a7899a838f002c4d441c5836226da0e1c1b3036a27320d9c1b9036626fa0dcc1b90386353c6a689988387002c4d341b9836226d20dac1b3137a06d40dc8d4b1a9226520dcc00b134506d60d889b0836706cc0da8d4d1a96265a0dac00b134906ce4d981b1919a26ba005c8c913410026004895d00150666004895b0015065e00489590015063e00489570015063600489510015001e004893b001500160028901000d062e00288ff000d062600288fd000d000e00288fb000d000600088f90005061600088f70005060e00088f5000505fe00088f3000505e646788cb11d905be46688c911d505b646588cf11d105a646488cd11cd059e45f800a82cb222400541638e26001a0b0c70f000d057e384800682931b9400141478dc2002a0a2c6db0015050e2e5800682831724003413f8b8e001a09ec5c3000d04ee2e08006827316fc00341258b7a001a08ac5bb000d04462dc8006821f161c001410d89de001a085c4eb000d04262748006820f139c003410589ca001a081c4df000d0406257800281ff12b400140db8952001a06cc4a7000d035e252800681a3128c00340cb8942001a063c49f000d030e24e80068183126c00340b58932001a059c497000d02c622b8002815b115400140ab88a6000a053c00708a2001204cc007089e0012049c007089a0012048c00708960012047c00708920012046c007088e0012045c003088a0002044c00308860002043c00308820002042c003087e000203dc003087a000203cc0030876000203bc427001101d61f1800880e70ca40044071846a0012037c22f000901b6103800880d705240024069828a0012033c143000901960a0800480c704fc00240618272001202fc11100010176087800080b7024400240598112001202bc087000901460398000809301a4002403780ca001201ac063000900a60308004804f0174002402580b60012011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xbdc685426f84de33fc1fa8cf484df0bdc684426d84da0c6464e426d85d232a2135c26b0632326a135c2e9194d09961328319192d09961748ca284c7098c13283e717b509961fc8be884c70fdc5fb425b84b6098c1f38bd884c70fe45f3425b87ee2fd212cc25904b60f9c5eb425b87f22f9212cc3f717e508de11b825907ce2f5212cc3f917c508de1fb8bf08417082c11b8409174108de1fd8bae845709bc1158409173d08ae1fd8bac844f09b411384091739089e1fd8baa844309ac1108409173508861fd8ba88407080c13281f1155a096a101cad115ad07360e6826304b208dc55541cd95a22b52024c22b00920734113820304420ffa237c46f007a234224fcc8905fe321a199c81711c10cae3ea87d106560a6a0c1c183096a12c2089c1850666046408943bb91aa17ec1dd404f8096235c02788810bd50c8646884fb0641083e10788d487fb2364327896f0c99052e0c5838b0252067c08d814a81cb23941fe894e81c3038407242df85be235a24ec5ed11ad126e2f988d689330ff447244978cee236a248c67311b5123e32588d8891b192446c448b8c9e2362243c67511b5001e00386e2890b17bc46b44818be2235a23fc5d911a911ee00086ec831f063c4454197832e22ba21ac0050e3906660cc8434817b02f446844798a52234223ac52711a111ce29588d088bf0624278445b8f62237a22cc7cd11c1115e3e388e088ab1f3c47044538f5a237a10dc135043511463d788de889f000c255418d831a207a226c185022502ee05d88d0817f02fc468402b82fe00aa1c0c38111c50dfe1bf88e28327064c46b417382e623520bac17511a905de0bb88d4889704d446785ae889306142c741d783ae236a0ecc1d911b507560ea88da83b7076c46d44478baa2352222c5d711a9110e2e888d488831f2c470443f8f8a238221ec64711b1037e06f88d281bb03744694439830612c211cc6a711b900260048438845b235443a85d483e308e41168a8b151a2a0c54080d3087a08b454580d3151a29b45388a5b03e228fc0d88a40887b23440798a6b14e2296c0f88a3f013e2902116c22d14d90c56633831518d105c60b888d48877028c0508168886f234435784c3054d0c0e18187f105c9066e30e829a824f235c093819f033510ce58285ff160d0ce619c816881c7038c469442d82fe1c8c244845a87ff0ffc4f4422d845a29d216cc2d91a3d0f8616c8d1c839b073450a404987c2289201cc039009209ca213c8df0dfa20043d5442591b21304210c8d90d02192a14fcc21053e308a20fcb590d0a2d6a20ec8d90cfe1664327441791b2236c33f864f022219da209cc670fb231a2037c27100de09ca207c60d036e05e4206c00502dd10265cb81b5172910165b38b6916b22d6c5a68939168902e66108773184502de46880b9123202da1e8c3d111c51006099837e86f709e448282748467236c0ed81d306fe01641ab405580aa234a117c1b50d92235c46983d700a60642114c131025e236c36488d6840b1f543e888f0840323843e68707036507f610c838906c507ee10e840b06bd071e1e98151076106e645c8474836b237446982010da6235a0d9c37b11c504de0bf845a818b2364327897f0c9502962cb8646801706d420081b3026e07bc55981b9045e08a400581c703f607f45498a95040a03145208a3f15062a045088a13014a143446840c5943228b41198a3f1502288406288d2846728ec5148a39149e298c5368a78845308a4524823301a6297a117c23301a608bc5318a7b00162a52200cad115b506d65778aed08022b740da8ade880307bc557825f04ce08fe5688ad883df08fc200822d14f607bc1178a6488032a441168a7514d908b60f78a6114be08140f8c1c3148907be0e182291495070e1168401080a07bc0f883ff038510160e68a1688030f8451343ff91a6279402a89e687f72e8c0038ba487f32f740028bde87ef2fac1248bec8633234c649831919290fd667883c119e50b6616c8d1b081a346216cc2d911c90fb669b81991a7108c669f80091a8108be1148a4f04620f840fd8a2a845308bc1f681cd04510fb61f08a28839b284446c8a13039a01f446843e791c22f3c3838bd083a7074c46d43e5865a0ad21f1c59f0c8d0f86510808314450f765408a8307ab16042be8178878b306c6168c2f1842308c60a894918190f0e0bc818902dd0eee23385d887731ff43fb88f0875f1a0433f82a8875b1dd41ce43a390f221ac432439f8c9a23621cec77b02f10e6e390886f10c90e3e66b838f19b1036e46b85ed0726036c0bc438387061a3416443998f52237a1cbc64511b10e4e46b8329022a17b21c1c6910d2a0aa21bec2a5054205ba1bccb5916b61a6446c4377904620940b643758ba623521b9c6af0d5a1acc46888d5007602ea1b8c13103a50db6395872f02d90d6604b88d280ab123c02a88d686af0e241c5816e869b237c3d789890f610d263d588de868f1f943f4817886630a6c3d8432b8c0e23c2194c5eb11ad0c9e1c5811b06c50c961c5811b06c90c8e46d812b03ca0752190c4b90a510c7e30d861711e10c7630c861f11e10b6668c8d1b05b2226446f43158fc61f7c0bc43118f922382186cb0b1641039607288d286131a9c46e43058f66237a17cc7cf12e61f32085c8d10216041c293419591ae066c496819485ef)) (q (ReplayFast.packedGroup 6 0x17ce21888e5116a2372133c333101e0bb2005c20904ce17fc57885f90be6002a2ffc203001517e60d38adc8aab32ac1a28cac84132a945538555041223622aac11d11a909f64718cfd0aaa1782024c5f9009211bc13e45f991aa09f401f80488be707c40f7453b8a76237a2f8c3cd076112062198ade82c7235c2d486050901057e0b1815f08b103fe54180f3150102b607f80ad02d915062a088da805f00bc01545ef91be087c26183488bdb25b418245eb8bb225ac19c4043805a010c01545e5879e0ec22f0c88111ad0ce646c867f0671176646c867f0b3a0e7a09ec43d027a123a183c307100a237a2ebc0330055034606c80d108e9175625d843c8ba7235c2fb85a9042517461e887608b9f23542fb8599041e258c23f45cd8bee05e227bccd109ee154c66e8cdf05b6331c66545cb8dde11ea2e4cccb19b5171e58281ad160d17165ac868716b5170e5878b110b8310cc57983e68b7f236434084c1038516f646c86b70cfa0ff20e6cc4918b631b20e1c8d9091a25ec24740d38386034c0e645bb84fa00f402445b9980230522dbcb050c2a2c1a0d3cb05034e2c1a2dac7710a9116c647181b312820dfa2d7c8d50b32185422245ad9976332a2d3c23f0461168e582860d160d163e5978b368b1b235c46d85a9090204fc173458b91ae236c2d48497027e12022c4cb590d122d6a1a3cc67068e31a2084c30502120d221ecc6f308f509461ec88d6849b094412681688b0f1d844c587628b0b2c143028b068b0701140c9457791c6332416d84f1199e33742a945658aca23822bacbbf043e2f021c2c387070915ce37e88428ae32d643498b5a8adf0a3c05d456b8cfa15aa2b6c377073515ae34188f08ad3317c638456798e231fa061c091011a030c06d45658abe0a6c220407580ea23ba2b1c2a902f2158638187668abf23844b984cf08a9157622180cb0889156e435887311e108b6116897b06e9156665f8557999e33722aaccfb07b233f22a9c4af06320b3c258823f05c608c21c2c38511dd154638286f5104611ea2a7c68102f11536340845e87930f24471454b966e2d322a4c5451316151e24188810ec5151624188810ec1150e25d843887930e141e4837e8a831a04267848688ab238414d81790e06115225bc4b7087114fe46d85a90cfe125a29ec1430272125a177c8df053a0a6c26082ee8a770a6c0bc86f908b514e646f86fd11420d2229bc4bb09191046451841111bd041e21e8107073d14d63c0877d11e114c635683088137026c04e8168873b0e7434986970a610e7634786970d321a4c1ce88f08a631dfc0bc452f876e00ec138452d826e05b2295c463026d14a60a98168868b20ac472834511c5149e0a6844c8a4709cc49e827686731674246410d91be1304247810d08a107160e288d0866f0cdc19c451f805e02740a7802a8a3b06f428dc1bb02d104b6096844c8a2f0d0c1a08168833f067c0d1816e8a2b00c40ac802a86170c2c40088de8a0f094c12a81688a0b1c1423d450399723332132ccaf19160992280cc6b18f513e66238c5c895b311c62c44ab984a30e2254c2211821129e5fe8c1087f72ff460b43f787f60fda252cb5f16e9128e5af8b7a89430f0c5a4449396662d22207cb33169d09861308b20846b08d457e440995c62bf21fcc23515ed0f9e5718af684d308dc2048c26846f08841fc8c1284430f9c110823704d22f1a1f3c3e717fd08862078221095a2e32207c3f509562dda1fac3ed09522d821f6c3c3094e2d2a1e1c3c3094a2cd21e1c26109462c8a130c25709422c3212bc23504c22be211ac257046a2b92152c2a50ef21e0c15083c287bf18140d7840e85ef22b42db425f9176124a090c3df0241070e0e1825e839b070c53881cd07ea2a2212bc1c304ae0fb453942d985ee0b6225ec2f7097912be25784bc89ef335467144f599a6338a279ccd519c113c66698ce089df32d466244ed996a330a275cc8304d913a66328c7689cf319463a44e598c631d2271cc3f18a5138660e8c3089bf307c61844dd983a30ca26dcc1f186513661318c0884172e0410544d79706082a269cb5716d513465aa8b6a899b2d5c5b644cb96522cfa263cb2b1681002e0058b1884cf002c58b425f94e2095a0e1c25f0386291a12fca4314b908c66988230847f34c469a41ef83de2c02101c1ef15fd002e0f7800b160507c61018ae683df131c11f826704be07c40f78ab0898f080c57544c584062ba2118cd3304610b3e69382ce85b3345c16c44bd9a2a0b621f0cd1307c112c668883e085ef33bc17b44af99da0bda1ffcceb07fd0c6667483fe84df339c137426d992209b2135cc8f04d50ba664682e906323262174c2e91949102660783f987ce2fea131cbcd04c5096e5e5825a84b32f2412c43f7978a08da1f3c26907ee0fe45e183e717a50fe61fc8be087ef0fdc5f7420b9726082a115cb910455089e5c7822687f72e2c1104269895a09a41fd8b8908122e621fdc3fb174d12b65b984ab96ba12a65a384a79662129658f84a39612128657a8261846a2b8212bca87039908d61fa84a104c2095c5548a85046912865688ad287eb29bc1f6ca4314b101264eb804884fb2754024423184fa08c41f68d3c846308c46a2427d84fa0fd41f68d3a87eb08c46a142f785ee340c1fa8cf885ef0bdc68643ff87fe34041fa8cf687ff) (q (ReplayFast.packedGroup 6 0xdf46114737985a0f146108c230e2e30043bc85a10e63089c5b18b788e4f30840c58c2283f70cbc0fd428980aa0a243ae46e388421b8a391c11906bd1bb602a804d0ec508ae0988112844f15d4113420b8aea11cc5a9820b16ce13645be84e104560bac35f84e518321b2c61684f1187a1bb426242218aea088238fc5750455135e2ba84d68adf15d410542378aea08da254c575095109a62ba826880c72344031856e8ba30f342e8471d891e10f423a80b505951c6e051804b00551b4e41286d28b1f2d9c202841f0b1d0ebe46c83af07f9146e20d849900a2146a367c8d709061b3a2c6c63511b1162e46d858d12e6162a30ecb050c3a2c1a38cc8e10e061f4c17c471798421e0c611471596ca2cb424946ab8aba1aac222471392f214c2388c4830f061d7a387c35f023b047446c470d8122026429d470b890617ec24e46758cea237a37ac5f711be17ec37a85cc83af020c0eb46758cea0a72277c8df0fa613ba158c25105611ac603f86b0830713240c1470981861522383c8e307ae0ac2380c8d10afe11a423a4575970e07b45c241ef8aea07bc37f8afa83df07bc58946ff960a2c1c579893515e1094612888e28a5713f429546f5897e0a72317c8d50d5a1552158c8e308360ac20d2c62f11b106860d281a111dd12e625c843888af23c4341889d091d10fe470843f1322115a378c013001e238c28b841b026206ca376cc4d19ba1bae62f8ccf18e21b6c33c46e995be102446a8b0f1622069c57883e68dcf0bfc22846e5884a1b8e09e81788b3723542fb859b08891b8638388e08db300fc09b464d8f362382277c6fb04f9134e1b68686899b0bec477447389a613345ac8b5b16a22d1449c8b42820b11cc082847889db228446c42338466238a24fc49f09dd09b613684ee84b309b42764227844e0962101c203162515d60f78b1489df193427742638c9a330212dc25b0aea098c60546c184b6301a35fc25b180909ae640826a88472384455842311b50946441825083db1afc46c86c103da234235fc8d50d7e236235bc3770db115f6044857c8d2b021c34a410d821a23622c8c59111b117ae2f588d88aa31c942a845318a62237228ac24b0a291006471841b08010e4602586b683171de41be878303150e3e66b8cd9071e0e42313c62711bd170e2e1840987ee1022071c8d300fe038a36fc59508790be617c88e08dbb05fc0b646db98fe09aa36cc16d0b56188c36946d791c21e4445384408dab11b4237827088c3235423085548da7165c22446cf8bf612122c8c5910cfe122a19dc33b067a05a2348c8d90d2210f20d8c45d026d027e04f81b111a11b2e24f84ec8d8f00ac23782c68d7b2fe460046b7812a053c01746b384ae195418681a715e10b4616888e10826237a358c8d301c62434073464f98da0ba63278c7d05d103de07b88d28b9b17ec2e6419b960a2c1c2db819a8d5705040bc42d198ce0b4463446a795062a0407b88d28acf317c2b3826a8afb0ddc37b847a8a0330844a48c2284cb14041324561901e1582248c0f30afa2342243c48713021242208c41111b11a8e471838b025616c234dc62509aa12da05ec0bd11a11a5614585428d23260c1cb468d91b62d0c20f8689969a2d8a30ac8d508da18522acc3190c9a1562057c229045d02a605480af00de0a3a202cb69080a2d0c5a646878912171623081368b1317142c4817887230e4447745a196b218d45ad411d823a168446a403980de00e40b7467b98e2337463f8ccf04d619e63268cbe8cef04c42d84675897e05e2339c8e3079e0dfa05fc07d017d011e02380e0838b1abc261847880fb01f40e24671824a12122f6c8db03b624540eb45bb908a10d21b4c1f90321046e08d838b06d10876106805701b906de6068c29185602e45fc84a682e72c1458381af036e05ba0b8c21d076609c2031c17100c605ca2bbc1350365155646a859f10e2110a2a9c1b50d92076a0c5c18b02f1153604b88d1036208e227bc54d02f10fe643e876f0b0d09f646f85ed08a5098613e84f68413082457888d10b76295c1fc88d7061a120413041f184122bcc46b88d515be069c0f88afb161d13ae13e8576898b09f42a9449f893e13aa132c555093e0992137c27d04dd0ba624f82e887ef082426242218aea0fda024c2090aea01241108c1684b315d412c43f5841201241fa8b7a84b715d412d44d98aea1362101c2090405197610481f0846b0124104823483df08240f74237841215d4024823689530124104857509511286104804909410fb6104804907d909a602482090aea09a461c465b809208241fc4657809208241fa8b748cab0824024826084af0824024825681a7082402480d28787082402483c3169d132e00584ca898f002c26344af84fa12ba16cc27d05b112f613e84bc87ff09f41ff431984fa0c62277c55509dd13b62aa84ec84d7127c135426d893e3214136464f8aaa32c2326c5551965192e27d84fd02d91926098844c8c8b04cc0ed46398de60d2230fc405165a2cda1ddc8d50776119c2fd861e8c6b1a5c34981788c6323643108681018902f605f89030179189e229898708a1187e4be83748c3730841528c2280fb01f446c42418482091c0b44619899e0c422a3c8d71102030c2a3461791aa118430ac6bb0885181e024820904ae0c34130843315e517fe38f872302d9) (ReplayFast.packedGroup 6 0x120415944b1981a300c1e28c15038e06dc62684b08c1b13bc33a46058c0a18340bc4671827e19c20d8c47d036205b2258cc5f06fa31c462484b08e3b2d645b1407791ca19241514075831205e2020c07700ea133418782e4805b00b402046d9895212aa0c7c60b031d1ace05a84748d0f04740bb436b88220a341b583668cb71de40bc403f807e237232bc6810cfe15ac3bb81788963316c36d8c6d0cf20ba46678cbb19ba332c25e8cdb059e0ffc2d3841589620b8a039c4cd11de01cc172440391ca100c20a84988cab100c20388ee8c0f1044450835e807f22d401f45758f421e2a275c7ab04c613aa159c7a10eb61aca105c2b30f56082a130c7ab04c108263ad87a1041114e63d0875b0c0d138e3d584ea898b1eac26244ab856612aa024c7a10eb615d402443f58eb61e841fa44cb8566138a175c2b305d508d63ad823489531d6c3d084a889431d6c3d084a087db1d6c3d083ec88e31d6c32d442d8eb61e8432b43e58eb61e8432a42578eb6095a069c75b01a50c363d0830c87871e843ad83c287071e84265400b8f42002c5948b40859f1eac16742e38f560b8a1bec2b318750c863d08b26855b1e8459241c7856630f2091c05501c1046e1e58357099a07ca086c463085900fe01f83c711c5038e3ff8538807f239401f82bc81a30aa42c340b1818a0df201fc8e101c602c447080e311ca0e941d083a907560944431803f0ffe03441d283a107520eac1d385f111c5034646c86af0986034415782b90a720df408d810d0822227444f835f02320a8c04d802f00aa161c4598122821b23641578539027a10f408681df023a0aa42da835f0b0e235c1f580550f4a071a08dc3a1074a236426186af0ffe0abc29c837d05720944469811b08220d7c08c82a30876238c1d083a50a720d9c35783a9075609441e7841b06de235c2da82ad0cfe049409f8693042612140da805503aa00ac03f802d07c90ab629d818902160f94238804081630c8447188db11ca0ab446c862109861abc39087ff074a0e841d48251079e235c2da86c90162162c1be8681055e14ea190c8e311c2236c46c82ad0752188435788e5074a0e841d58251079e235c364858b01620c9c4318321054606143258238864300cc138827505ae0a942eb80550b0d0b1614d82f88163236431084c30d5e2284062843d0cfa1a0c2cb864b0d361adc1b680b1116622c429a879c855b0e941d083a907560e9c2f888e2838f147c151412387060ab41644041808200aa08dc13d050a04340ef82a908d21c742c340d1874a0e841d483ab074e18a43a2864b08c610b446b85e511c500fe43188e101c623941d283a107520eac1d3825104d20abc15c88d90d5e130c091803f11c60f3c1e588d7038e0fac0dd811b0a3600cc469827104ea10ec18385d700aa161c06882a503be0e4c44e889f0da20b120e3c8e50836236426186af055e08ac14682a3087a00cc0e341df827a0a720e3c8d304e2077c1838841069100fe1d48269074a0e841d3828704ea09e4019803f060e0a8c1908185038d048e1d283a107520eac1d38251034a18ac31487450c96071c0bf82a30f4a046422688d7026a048c3ce80b109121a1c15286d9090a18140ba41c7838e0a1c05888d68f5f0a1416541df91ca0ae446c841b04560a3424c82a3087610f420185d700660474020827106c60d5c266836f00fe07840fa81de8e371b94450837d0a9f19fc2a7470f823a1bb61f5835e81bf01fc06f463982321132071c3a507420ea41d583a701c61794471437d891e0ff4208870e81eb00cc38d40e391c60e841d2872b010a2384382857d11b2130c35788b701ea235c1d483a704a20f3446980e311b61b242a3858b0a9a0a6c17c833304ce0b9418386e708b61044377835f02f204741be448b823a10f21bec6810915038e395870511a60e941d080850afa0c9c1e580f5000223941d483ab074e094407188d9037606f435784c302d210ec1be86f310c211ea1bec8d911ae00cc2eb827500aa1bb414487af102604f41c9889d113e0b16362853481eb238c47083cb034a1cac04283a507420ea41d583a704a21c142be832701c6236c31088d881c7234c3cf800111ca106c46c8499051a130c201822b054610ec07182c50c71038e46980330bae09c413a86ed05a613341be81f501ea038a3d9c6350f6304741cb47af854a1bb421d802a816305b43258489016214b203ac36300ea01de1af807706c509a617e852e846f1e84159875b046e12ac3d682688947128c11347ad8a0230323d5c8e31a42108c69142b3856623843ca8c368567237c1598c36898f1e8459384c68f532d4c20247a78d0a079c46d42cb8c7e10dc23c80c7059502c623180b101561b641df82748f4b046409647a391be1be43a547a19636069458e461f91b62d145a8861e8f3f2394157479d80f612243b1479b8876234a3ccc679199d14a60aa85288f2f1294110478d88de00fc46a478b8eb610cc46a81730d4e1aca3c4cb5903ca2d6a3bdc1e7165a2d6c59b86888ed30c4c04b82e48ecf1d6c4698a6d01fe095a3b1c36d0b0d1d0e3a1875b947e027c520475196722d3438a41a5834a23723a7c6bf18311d2e46f87ff09860e62392c7250e5205b23a2c6290c5605b23a1c0d314d90b5615282d482af055c0ac82a282a705540a982a2899b0bc4266473b9842)))) (q (q (ReplayFast.packedGroup 6 0xa8a114c7830a89084e46c818909820d5c02842018046234446e88e3079e235c032872d11b201c435682510962134c1d083a906f60e941d583a7016211bc0188073040218b438942018546236435688e1101e08040d28712840323641e788d7079a0dac03b88db0c421c6408bc42502f101de00a851b00ee0d4408b82d50dc21bc2038c3a107520bf4297827108de18ba032c4d311c2234c47183cf11ae237401188d107420ea41bd83a507560e9c13480b105fa025c237803505ca084c1998363036a1b1436886c90452236c20d81bb0c92154c0e9811d00ca020c03f816f000a01c410087d70faa1f442e6855b088d0d8e1d483a1004623442698213016211bc13488e311ba0e941d5844d10b22364356862f088604741b1444d84a2238c1e783cd11ae2374258802311a20bf41d483a711a6025c17283330742134c10980b108de09a4470837b074a0eac46c86ad0c5e01cc1b1811d022e017415282d506d617443818705091205e43a2810686c70d7c1b183eb06de1132269c8dd116a2392263c265197912c638588d688ff1de42b0404b8096025428a4477891e12340f6868683831bf443781c087230e4415143e383761e92179c74507f90bb612f8476858716641fe4299913e22744784213816200c415141d189520a7c25541c18b3a210a091c4a70955046e311862502d904063eb862681630bf413840418666048a01fc2e505da1b9a011c21311ca0af447183cf11ae0e9c1d48023013e084c47288dd11c200fc46a82f3074a0e84080804102361b2405887c30bf6120c14c40b1834a236426180b111c2153c0e8805d0c0e0f8a08dc03f11aa008c1d3821305e623741d484ff11c2238c1e6810107420e9446c84c3008206940288387199202c416d8cb714da034c56e83cf15e20f9c46b8433061a30341e3865d03de131c1908b2d167611cc2e182ad166e1ea426b8c791a1e236c5a2847f0ea2124c5b78c4316fe2de438f822704b61b0460c84db05d6070411084a516b215c416187a70d2e046c3ff87210b6a14ea020c03f11aa008c04f83a70756084c47282f311ba0ea447088e3079a04041e788d709f6236426183a507420dac02086210d921a440588051023a16541b7844d0c960db40e887050a8e1b92020c3a5042600fc46a8023013e0e9c47282f311ba0ea427f88d311c2238c1e681010f3e0e8446c836b05b632dc53680d315ba0f3c57883e711ae10cc18683cb078e19740f784c706422cb459d84730b860ab459b87a909ae130c68788db168a106c3a8849309322dfc203871f04b601046218c0d11c213fc63c84fb09fa236434f86290e8a2dbc1b6870516f2151c11386c11992306426d82eb03820884252857109161682020c0b100a20dbc1a885ed03c60102245c29b0dde09f223fc8e5055d0f8e0d288d9098610f408e86ec850b236445083e284cf2d643d38b5a8203236426188a10b3e040421e41d18cfa1a0c46a84c30e32099c3e6881310160a142ad889f0c820b740e84213916a23720ebc0d708e907064708c55082612c2011c023116a23720dfcc210a6a308a090c5ab0891047e3ce816c80cf2354438859a804700fc46a80230d6a2372028c36706c6104424540238742236401188e5007e23541d48051060e1b542aa83a90742235436a83a510ae0b1c3874051807e23541d083a511b2130c01181a511ca075c46d87c900a20fac1af8367023a0174033811f024207040df41d7807e23540eb88d711c20e841d288d90986008c0d280b111ca0ea41d582510376237429888631162215c45988d30f86084c15e82af05720a8c0ef843b009a1904363421391b223543e184c30162239415e82af03be227432082c7056e074423785df05ba09d43be858683af0e941d083a907560e9c2f288e282bf01e426940238046238a06cc68f11e1008e46c84c311ca00fc46a83a507420ea41d583a7079a0f3c46b80230f920dac3cf8691023a16642ca836307160dbc22682a3057a05fc47080d90d360c1c3ff87cd02da0db40af8278804700fc1e788d7079a236447283a507420ea41d388db0836126414682bd129a238406c83070ffe09e401187c30f0621642a44023807e23641e788d707520e843e283a711b623941d2841b051a0af424c894d11c2036431983ab10ae008a0afc70505a901ce46a85f70b3211fa011c7ff060e07cc13c827111aa1b5447288db08361264203840311c2253415e828d079e235c1e583c7041e0dd4163829b023a09f41b1864900ee0dbc1ab87cd0046062403985cd03c2075c0af40d9807e23541e788d7079a2364261828508a21bd43e887d501b2235446b88d9041e16641cb81250d16084c2ad86d111b9036614e84670f8614cc42c80d90a9118ce46a84c310e2166c1dd855505361b9c36a461991c21f5c30c44b98c6612e23e6c3330f56234c05182a28f9722dc46e47c991b222843e3c59f0d211f1645b88dc8f8723542fd846706e91d6e578875b11ad0a9e06382a685e30c3c17882e488b30a6c22c47c18986029645080a48f7f0d2437b864a8f7b235c061854489ef1c642af829b09ed1eee2d586d28973135425c475b88e21d6a080c10109fa18a41bb874506da1e823d5c3070fe60b92282c6f7104614123d0c6f70a09038e26180e28963139425886cb09e11e2e3d3816e8eef22d446e475b861a) (q (ReplayFast.packedGroup 6 0xccc432836d0b56112419485930e9a0b120d7cc2d064101ce46a8073050e236c0dd81af11a603d415141af91a201cc14388db11b2130c0d288a111ba1abc21e848f014a1bb40dd88e10862235446982af035e234426188a1055e0ae41fa843b05061efc16541af97f201cc1438b6f15be29543a1840915e20f9c1568b4511a2237446c86af034a235c536846f0ea208046008c0d182a19740f78b2d1676187c26986bf078a002c23982cf1836136c0e384930986228409e88b51a1e22dc63c88e1082633942188c4307ea0c841ee81af0f16139c6258c6109f231c463686db05d209b41318261197a099462a84ac850f237445888b300e6069446888e1025b113446c88a109861abc143407391a6238c197807311a2094447188e119ca10c446a812d11a2238446e88b31162113446c88a109861abc3108286825b236c20d88dd09da22dc45988b5116231e468782af0572310c2778c5511b2130c35780a516de115c46a88db11ba234446c86af09860294276841b05ae2bc449681870bda15fc096811d087a0e5c315839d0b1a0db42a442d797f22b7c32e81ef00162cb459d8473059e23645a28c0d0e86102420988d507ce0ab430f8b3709a62d3435f851b1832080426d873718020bac1908c1509ca317c63886db04da0b5c6248c5b18da0ba4275445791ae24b42f6857f086f0534096811d087a0e5c315839d0b1a0db43b1850508fa1d120d7cb2d11b230345fc8adf035e129c2e1879685af30345fc84470f163084611849305421a2a143c5d9014a123c1b6867d0a0a05b403c86e305361c0c37d87b50ff2115c32b85ba8187120c06183290b561d8a063cc55181a104c3c58c4918b631b417484ea80e7238c470843111aa237411d8251018e0b5c1438072818f234415784ed09de08ec1eb828311b2130c3578349014a1bdc32581c5086e031c33a81df0d421b1c3a241af97f22b7c46a84ab035e17da28acc19185a071c272851481e30eb407840a591b218a4052478b888e0df438b84a70b421e5a3bdc26b04d9145660a8321088e317c28a471585d213aa329cc6118e118f61f687968aff236c07a8169031b06f414940f18afe0632077c0eb01de03b4078456f92de116a26bc41104f90a4e46d81f90525102e5a288db0a36102c38a44b98ca61942226c4fb09710bfe2268b0485070bfc3d5828300e506c646f863d0f5d01e627e80790361096e26b825a89b315bc12d44cb89ae1362167c56f09b108fe167823e838f071c265471f838e313a190c1c71899080e101832083df07bc19044f796fe1c7a156cb11055911de27b88e0859718f416541c3838611da2d3c5a711b91c4e3c787a082bf01ec0af470f80f21e72386c0a70e1915f6042857c8d2b01e434a4429865a05441da85e487c70cf41f1419988520662343c6230f75038e07188de84431a1c110404791a603b4023470b809a0a8a23ac09711a50f5646884750e1a0f5237ac80b11e11bc6621820a8ddf076c07ac24701e9029605288d88ddb06ec0de82408dd3053c0a68168885b10b411040f784760bf44a7876881eb053c07a40df91a603dc06f433b96de08020edc2bb067501660e9805903b51b964a787aa86770a8c19d83e28dab2d8c25145df8bbe1d42363c0ab07251996377845a87eb2284277422787ea089a0e2c1c511a1169e31085a686f3199432f80c481b32d645ad837901b11a7e3eb845a8d370c34207468b85aa0c32343cb2d085905de0bb890302e907c60f882ac8cf71ba4156465b87f6111a1becc2b06f918ce41f883510c9138e33c84e28c4b01f405e45f7965a236425582371842308c38b87790b4103c6078832f0caa0ad22efc57516c509ee17e827a8ba709042eb41cd98e2305436d8c2904da0734275426f859e09ba205c30d000a1dec0b943bd950603f454041af960a2c1c2c281af0c350d9e1b3892706c10c06208840b069106661de8407060207ac0cc45c3844216842d1842c8b4f1abc11c459b916a239222bc45711b115d620f8b448a8f151c110456196b22d6c0f2c1e50f150f8e0a683e2839b0df40e682e88a372d145b187150a361682252c221094a079e5ac8b5b0b42079c0f2840c8aaf098c667421780aa085a2a9cc210efa308a2a3c2e30949151616a83ec88df295456f846f061a00142ba45358b0a186a297cc2118461c5c32d451b8b460c32153c2a708f1140656f88d511ae2bcc0d383e0836f0df428081b68a2b31c462486db18b609b432784ea89a72df438f44c5807602c223fcb0f055911be52a88d115be235418682b30b0a0f72226c3df160d111e614837c87572d8c1d543e187ce0c321d5cc1516f2089c6004229985a13940e386cb189a13c462f8228874f0c3459c42e3861a124a137c5a704de0f8417143a5894e1c9c2554363980630521a8cc2906fa312216acb05160e05cc0c48604845319ec262421398b6193a100cb79044d01de1868b39169901ce13c890904ed01c627886790aae1312032c29b0ac605e4154898b0df210d201ac8d70d92174a018c02311a20ea4018826911a900c647183cf11ae237401188d107420ea4269806504d2080446c86ad00e200c4039803d016100c647183cd079e235c01188d107420ea41bd872d11c2203c11488dd0d92236c128847f074a0eac1d3817911b20dec0588031006a084c0d2862d00ee) (ReplayFast.packedGroup 6 0x1cc1d0802311a10e861d088e2884f2284080427b876e09ea1d4c4a30aea089a1d0c8e108ae13b41d082af020223621d0c2af086201cc1e88457098a146c1e688e10752109c46a815311ae236425d88d3012e0e8402a8489005e0a8c0c2855102d90e861e8854311aa1dcc1d0827a8a871c842c3427b807609ea213c4ed11c21bf421383490c4e1f5446a815311ba234c04b82e5066623843fe854300aa00bc15181bb0455150e39088d7097e161c1c9853f8da21b14164452d891214aa28dc8e30a36115c039843111b222841e688db11ae0f4447082bb055e040446e86c90c420cac154852d0492141c25f8587030a202c409848909060bbc032829b02f21ff442288490c4e15ac47884bb0d5205b41fe882d0e2514b645088e10202235c46d86c90c420cac154852d0e4212fc2c3833309060c0c17741018982040225ac7d7096a189a296c09711a5146e039802311a109ae636826a8a2b1b0460c450589861abc09e44c5916e2372195c8db0b5219fc19544bf8552158c2418586891b25cc1734463897e1a7a22bc03100e510de310854f07f9102e26186af0d210ce620785de816f176419c81ed00fa02da1e2c4830f06161a134c24504d1065e310854f0ca1047e11f8230821b237431086c9047101ce2188ce511c20944039886f11ba22dc45a810d032e21944118825023e01cc46e82af11b2234c45b80e301ee234208fc2af11a62b7c46c80e314ae1d0c20488d1188602e46068b451a1e31e4209865d03de002c46a80ff078a2b7c46c80e30e86102462180b9181a13b45a28d0f18f21bf420982510cba07bc00585b5023e15c42c284d108fe2cf430f8b2d166e2d345b184f704b613845b782010d82102c52b8743081211fc59b8b4d16c608044688c030f2e124c18687668817315428a43c591ae2bcc28081a708fe2dbc59e861f0ea22cb4269820108e6096c36084e1078a10b453643c59806315428a437998e231b436d87148653102c38e41978e4201ca086c8d3055e2b7c32e81ef001623542188ce511c2094403988dd116e22cc45a88b1065221bc4328823104a0de41e288d9021a069c0cb8af315f611fc59e8473083e02e46068b6f1a1e1d0c2808b3916a61014269825b09c22cb42078b6304021b040718a57188603fc05c8c790826315428a8c030f2e0fb453643f58dba0a8a0cbc8d911422384039886f0dfa237445988b1065209444328823104a0f142da83f50c42228419c867f0bb212ec354816d0e1e1dbc1648205114a065a1fac11f055d065e4258196823f0a6c22984c109760aa408f432b85ce25cc29f410d96de343c56f8b2d055e235c2da841f01fe31e4621810d11421bf45828b070b0a183c304832b05de0ee42298683114a065c26083f4821b19740f78af115f6235c0868a570e860f9c1568b3d166e2d4c20284d3061a103c5b182010d82303405c800b08e6096c270841318aa1454536863d18050fd64248178821b1134325810d02d90f16470807310de2374194825110ca208c412837911a622dc07b439d8d1a08021bcc8d1089a192c0b682cb11b10ca6390807285af180430188f0859723443ff846303890b164c58618850f1304267845e8303236431486af0f8101ce03988d2818f147c15140c390461c4a039c8d500e6031c16280c711ba01cc12888e1086223540c081bb0dda0e44061418197f210c446e88b511aa0a1c46c841f16862b7c32e81ef165a2cec5a88b67034e238403988b701ee1d0c204847f166e1a3427b86bf001613442658c0d1832136c62a8d0f18f2104c67282cb018e235414380f500e600ec0c38181054601741df81748597140424984a318020f1460a81c709ca0abc621832116de317c3cb8c71094e1b6c1be826d1892316c63682e909d50b1646d86ed077e1312149c0d314d90a1e063807311ba22c445a88b3116e23842188adf0cba07bc00588d511ae2bc43648afb0e860f9c1568b3d08e62fe45a18b510b1e132c0d282510b16315407b8d0f18f2104c67288d9165a2cdc346828704920a0c14d8b6f05260aba096c0f306e5031e46a80c701ea238c49682a3029a044a063cbf915be19740f7800b165a2cec239812d14ae1d0c2048af107ce0ab459b8b53080a132c46c88d711ba10c445b807318aa03dc60680ff116a343c63c88e10826339446a82af18862dbc26986bf1832136c17584e5018e082453640c7881e177c39b82010642300462f8c150a2a31c46108c230db61de4150826d05aa031c16540c391b2188445b82fd012e0b9406183330e320b12165ca6d07d90b1646b86c911b2188445084bb09aa150c34e86e306f2120c194429398862fe427b86bf181a306426d88d91142080460085151846154c2978657098212344208452850f0efc26242838e12235a096c07311ba22dc07b88b11166094447188e111aa236445086af098604b446d841b050624b407a82930bda029428b82af05460fd421b428391c62354470807311ba236409688db0836130c35788a1116e03dc45888b311ae0b2c0c281310bda0abc1fa82870492141416280c5072e1674325862b0e8a01e424482828597235403982bb04820efc26242c58c6a0e742a44287877e1312141c52d0a4a0a72096c8b111661884096426381a60f9a061c0f711ae1b2406182fd012e0aec151824102fe131417283770782))) (q (ReplayFast.packedGroup 6 0x80211ec23d0be1195e5a88b668a7b21d429e460f960a2c1c304860f11e101d630e80748a67130c29946458c8a235a328c8b511c9192646b812f0c8b0f5c0c843db85462392004c3db0011190e2cf85da8bb31764634463d8f1210342d045f1876617c22f2c3b30bc917fe1d980230761128e21188a70931089e2848b2d09261d0c26e833911b2128c11382670b4200140b945498a922362119c8db026608ca19bc33f066d16ee46c86ad0b7514b60b685ff0a590f7e5838b0516b22d6c133869707bd18e614387968a873054223854318450a1e13382868baf055412585d6870b0cbc1c28364850f107c2d088db00061e240b741d58a9e0a6c143817880b7130422f405780ae016c0ea40758b6e01d40b941c391b22cb40e1462587822192311c8db0b561b242a7848c80fb01f4470461991ae22042584617916a237219bc3b7047a17c2129c25504a60cdc283461590f221fc2b54337825e0cda305c2450b910cde0b483370c71037e54180df1501180e471841b065e1a8a2f5c47d026d0f662ff83d88b83007430d4543888e1e2c3bc8c20858b238426787d7114e1e4416286d681871cac06145398df21d02008c011001e01543cd85d686131b241844171848a05c21f0c74307c1142629c82b311a9108e21188e284e31b9c10f827089c703fc469420384062c140f7865d15be2b744998b06896b027c284421591a200f410a431f863e235214bc29711c9128631184a0836319040d842f585ea2362077c8df0ffe03ba1f2c54311bd02de2f580b6844f0ea4113421d843a234a1d4c3e5075101ae47188db025617b403585b088af0f942e0413f827e235211fc23f11b910de0538456838310dc46c40859142070203cc08500f1050e09c8142817702ec468427b848a09ea231c46311bd125e25a88de8203040446f4427884e237a1a1c34303761922243c48711b5123646d848d092d11363c9844c89bb137433d401b8036005c0b9401d804200740b944b3996e138a0d4c4b303510f863ad83e0843b0c4c10e42e191aa21d423682e083bb235443a860281ab03540ee46038b2a1852068c88101a114ae394852a8c0324c40c945f7865e238a1ddc8d50d6a0eea2efc4b911b9088e471851704461c1a2ddc5bb11b10f8657888d711aa2b7421983e08bb31f743f088f08b8f238c20d86768703238c1c0816e856b05bc10c82b48b830ea4100458f98de0ba2264c529045510e61da8722840f17043c28206885b2cdc30f8b530b1d0f0e46c86bb0f8d087646981690876013410e417d960a05cc0be821c87531d0c1fb8afb08fe2ce41e185df11b10c3e2ff871285eb0fb41d4420d968a10b20bbc17711a9068618b830f034107de4698a6d01fe11c20d4c4c9087105ce5828b0702e6235421988d70b8e06a20b8c2f502e103e6199875c808b234c1ab8385008a07dc07c820c8afb1c942be816c8b9314a41db83b08b871b0c00345c18ad61e1c103438186ae088c1c0453d88da0dd214bc8e30802106c1a5849880570254015429585d613920cfc223052e0a520cec19f0339050e0a1848d0a7916ee25d82848b2f1ab42cf84448b2713040cb458b8d860812127c24f116a23921e9c89705dd0c7e3ea831e849f0cd41e984b9049e055c1d983b0827f23642cc8445027e0ff22c4c599086d15d6261828481fb185c0b640df91a6037c07e457191c604cc33941a9835205ba040c1f901010c7e3e8829b08d60c7a2b7c8e319920b6c2e4455188b6190c18245498c521b7a2a1c2ef053615ba29fc8db03f2074a18fc31f06e9146e0d2823883a7236c20d813303a5141646d841b0c89140e59b84ed8d12080226ec40908fe170415640eb91a603ac35844c591c604a41c585b086732cb459b833911b112e621888b511c9102e20588d88957303427084dd1842308c38b8c190ef21afc2c484a996c613da250c8a10b2e12e436942ed85da085a22bc08f0b3a065a220c86f0e422192165c8d109fa0b2a07ec0fd02dd0c463a18310817700ec17e80ba880b234452b876687a326443a543cd985a071a1bccc5b06f10e863cb841f11b10d9e46c84a106cd0dae05c8bf886cf107c3cb4311881211fa185c6fd0e810b4e3ba8656847f192c2d34231811a0d1a0e1cb370d1903be077867482c70a6c305820481df1be413e407d8882262c188403180620f3c47140318062237445b807c81b7141446c40bd837608aa03ec8e305a62374469809711c20f3446b88d500e60cd41da88d907a210c40a982bb0e4201f4208889f113a0dac303836700ba141c151802f005a01541ab858703121dac29f80da80fb0abc621843100e623541da83cd02a61c841e583c711a603bc04b80ff11c2104c62a80b9181a0b6c63c8adf0cba2bc457d88d703de002c5968b3b08e623641e88cb714da034c1f382ad166e2d4c202830b0b0a15c4186840f0bbe13dc12d84e105d61394365832b16de08043608c19185a0c8462f8c710db619e4279802314ae0fb411888d711b21b24310867f02c60e4c0e1805500fa02f2118c797168a300c2548c150956111c2568c4b04ca316c63682e9197633442818cdd19b60ffc16c823f0462105445a8d0e85a7008c46840bd81c20b4c05e432b91b61b24310832a861704041548587090605e414d82ef0f46189c185862480e701cc1d083cf11c5012e02582a28743) (q (ReplayFast.packedGroup 6 0x181c347471d965a152c38445338ffe14ca38acb45169a236c25484f70a261c4e59682e28e13109428987308dff02d40598532867b0cf439146df8d9a1b0c14c422794da034c5968b37169a236446982270daa1b761de81e68257238c1c5832f0256106c0d94037832a238a013c027006e038231bcb5b0c6e236236bc8e118aa104c62d8c7118da1dea368c1230f12099c39d46cf853e06ba363c41318ae316a040c08111b50f4e1e988de8d8314dc597842c8d7f235443a87c28a671abc29946b9835e10e22e7c8d50d5a173a359c15d05c61e5c606812307ce08da125cc0307f505661258159048d0bfe24982e30d4e0bfa0cfc3d700a60c4c0cf46b196de134a351c3b7092110261e68409038d1a7e156830d15bd1a76219826305c5189657886248d3301d4171468f835e0c84204c7ad1829011e24987968053234c1898046804b00a40128192855b102423f82ad0dfe0572344c325056906460c888d6884b2cb434488d8825b23643108425025a117a344c7310402107c5a282e28cf718d434786990eea23c20afc64b02bd19de0bf84a68ceb11fc2fc80d28ccb0b8c2fc84928ae721dc2b9464d91be228422946458faa0b5c0b1437183760dc22cbc59711a918fe33883fc83c3178430f41d983ea078403f81d88787057417142d385a6153a1b2c8d9098622841e1436186ca24f41b0463d969a12a2187c30f02d913b65fc81af0642186c60a801d0f1230041d384ec81a7034c23f82ad0dfe098a312c56715f60ab41868adf04c50fb631188de8623235456e843306210ace1f682b289bf17641d38adf0866137c56e46238dfa22841e880e28b17159c53642b396de0acc1fb43838706162a159c5090bc211cc15945918a12178423985370b21187628485e108e6187c2c842338466238a11ac56704690c8661783208c1330bc38f41c7985e071a0adc6c102b5181e3608c1a8c031afc0ad45eb8d7e306a27bcb6509ed08065b282008407080c59d45e584062cf2005c203001507be0f78b3a8bc307bc59e450983de002a207c509081d124e28484928bb3142459c44098e8610221fbc74307ed034e06984088b93024c2ec425382a2094a0d8c63f0361048608d812087b319dc46e4247865a1792008c2470021022e04583d8875318a431142f587520bd22bac57511b1040e08188e088b7116c46b44dd916e237226cc3b30c4901e603d8078896722d4472412f829a04ba0c1c7930305117e267845e8287050c46d43e1811e0f821f6c8d314da034c1fb867b09ba07bc1868add0b9203d45b785e107da136426984b30a6d178647281da88d711ac39f873d07c9176e14682ee8bb317342cc85da8b9322d446e45a3965a152a2c5c4730b150ace26c8b2d0565164626984d88b170acc26c458391020e6a2b3c0d307ed14de46d8b43083e195a289c2670036187431e450d91a629b407f823489672cb459d43ed9686236c00584d108e6107c5978b3a825f04bc089420d87da083221cccb709ce1b2c2b384b282071f5c081807c874302cc359431b809a03820ffc2fd048a0b92004c1ff06360022106c3a10419103635383bd081a0f72121c33511aa00c421c82430b91140635c800685630ac42f041ad91ae06b4280436991ae0f5c099836903f2014c300450191ae07e42c1445f89821a043eb845e820b2344236810489bf069c46b41b7836e111a26dc64d11c904860b685950241129e41188d906ee1d142dd437d888e0df43d684a686d3235c02983d706d1089647182250e0d12c63a288dc8923091421783b088df1ccc39c876088bb11742f5445b89622604367443791aa21dc232844287cf2a0c54086a709221c9a1f0c0a70b190646300819086e3236c20d83708677237c018821f06910ce617e823b0ed101be01d83b705fa0914037430d91ae2bc42198672856710b426941c991b222840e4429391b61234366858a84830f1c1e588ee83e30f8424941c991b218ac29b41c38bb2319a0adc4db09be1eb460c40018002234a027cb2d0859000600088e2800b072c0e780dc8003001400088d9009e2354149867b0672140c1ef830d05262b7c1f38af111aa053c02f82a2800b07c419c85010e8500060278adf11aa056c4688a550e8619ec19c88dd0a021b245b7820114da11bc28483e715061a9c1de8af1029e236419d86af0b4e0004325850d086e0f74002816f029607240e1415b81fe2b7c46a815b14ae1d0c33d8339056629b20aec74307cd056e46c804f11aa19d456f845b029e235c57888dd05260f9c35788b111660abc33d810d11c2237c19c85190a260c345828b070b0a168c0ad815d0c12058c120445b809e017c1514437834a1642120c2bd053a005600a845a841304cc322404f809e1d0a04ac6af0986228421b404f95be235433d833911ba14043448af107ce0c3446c83df0a0629b423780ff0412181c006804f001e0902027c5a30b0a0254017817f0d920abc47088df09860a6c2d3804f0a2214642d581d50c960a2c33246078cf6003c1514015843e181a007c00f002a0cea344c67b0d122dbc0e182008d1b03d4151468b8e4212fa344c8d5037603d415146778d921a1c11f436991ae04cc1b442298d7e138460c82eb045119d619788e28a072d145968b6f0a050ca6194820086770cec28e81c28ce72bec23f45f196de134a19cc33916de) (ReplayFast.packedGroup 6 0x236c47182b90266066c1f1857f11a5066e47188db0d5e00dc0c182610c5a099c0e28c0d116e0abc62184c30336236c20d88e108260a342618055004d066e13a88db08360b6c15e828d0266234c29f82090106061c56e8a6d01a6197465b862d11c2104c62a8c7918862fe46878cc919ca066a13ac3cf076612420c3c8e118461c5c3a3874908b1009e46d841b05722dbc0ab8ce515ba197446a82db196e315463c8bf91a1e04cc66488d314da07e4104802701a6061c0ca837f0716186a0e2c41b01ca04cc1eb823b0b621c1c14b834f050209d413c837b0f1a07120cec0590339099e46f82ae84c31abc01b8238848f1bcc325422f9026156a114c7ff0836130c197879f03b61e5414682e10539082646d86ef0bda23540fdc6930b320e5a074c69b084901fe03f80e8836b0df462441a395f619d20cfc56b0919066e5b7819583c2187426982288307069411c417d850a00020b3c5e30889010e1d3814e806f1a8425c817d006e010c1da8151066a238c1e784908207237c3ff821f07a217ba021c17d11c2040c02188df0c46238c45b8c7919ca310c01b80b918aa179c5798a6d0ace2bec33a805511a622d468780f502cd05f645a88e482cf0ae415d86e908262bcc00585e508e606d40ed82a30a6e04bc324800f0be2303428a825b09c20f3435c4103916a2394157405f89fa237c3ff864b05161bcc1f2403791aa010c47085e70d5e0b8443a8725006e0abc45a88e4806f237c3ff817d11ca238417086af11aa21d439288df0ffe05f445884c308da0dd40ee81b500aa17dc15e853b05de0f94208889d0de6192c2998183020615ec0b6842302ce0c740bf84990546017c01b417d91be1e441e94043808622d44724173898a0e02021c4b900850516600814481cf234c46d807f00ae039a021c8e10d5e010c0b982af11be130c22680c3094205b423e88b1012a238414d88a109861b34357840b018a1b8c16986fb0e0620dc21a41738f9631e4021824719ca2fe462a88e10bce2bcc0058a6d0ace2bec33a85e508e606d4357805511b62d140f084cb116a343c5b784d30c020abc46f8c4308260bac27288e30aea235456f81a70e46098c1d38c0d169a1094600871f18be31c436d826d09d60ba46368c5b1892150c59682e2829f2d145a6871309ed03ee07d83148087010c46f82ae8253145436740df8e62144c2124075882204741b04069968a1c7446d404398aa238420988b718f2091c6728bf90bce2bcc0058a6d0ace2bec33a85e508e6010c0348b6f059e1abc2618129029e076c29b84d30c0222d45968b37073a300430384091a1e0a8421c81af18860aba034c5e715e629b456e826302521b3436188b7048e33945fc800b0ace2bec33a85e508e61abc15e82af18862dbc16788b51a1e235463c88e108262fe462a80690a6e134c30082eb00ea10e460687ad035e1d543ac85eb05f230040cd83a7073901a646a84c311c219a4335807d0faa1f442ad8725083a0a6a013cc79196e2bcc005856715f619d42f2847317f2078426584d30c020bac27286cb04c6343c5a288db02662cb459b8b4d0e12300438f8c5f18e21b6c33c826119760ba46368c5b1892051460687ad067208ec18983d7033e111c52a819307f601a40dd843b02fa009c171819480d3236c099841b168a141402c806902e6037c11041958ac21e5a0a2cbf90e5104a646d80430252053c0ed41298bce2bcc0058a6d0ace2bec33a85e508e62fe40f084cb168a236c47088b718f2104c1238ce518aa235456e8263055e310c5b784d30c020bac45a8d0f08722cb459b8b4d0e12049e600871e815f2d1446d8bf90e9e13b434785b7084a3002021c5e715e6002c536856715f619d42f2847317f21abc47084c3008602bc45b88d301ea076c29b84cb168631e4209824719ca31540da805511c60abc1518c430c9204bc25583f31a1d02be02a86af0bce29b4579856715f619d462a824719ca130c47084130086236c5a288b3116a22c445b8c7916de0784269800b0bca11cc5fc84cb0c02343c0da8127077e32dc5fc8af30bca002c4718cc9032a082419782db03463034596874f166e2d34057811d087a0ff4208889d028a0ad415781bf04ce1bc2057c8e3065e2fe40fd81fd1886158417587310872300434740438642238436686c30bce2bcc5368add04c62354209824719ca2fe462a800b0ace2bec33a85e508e61abc45b85af0a6e132c45a8b6f05760ae446981b511c601d4606822f047602bc0cf81290546087421d804302dd12ae606841f165a2cdc5a684a909561d3c1758439035e0a866108c230aa61c5c3bc87810dbe1b8a03acbf91a1e31e403a8c43055d01d626986010e9e0bac21c868f035e30046108c23073a0a843bc8075074d16be46a88e1036a0154334866b057a01f43ea87d10ab61c9414d85af032a238a394c7270a8616dc171432180aa06d42f38a6d15e6159c57d867518aa2fe41238ce511c2104c46a8add04c6236c5a288b718f222d45b781e109a6002c2f2847309961804190472797f230542a184470b820b8a190cd0f11c608246068b2d0e9e2cdc5a687091802102460a843906420abc6214247885e091c0ab4725818202cc1ba4247848a091c47141c5860e0712309c3a70d350d5e1fd837c81f7184c0e1404591a60d5c07d80448e4704cc1eb81908e3f))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5a0e6c6550709072e5a18546838b1bec1cc41c38e6211c40dbc3bd033705ec0f34191824602d43c4861a830f095c3324183890617d20bdca830b022a020b3c01700421584398408f8d5a023c05385888283056c0a08161981a1454039415983ca123a0abcc03182a06da0a1cc43035d0506175843881bb0dac36c40b596b60f845ac40218042007c39d409b811a023c29740198132029c2974017802e006439d408791be0a6c05a4073835e0dac093404b8096013e45a88e48097012c127804b00e62344469804f037a06ec45b824d05fa1da2027c8db116e0abc46f804f11aa21c4356859f0aba18bc0558167042e097c285809b00e60504470404b81ba01cc04381bb11a2234c02540dd809e235443888e100e61ab42cf8167013622dc06e88d510e21ab42cf855d0c5e02ac10b825f0a16125417b81a50186050409f85bb02da112c36940dd855e237a043c08711c2234402780730c5e02ac469809b0286235406e8377061e06140254143855e237a06ec1a50b75021e02788d510e222d46878ce511c2234446d86ad116e0fdc56e82ad0bc214dc03985f1181a18bc055859f02ce15740d288d314da026c10b80ff0e4202e424a825f18aa0bdc2858141116222cc0ab88db009e2354356807315ba0ab41fb85e10a6e17c4438859f088a059c2ae81a5010e13540a188db0d8619f430880dc828703ec5b7814282af0ddc25a83a311b62dbc11c81430d86070a0a1ca5707ee0ab42f085370a1211cc12d84e1188a0bac2ec8c7911b6107c5a1839d0a2a06bc62f84e9039a295c6018797165a124a0a0c8d5034a16ec47188d50b3e2284197862f01561ab40d283770ada12d4187857304a21d4c3ab86d3071a04d41bf8423087e199c28d411783d205ea027c04f11be0aba063c843016709441c68400809f01cc02788d100aa06ec37680c6809f22dc471808511a20bf401d82b311c2236c20988a118f2069c03981a514ae0fdc4698a6d0a1a025c05b80f70cea3154596812d181a2dbc2f0804f166e14bc27085f1073a14541e684e50a5e2cb462a88d111a603fc5368ce511b622d4687841f1686104c52b82af057a310c0d78c5f18e21b6c13684eb05d231b462d8c49088e30546008c0317f21e5c05982e3092607dc56f8af30912129a073cc550e3e312462f86d706f1037610d82e681b30b8c353847080e31b6c687807080e701cc06c809b91aa1ab42cf88710aba026a06cc8d311c604bc34640c1816e045a04dc1670136110a040c8710101026e05582ed042902161e7833f01cd01ce03988e281031ab43214073810a236c20d809b114201cc19780c111b6106c46988db026602040fc80d90882094c21440c191aa167c2b9838d0ae21004128844080e7026c04288db083623841a288210f2a039441a835306ba054420080730cee076a04dc8df055d0216470886f11a2050c45086fd116a1e7c15d82bd084e02144708143116a1e7c450886f106a030415c82bb11a2015409786e90546026c2e940c191aa1ab43928156810b050415e8427065e015409782a301ba11040598251010a213c20080c082832354356859f0ae61c9423a8445086e1aac0a087d302c20f9405a82f90afa0ccc0c283030a0e02ca0abc43706ee12ec05a87d3032d054646a86ad086e129a0a1c8df116a1e7a060c1391096211c33f86fd114218840a186c30d9a0ee418288b1052502d625d87930c4d02ce43787210552219443c887f0ea61d5c17c87d10faa0a6c05a80c101660c2c3fe83b90ad61aa42e140e782a21a8a06ec2550a3d017e197815704e900de14684cf0521009e01380370d5e039c0c182af11c2237c06181810c95009e06e82af004e234c470805f0ddd009e01380370b4d037601380370d5e01545fc80e70306073c0dd81cb013e13fc5b7858b01ba2cb415788d314da1424199831303de22d46068d0f0dde237c26188e10826310c62a8c79165a238c16d8cb70c42107c66486af11aa2b7420e80d3057a0a8c59b815919ca082c38b855f030d039e471832f0836009c31086af055e237c261828d01ce234c47087950dde036c348848f11aa1654341867d0cc2198c325807d0e0a1f4414d843f045e1c92073c027006e169a013c0270336234c47082af00be236c37740d980aa09442f4819080bf1abc46a82e103ba21d4392805e804f066c47082af11be009c06181810c95009e46d88d30dde015447188db0836066c04f84ff0266234c0fc80e7065e009c37681c5181a238415783f31a1e2dbc5fc8a6d0ace142459681ef08e60b3c0dd8cb705b6237c2098c4318aa31e46648add01a607842f888b31162180417582a302b233940ca84391842308c2a981270f02036428141c591a60c4c0e282fb05c9009e65b88e305b60cbc46d81330336238415788df0826130c62186af013e13fc4698055083607e40738bf918aa29b42b38c79199214fc146879501060b0468780e50dde08242038add030e034c0e28c0d004e09d46728b6f032907164698133062600242d8804501c1066e0cd82610d5e00dc46d818311c607143ff86ff0ffe130c316841b065e039447082bd060208a4379817f0e89071646f82ae8337238c19782af04ce130c13086af006e236c0c188e30266106c14688e105760ae415e819b018613bc3a2817f08fa118446982a30dd217b43d983428337) (q (ReplayFast.packedGroup 6 0x106c013802901d601ea013c8d300ba009c1f180ad81ea0a8a04aca6d0ace034c2f088d301fe295c2ec87a909a610144718c791a1e0abc6218b2d00be103c67287090281009e46a88750d5a017403488e10be622c445a88b3044e025415f82e103ba11b401384c30ffe0c7c1ba852b0516189c2a8863b0de6192c0b685330352035c29d409594da2b74069804b00ba22d45968b370ace1784216850908e6235446980ff11c201a452b8405081e085c12d88e30be6089c6218d0f11aa104c63c8c5500be33940a08b6f01bd01ee47183d702e501765b78c5505720aec47080690096238c19782af116a343c2f988d3012e29b463c82fd056603dc02f8ce500f60664374803b077e03d4151812f00ba0fac1b0835f070e097417282f1062e068408b838480f7310c2b3841315ba034c2f0853709a605041ce8b2d166d01a646f82ae809f08d423f404b809e10c4034809511c2012c03d88d301861cbc3a280c5015901a6469807b11c2012c06188e3012a04cc027841b09861abc450806901fa03d4151814d03760d0c3ca811d09de10f434883970e8a17b403c8634812b013c21880b311c2013c025809507da0aba059c8d3009e22dc07b409580f623840cf804b116e31e4061806905660bf45fc88db116a343c23a8095082622840d38ce511a629b42b38c5516de0f645798afb0166239415740b388fe310c2f0853709a6180417584e501cd012e02585f3116e0ce446940ad85fa07e404b807b11c2030c45088e300d2013c124872d0e5e0e441728745030a05341a1837101920db408e83730ba90206337866d00f9012e02780690096236c46980f507c60a8a025c2fd033e22dc47088d30be631540348b6f027e2bcc3648687110204546218a5707ee069c286847f0bc203fc53680b30c42107c63c88b51a1e012c45988b100f6030c606841311423394159803b165a04b405b842d166e14bc0a884d309c22fe4175874f09ca06bc62f8c710db609b427582e918da316c6248447182a3004398840f15be1ab42cf8531050a16ec1cf80ad0ec61a0c04083ad05b9039e6068413165a04b459b852f073a300460a844701cd054644088a10dfa1c8406885870fae130439c8398827f0bf40cf88b711c2013c46985f318aa295c1fb8069034e143423f85e103ee0e9c3d4850908e604fc5b784d304b6238c08a8c4301fe29b4059862118f222d4687804b1162303403d84131142339401d8b2d025a02dc074852f02b605841758c5f09ce31c436d826d09d60ba46368c5b1892055c223820d182a2b7c60086ad0b3e2fe41cf83af065e1c842c382291016185209fc069022a310c20f819f116e22d468785f311c201ec2098ce518aa295c1fb81a70a1a11fc2f081f7074e1ea4284847304be096c5a18c79181a2dbc1ce815b02c20bac2738c5f18e21b6c13684eb05d231b462d8c4902ae1e5c59681e4822b013c157410791c60d0411240fd809e0aba07dcadf01a629b2063c26314d902ce04b88d280f7237c45a825080d322dc034804f01ee234a034c069009e0cbc4714069833e238402788d50b3e21c460688b51a1e03ec0cb85f3027e22dc63c82271886067403d8b6f0c5218ac62a862f01861d142328bf915ba03f41568413056619742f0861f09a6180417584e519ca2cb456e865d14ae0ab42f0861f09a62d1446a88d314da101407f818700d230042a180e680f723840cf80fb032e013c2f9813f033a235443885970b3e031c03d8825089204542ee844b0b6606e445088e311aa21c4356859f0aba18bc0278575042a0e6c0598572818f23840cf88e301f6065c02785f3027e067445988b1083604cc063885b10be161c46a88710b2e0594450862f007a1ab42cf855d009e0ff40a881070cf60bf43bc88d30a461bb42f640c79142238c46a88710b3e1ab402785bb020e0db437d80c710c9067645988b111aa21c4356859f0aba18840ce859f10b6217c2c382d307f906760ce84490cbe0ff20cec8d50d5a21c42cf855d0c4216ec1fe85bd06da1a0c13a83a30de9065e45a88df044d03ee13088a111b6235443886ad0b3e157431788e104ce03ec2618525012a07140cb40fb91aa1ab4438859f0aba098446d88a1044622cc45885f30c42165c470804b01f62bcc44086c90bba17f42e6848d033a1c0c169880b0ebd09d631081c107fa1c0c169876481f717cc47082671886235443886ad0b3e15742cb88b1116603ec45b8c79033e236c20f8add0cba29b406985e10a6e2d0c4698a570d621424268825b01fe17645b7839d02b60bac0b084e7116a343c6068ce518aa317c63886db04da13ac1748c6d18b631240ab8797165a0792133c04f055d098646f804f055d03ee18a861101f504fe013804a820f1574083813f02f1071614d81c4844702642c9419f91c6017c027419d91b618840cf416980a6236c0fc88e302d2063646d8133031905a611188db11c605a4099841b07ae05340dd819c82d3238c28b822502d1097e46d8b43083e18f2129c4fb0d29076e0ed88e484a323941574191981a29b446981910d65031635784c3018606040628659047d09361f38256845f303453688d3182a150c22383e7092508a62c387650dc20ac2004c42b08320022113c8e5055d086e0bd8226842f12a420f87148413002c2398b2d0405079646980ff14da07dc33241cf8d32) (ReplayFast.packedGroup 6 0x1e243984253881a01d2023c40d008d088e536825315e22b7c46a8a5511a2088c0bd8266800b0694469831303761abc364854d0e16001213ac46d0d7621d4053422395be29b452a8af104a6006c25241738aae13d41118319097205ca111c20b19b9053e05084c90875034e5a28b4d09520f7c0a74091968a295456f82ad166e2d3446d88d50e620ca4069825701221b720dbca55055a2cdc5a688d1095213dc0db8492843729b45a28a5502ba2cb417188db11a2086c17a401b94da234c00d822284a30fdc15685e100961ea42698127035e094422b41c394aa23440e180e884df16fc297421580962d32102c8df040a0852133c79707be0882103c8df065e106c3ca85da835303a421983df15be06a20d8c8db099e1a04243418f91be1ffc261853b057902ce46f84c30ffe1c3446d832b075211341f286f30a59027e20d832f01660a3416588d10d5e1ffc261879506921bcc3a2848f01b610f40ef81b108d2027c32583d511a60614189831b07b5046e46d821f0df21bcc0b6811b0b561234028856b040e153c1c6886910f6063a10ac29908a108061de818683732fe40dc40d381a62cdc52a88d1169a1cc410080b5042909860f78116848f1c142e5410591a21ad446f8463048e041211ecaf1047a235a129caf111ae235456f815d04a509762e0812284a70b8c240821684a3008400c82d481131e3c0444073981a134c3a78073035e1cc405a861a847b235456e8433078502263828088846f087c26b423582ae3122117c8d71102116a112cc0d044908a6154853902f103be14d80ee844b055c22383e70419088e1de820c842f295446882e30b0a124c17f809907b9037660680dd046d08561ee849284170b6c4714095891202520fdc64f0b1e0b441d284ac83cb0fdc34f41d98bca187a0cbc515032d06766108c230f02154c0ce852e839f0a1c0e741c591a629b407f8074829b33940a641b9824e01c20d4c0750e610676155819c82fb05f415641a199ca0c620a1c4e50285067e1ff817282a31e64327815082e703f40b941959992238c62a805d0ad21b6c1368c4918b606520cec67f0585065e1e6840901721af20cac64f0aae0b6c0ca41438d9601742788569028505165fc8144832b13c40a64187877e1a22013c8b7004d05f62fc8672827f15a417586db09ce1e6424f813f029905ce07d811e82cf316c04d835082cb034c2fc804e82a3337465d80fd0ade047c1ff80fa80e313942b486cb00e1053608a8cdd029a047a0a1c1150db6050c08f414d863203ea0a1c55901f5050660684e106d6180209fc67909e504b66308c728253317c63941178a1211ca005c00b08e5045668784ae81fb343c25e40fb9a1e1052030c38b06c201842d8408d811a088a075c1a502f9039e3e88644814f029c2e440d78c56094a062c30911b902ce15788e4815b07ec46c408b865a08f2044c0890115025627e85c4811f023c46c407983b2236a03ac04b081d01a6397807880bb04a40b0404b855a1762013c027116a2392014c53d11a9009e4698029004e0f8c0564027886229b456e80d3165a2cdc2b385e1085a00a4471804b11a6009c07b82b317f22384034841318f2017c1578c5519ca310c04a804b11a6009c47182af1886017c6728c5500d201742618a6d15ba034c5968b3705b60cbc66485670bc2235435680f7181a2fe428488e1082631e465b841f0c42023c45a80751a1e2dbc1054095968a2d3445a8d0f16de134c47182db1992303465b819502ce050202ec431004e2fe446980f711aa29b42b38add01a61784596842d166e101407f8a57081e085c15986010052238c02582db19922384034841318f232dc02f8c5519ca0abc62182eb09ca1b2c278805d004e0acc5fc88d514da159c56e80d30bc22cb42168b37080a234c07f8a57081e085c025802911c201a4209808f16de025202ecb6f168a2354536856715ba034c2f0842d166e085c47182db199230345fc8cb701be02bc6008c5f045e017204ac8e305b6332465b8c7911a6315430082af18860bac27286cb09e2017c6728add080a235407b8c0d012a037c1628c0102c214bc60a8c5f088e0176638805c805310c4469802916de29b42b38b2d03de14dc269806911c2238c0428ce5009603dc159841318f2315406288d3004e31545fc80f7181a00a45b78a6d0ace2cb40f7853709a61d3c159860100d202cc26186af11c60214672804b065e236c31088e1082631e404788b500ea343c1e68439035e310c15740c581f62cdc1ce82af1886050445a8d0e816710c446980f700522dbc536856714ae143433a8b2d166e0e7415985e10a6e134c471808519ca012c4708069082631e462a82af1886050445a8d0e805310c40138bf911a603dc6068a6d0ace2b7406985e10a6e2cb459b825f0e9e0acc300804b00d2236c31088d50d5a00a426188e3065e023c03a83cd116a343c470841318f2017c62a8ce50872050c15740758136006430d81c10dc60e2c03a405d8db6312433c8c5b199e31b466e82e9063232ec16c856f04dd00a6471802711a603dc536856715ba034c2f0853701fe295c2ec825f16862d3420288d500d217cc45a805f18aa3394687804b17f230343a782b30c02236c20f8b4311c2104c63c8b2d011e199436a8c010812305421c860916de1c9a013c8d300ba07e404b88e3065e))) (q (ReplayFast.packedGroup 6 0x33240118cb705b60cbc3ca828d0066011421988b50806039462a82bb05722cb4247840716de29b40248ce5048a053c0a9860b05e202f4001824107b61b940fa81e301aa175a022c0230012237c45b8c791886104c01f88b515e22b7c0ae88e305b632dc46c81e503b2082446b8c0d11b62d146648c55165a2cdc5a680d304b6050417584e50d9613c45b782230652055c02e81508067078447188db083600fc46f800911b2008c197828d0f2a32dc46888b718f2235c4408413188618b4314862b06da0ae462a8033008a1c14536804d048a054c0a785ff017a17bc1ed86e5002203e2026c8d70866238c46c862d165a0b6c0f28af1199233945b780488067008c0f088d10012237c45b88e3065e236c20d88d90c5a0394203803f18aa0ae415d84030c5618a41468795077e32dc46b888109862b7c026824502a6182c0a782f10bfe02f419d8241043e040c1ed830700f2114c019801104e61f5c0c58762809b310c0f28af103b2082446b88e311b218b45968b3702ba034c12d814105d62d145a688df116e0b6c63c841319923394038816116de0ca2024cb45166e2d340ec8c0d11b60fdc30e84d3038605040cb81428047234446f88d711b2130c35788a10186008c56f859f008a191a011c8b5007e234400488df116e315446c8af102ba008c67281e503b208241f68bf9099631e446b8c0d0826310c5968b3701a6050417584e503b2057459b80d3168a2d345b78329002e0652011c8df0186236446888d709861abc01180450509008e01f88e311b6237c0f0833f0f2a0edc4688009048a23641f680c31142235c44084c30d5e008c46f80c30c5a12c40a9817f07b604c40894023916a054c1d880230676087c183864d014a0a0421e864b05360474034834302da0f6c25b80330f6e1ee43888272808b18a40af84b0807f10c40f040038766238c0f0833f11a2237c26188db083611442f7805106de0e242f686470b320a6c0018158804b235446f8871114209c2004c8d1009a235435a81e111c6236c20d823b062600fc1eb813303f2041c029800900920094024803f11b6238c1eb805303c2002408381f9031a0c4c11d832f0802015c0dd84dd043a10ec07082e505f6011202bc8e311a20784026823b11b600fc09983d711be012446c832f0802106c0fc85ed04660a3400188df0f2a130c46a86b500ae0f0443a877701ca02b41a7829b01b1015e00188df0986235435a820f04e20a6c077830708a6087c3bb81f306960392012c193065e0f24012840103760e1c26e843b05ca015c0d584cc809310c40f0402591c607841eb88db065e10041c3813308360f2430181f900a6064c004823b11a217b402c823300da09fc01281ad099a00a4291403f91b6078401f860311c6027c16d88d9196e0fdc0268add055a178430f811711aa235c2198af102ba010c12d8b45074e2d3446886b5053e237c2098c4319922dbc212815b05d613745368b2d18f2315445a804910ae21d467281b88093332447182db1886295456e82ad11aa10cc1fb85e10c3e0574021811704b62d141d38b4d084a056c17588df0826139436584f103c2234410787c3081a0884601871f0ad21b6c3cc8cdd033e15bc65d864f18b63124223835700922fe45ad87ff08da042c0c7403f809a235c46883bb013e2354189823b0d6a237c0f088e311b6106c46c84c307da22840538067116e155414d8795007e1e3422986e709de0284051821f02f2145c13b818900d609fa053c1a50509027e21881e0809b078407581e515e207640f088e3033622dc1898c79116a236c1b488df08262d146218cc907ee23445b7861d09a602ac65b88d905b61abc2618b2d166e027c0dd8a6d0122056c175804d03c2238c19b8152809b339462a8071024e1c7c5fc8c030ffe0ae4111851d087611b4053804d057a0f54070409f83ca236c47181e1033622d445b80ab165a2cdc46f88d905b632dc57881d916de134c1fb861d18f20da42098c431992027c10b8bf919ca315430082eb00e2049c0488a6c81d703d40b440ab83ca2bc40ec8b6f09a60fdc30e81e111c6066c45b8c79116a236c1b488df0826310c66488d111b21abc26183ed17f21804175824d19ca02ac0d280eb050a2cb40938adf09ce005c62486530db609b40b9864f18aa316a055c8db0336078447188b50626236446f88d1047622c4459836908361e5405587ab0142028c15185170b8e0d4c07240ab91a21abc46f84c3014a22841a683490faa1f4437b864b08f20a9c30681df0b3a0b5c35084b1072e02ac092849a849b0784471833702a5085e19b8152833710c40f0401798020d5c5368b4511b62954468815d042e005c3cb819b04cd02465a28b4d0122236a0f0c59b11b902be52a8add055a0fdc0f084d317f21d3c46a81af049a02ba14bcc0d04421b4406e427191be130c10787c3053905be138845281b31b9c0f9404f91b629541fb81e1009e0ef40b24091812210cc0e1407f968a236c2b0816f01b21e5a03dc8d50d76118202bc8e30266014c03d805700fd08063538200809f2d1452a83f711a2078432b819b009d0a4e04d80190aa606fc2a782dd0a010a4616a836682cb05940f2428788ba05e200ec01d0a69005e00b801b0cb5065e6068196814f11b443a80a684a7007412942819142036a0a8cc4918b615a4135815084f3) (q (ReplayFast.packedGroup 6 0xefc1928b6f14da315427286cb09e2010c2b480710db633943cc808519ba2bc40cf856f1976193c62d8c49008a30340ab801b030e007c353820d0c1e0b544058718802f078401f8001000622cc36488d111be22dc22688d90d5e188444084130986036c205848f023a19f45b7810d14da22c400b8b43006617bc228834903be058c1d085f5021e0db411f80c302920fc41f584d906bd01160f088e302a60cda021cb6f14aa0fdc59681ef055a10b42f888d9083e23440b0871f000a300c5a1832b008d00fe5968a5515be0ab459b83f703de10b446a88d911a21abc001862111be22dc3648c791102104c0048261083e130c62181e11992238c01f8411114232dc15d82b905b60cbc1df8c55051a128c192841b082e10345a1825f04b62dbc086839d14da00cc0ad849305d61e5c601871f00e2339404281530116090c431821f05060cc201fcb2d15be0ab459b88d5000622cc46888df116e1b2446c86af0c42220420984c303c2238c06d848f0cfa2dbc0868a6d1162005c5a1839d006611440ef81630742127407a812f054500ce46881e118aa310c52a83f7165a07bc56f82ad085a134c1c1815b05d6139446a88d90d5e000c310854d18f2002420f88df0986332447187ff060e143c5fc8a831802049c24985690f2e1b6c1ab826d1892316c327817319ca0214122886305ca0ccc18987bd08ed008e06581d6802f197c330866300fa0a6c0b18182801322d446e400391ba238446c88db03c2005c0dd88d111be130c35780030012029c46a80f5008500260f0843103c2236c004800311c6234446f88b7004622d416d8cb718f20fdc59681ef16de1abc2098b451886332462a803315ba0ab430f861d166e17c45a6814105d6011402f8ce500e205842818b5b0f12190401f8072808b310c00488db002e2dbc52a83f711be000c0d2803315ba0ab430e8b2d03de187c2f8814105d62d1459b8b4d11c6315416d8c7911a2130c3578413199204f402281e111c6017a022cce500e2058428180df0f12103412b8a6c80870784151403f856e2fe2019c1e111b61bba011c1e111c60b6c65b8003002e002446f88b718f20fdc59681ef16de30342098c431992235456f8001010a0ab46728c550c3e18742f88141032e017445a843100e1005e46888df09861abc00b88a1018600cc46881e111c6236c00181f90a0a237c0e9808301ae005c30b80c31142130c357818d01ea145c052816d00d2008a019c8d500f6167c3a28646804704cc46f879507b613bc293858d0f61005e45b81e1196e005c01188b508622d1400183f715e605f446d88e3165a2cdc5a681e103b2082416d8c7918aa002446f84131886332402f86ef19ca2b740ae871504b60504175807102c22dbc06f402383c210c41fb88db11c6234400488df116e078400181f90a0a005c45a8b2d03de10cc35784c3065e106c072841114da013c056826105b632dc63c8c55181a104c5a28c431992017c3778ce515ba0c440db8b3704b605045a682eb00e2008c5b780ae8047008c46f401791aa000c46d80f5116a076a001c009181a237c2098b4511b6310c66488e314aa234446b8af103ca236410481d90d5e130c45b8c79007e000c2f88b6f165a096c0a08a6d166e0bac048805d09ce22d4022800911ae236401f800311b6234446f88b7116a104c62181e515e2076410485f104b605041758c0d16de29b45968b370122017427381a518f2130c3578b45199201241f680a705022fe456f8223002e312432986db04da00cc27c864f0aae13d4021404983c2002446b88d9007e000c46d88d111be22dc37688b50826310c52a81e515e2076410485f104b605041758c0d16de29b45968b370122017427381bb18f22d1466488e3196e0b6c19783bf0d963154278856900e21b6c672879919ba067c2b78cbb0c9e316c6248157044610cc0248411064a0ae40a982a3087617fc016821900fd012646b88db00062dbc00488d9165a2d146068af114da079459b80911886238c01f88df116e31542098c79196e332416d81d9041217c412d814105d6017427386cb09e222d42b486db0f3233740cf856f1976193c62d8c4902ae088c219807119ca238c0f0832f077e069446886af11be130c21e811d03fa0ae41df81e111c60cbc46d8b2d16de1bb40de81bb14aa147421d8529005a01fc19283ea808b235456e823d014e057465b82db0d9613c462a85690db61e6466e819f0ade32ec3278c5b1892055c0a2801b0f2e1afc0f3404398f2238c16d8cdd18aa067c25684c70add00ce6068b4511b6295412e8190800700fc468800911be22dc63c88d711b21abc0f28af103b208246068413168a310c66488e30006235456e843302ba010c12d814105d600cc31686290c560db404a8745018632dc16d8c55165a086c272823d00ba1b2c2b484f10db61e6466e819f0ade32ec3278c5b1892055c5b78797028a18dc15b4033916a310c00481e515e2076410488d7000623542198add02ba010c12d814105d600fc46888df116e31e446c84c30d5e303420981e111c6236c20d8b4519922cb41428cb705b60cbc1468c55027a139436584f1043601742b486db0f3233740cf856f19762dbc3278c5b18920514011c7ff0d7e081a001c03f11a2002446f88b718f2235c46c84c30d5e0794578841303c2238c46d841b1886) (ReplayFast.packedGroup 6 0x25c66b8cd9072a0a3c05d81eb03d20e3a052c8df0186228404388df11b6235c44086fd11421adc38784890ed60aa424e81d50a82024c0a388a9114a1ff416440a391aa21d411640a182021a2a04fc333101e07fa046c08d0a5d00962928024812b1e0c227409391be13043eb8398811b167c356808c806f237c34080370201024646a8add0d39023e288845e8117310c09385b91886237c2b4812902ce0d1a038caf111ae01c4133408394da189457888d703ee0854240807680e307c4271406186a20184038407f8ca61b1c096407d981a037c2dc807c8087303428a804280fb01d41a880210032073a039c4d300e50116621807518b60112039c16104f201ca005c5e5001501ee02985e480a301442f240798c261092036cc4300ea316c096804500b31b6c2ab8058808b310c0364043981a010c022836b0b710126606801701720122038c24b0369005646f829d05360052036c071012601b203acc0d046901c662188df0c9e08c4036cc0d03f501ae07d81270dd6012a00ec297003a048a030c021003218e2001c00311a501661368058809f336c027405f965a10b2024c295009101763a781af0ad209642788047023e03ec02587990db609ac63c8c5b116e0d445b883aa80b313d40a64049809206bc2b486db04da0d8c1a88c5b0c9e155c27a8047023e03ec105804a80af1e6402580fa80a70fdc0be81e480a318942b381a2809f337c1ff404d99ba03f2025ccdd034101266018606808f339408a4045879a1392021c1c709c900fe02587a880670e9c3d4402983a2037200dc01b0351008e313816e803f19940f8401b82ca137a00bc25b0281002626983830281000e00188b511b9000e0018226800b332465e8ccb19be15bc0cf400383c210c447081e1057a000c45b88dc8007238c46888df0006005c1b282db196e2cb400288d714aa0fdc579817d166e07bc21684130012236420f8c43199231e400d8add02ba23745b7808f0706134c536801f17f218041758023024e300427386cb09e200a4672824f181a305462a85690db61e6466e819f0ade32ec3278c5b1892111c2e082248053332447182db196e31e462a807080472954468873104a603a200fc8d10d76237c26187ff03ba00a43868105004605e200dc1e111c6234446f8003002e0d94197800515e6104c0048a55077e23745b7808f14da006c238817b081a080414d8237064d006e1fb8b2d03de235c579817d085a134c1c181e111c6021467281a718f2234446f800306ca0b6c65b8b3711b2107c6218cc90d3610940ad82eb00363154038401b91ae069c0b0871f06d2072c6014017802e22dc46e401794aa0fdc59681ef000a235c579817d085a098400188d9083e2cdc46a81a715be057434d84a904b6237c20980091886078466488e311a231e40428ce511ba2dbc2128a6d02b60bac00b8cb705b60cbc00d841104020834601871f18aa01c200dc8e305b632dc6218a5507ee2cb40f7817d085a000c46c841f166e23540d38adf02ba1a6c254826104b610940ad82eb11a21abc31081e1010a339463c88df0986332406d848f0d0a052c206820d18061c7c62a8070802f237c22688d90d5e188426180a50502030c450863109de192c1b6828702d9001646e81e1057a234446f800311b2188436488b3002e006c44f889d007e10440f088e306ca0cbc16d8cb7011e22dc22686af00120fdc59681ef0986332400f8add062210b459b8b6f018a0e0c2698a6d09fa3154023800519ca0ecc431885710c21f0c019400596de0784471832f05b632dc63c800311b2237c209841f11a2130c5968c431992011400283ef073a01840ad8043027d011646f8413188629544688c0d02820bac0388161035e1cc43a7807517f201141ee40478822237c45b8c79089a1abc310841318860a34251841b03620e740ad82eb008e1abc35f80b2808f2fe4093807119ca218c42b88610f8604841238178808b1ffc386403f91b206741498579037d007e46c88df0036227c20881e111c62344001801706ca0cbc16d8cb7011e22dc63c86c9089a1abc3108413001229541fb8b2d03de130c6218cc9077e0c942068b6f018a29b427e816518aa10b459b838309a600fc00f8b2d14aa059459b88d9073a06a423886ef15e1007e0ad82eb008a234400186210d5e031427e81e111c60cbc45988df0d92153422684c31886058409383130476001400f404580e23394042861910c62184019403f98aa0efc46f889f08220784471832f05b632dc00188b311a21abc31088b70d92153463c844d0826130c6218cc9051a128c20d839d02b60bac01f81e111c60cbc4688085048a18640a985ff10c621842b2821f0242262c23d403f99ca01c40b08127062608ec00f403382421c1423d85cb043e1c6a00fcbf90dca1c84059887508da1dc4380811b0e81006e46888df0006005c1b2808f116623643578621089a130c0f088e30842123c2a486830cfa0db404a828b02da006c1178467090617ec00f855b0f860efc01980c50d1a22c41f5833d0ad617bc3bf850f089d00ce097868c803f1f4440587f901e1006e46f88d90986122c371401783c20af452a83f7165a07bc56f82ad085a235400188b311be22dc63c88d9082600241308c4303c23324471803f0be2000412d815b05d6005c20888a1113e227465b82db065e)))) (q (q (ReplayFast.packedGroup 6 0x16b4012400791ba001c45a88e4800f234c46e894f000e22dc19c400791a6237400388b511c9001e00e8c0d11ba0acc5fc802715e2235c5b788e31992177c45b88b518f20abc4708c5511be310c209803311ba22dc15788df11c2104c6218c55057a31e445988b1116a3324471801d181a2fe40138af111ae2dbc01586c90036130c35785a714da1464288862500a2117c01c8cb705b6017c59684d300121d3c14a86cb09e2011c05580fb00961e6436d8569035e3084611809b0032154c297878105a60704102813b000d006e46e88b7055e237c47084131886315463c88b51992238c00e8023004e235c6068bf915e22dbc52b81e500f6008446e802715e2295c03d81e50056188445b82af11be23842098c4318aa0bf463c88b50bbe332407f801d004600ec6068bf911ae2dbc4508b2d016e10b400484d3052a29b40fb801b041616e404580590c9e316c06a826f06a1008665b82db00be2cb426980090e9e0a5436584f1008e02ac07d804b0f321b6c2b481af0042006416a803d03ed00ce46d8b430656107c36480330b4e00e45368511196e1894028845f05b6017c29784d309c20a5402e8b2d0a9500ce46f8413188603fc00e88dd05662fe40138af116de295c03d853709a6180414a8033181a2dbc46e802715e201ec29b84d311ae236c20f832b1686022c398808280671b6c136803308262fe446e82b316de009c5788a5700f614dc2698601052a235c19580ff003a008c606820b00b2193c62d88a111b6107c5a188dd004e2bc446b8b6f14da020c39885b9017e0d440468ade8073030c1ec402b91ba22dc15788df11c2104c6218c5518f222d466488e3003a009c5788b6f007e237401586af055e237c26188e1057a0bf445988b1003a008c01d802711ae220445080c30072060406d843d0c96210431982390c9a0d2412486c505361494290852301ce120c04a403f996e0b6c596803f0c4a29b201fc203168a2fe40ec800900ad00e646f80c31142237401388d7110218a431586a10d4a1d141b68069091204dc1c985250c1900ae15788df11c2104c62a802b17f22dbc46e802715e207940ec8b45055e310c0398b2d0a9500ae2b48c551886237c470841317f223741598b6f004e2bc452b81e503b2134c3008295116e31e45a288b50bbe332407f801d04160164596864f0a96316c015807d03ed00ce65b82db016500ae6068af111ae0354536401d91ba12cc46988e111c60abc46f82bd067e237401388d7003a236c364862100460edc01d88810656177c45b886305060bf40a98269048a025c248829b043e0bc404f83c707961c6417c85650abe0ea40bc854f03aa1b84382842305ce08fc0c484c101e615dc32680bb07160d540cc8071007205da00ec8dd003a22d44724025809e02b200ec8d314da007445a88dc803b00ac470894f012e027c12282f111c60cfc01183b702a612441e5803b05fa09cc0378c79055e237c621802511ba009c46b88811166218c1e2801d017a0a8c0bf85d700220a242c386e10e0a1e043be812b0e8a0a9406d83930d8a0a6200ec8dd004e2bc4028809701fe23842098c55129e0bf466488e3057a2b7c011803b181a0acc5fc88d716de295c03180a7007e07b42698b2d0c021d3c030829504a201fc0698c5b04da193c2788557000a013413280ab095a03ec00e804f168a16b43108719196e2284060402b916e2372012c8e111ba166c01183b7004a234c17e8245012e00ec139894f013e054c46e802711be1ab446b888111c602f4151817f0056004443182890ec21b84382812b0e8a0a942cc863e804b008c01d81708047237401188b511c9008e06b8bf911ba0acc5b7802715e22b7432e88d711aa10cc33985e514da098c01984d30c02036463c82af11c231546218413052a03740118cb70d96009465b88e1082631545788add0cba235c46a84330ce61794131803309a600f64718cc905b613c4596804700f201ac0554025965a035c06c88e108260abc6218bf911ba0acc5b7802715e22b7432e88d711aa10cc33985e514da098c01984d30c02315414a8c79004632dc36588e305b6332427888d3012e253c04f80dd057a03fc3568c0d00f2184c2dc81270ad21b6c3cc804d015603ec02785ad0c9e011462d820d01960d4452b8621045e031401a855f0e3214bc288829b0a9e016a011c0dd01ae03644708413055e310c5fc88dd05662dbc0138af115ba197446b88d5086619cc2f28a6d04c600cc269860118aa0a544a78c79057a234c07f86ad041618bc438859f00ce00942ae8a570046310c32e86730bca098c01984d317f2115c0938cc900da2cb4106402391c20a6c01e80c31142025c17e88dd004e235c44083b303fe091404f80b10046148c10f84c1042202bc0bc8455019e032405488e30e321de421183230e1e0bca06ec8b511b9036645b88dc804b237401388d70c5e2354356802481af237406b88b511c9035e46f82ae81ab2b7c46a8b2d00c1034e1358c5518b5032e46d8b4517f22cb403e40bf9686236c1a881b50042006414840b389e21e64023804b0159015e14a854b0d9601cc2788569008e1b6c02b80aa815f008c13e80be815b03ec055c5df023d0186131801b0b720182038c1e902d60732030c35100c20084055401d981a2fe446e802715e2235c5b78071003902ae00c8544814f) (q (ReplayFast.packedGroup 5 0x49409c85a90222169466c8b4503b2134c00b8b2d052a152c39881610ad21b6c24f84f1002232dc05e80c303920fd2008c019002601d43cb82e3005a07c2006c05b003a0ae40a988dd0042235c470800f06562204001809700b2237c00682fd03fe069428e802300220334338848506e604ec1fe402d84c6295c0228ade803f083400f803515bd003e02d800301fe003c02d80310576054c471833f00b2001c01088d70e4223840018097017a0a8c2838023005a01540688189007e00f42088186801f238446e88db1166008446b86c9000e1c84440805911be00c4031803111c6238446e802111ae001c39085b500b2236c31086c9009a0b6c1da8cb7083e2d0c19f8cc911be104c62a805718862dbc05c8af10006303402a802314da0a8c2b3862500a204642c886c109c2134c14a86cb09e2019c2608037002a003c3ff8b2d02c2295c2b481f10db61e5c0304067800e008446b88e11102000c013868a80c70fe40688587093a00fc22f876d028e0a62030c01900ea004a02ec2db003100d601a8b4480b7166c46e405991ba0abc3284057803a31e2027c02111ae001c440856c804b1b2c3758024809b001c01080a4809711ac0034049810e001a006c00d0005008e12a8022808f028c003404584ea001a01fc101000d00f6213800680770fb400340398b9e001a015c0e3000d0096278802b009600940554031857a136a003c0070005009601280fa801b00940064019804a0062017c02500910016012800480570094023400d801a001c46c400d801a235c01088d8801b2394217802f00561044470802711c600fc46a83b700760214006803911be0af41f482b902a61c84440860b0062087c01e88e5085e237401f88d5005e00ac20888e1004e238c01c82bd11021c840a980110546236408084bf04560caa01ec75d08de1c0c084803d0c0a0d6c0ba403f91c62394217802f11c2009c015841111ba00fc042800d0072237c15e83e90572054c39088810b6a182c022848900220134008822b0545013615188db030a00d438c81790536125c16682f8808b238c208875d0ba211bc38187350212173401e403f91ca10bc01788e1004e00ac20888dd11b20abc44088e111be00cc3ca403d91c61d742e884850dc21dcc09a827b069e06ca01cc8e5055d00ce47085cf014100be19a88e48057239421780e511c2009c47282af11be0af421188e111ba1c842da88e30836236c2b2832b11b1009e1ac809e8027004c4704025916a2372009cc550826084a006c00d00260a8a011c155013a00ba004c42d00110086001802711b900663cc8018803b22dc46e401b95e2024446b4019809a) (ReplayFast.packedGroup 4 0x235c002888105be00c402c88df11aa0cd400388750042235c39088e10b6a220446e86ad0072000c013804b0766158c0198047058e130444e85fd023a005445983b8800b001c01088d70e4223842da805911be104c62a801d18f22bc400588d515ba197418685e511ba1ab42198039000603fc6218b6f017230344718cc9003200c402c88df0042235c46e803911c2001c39085b50536000c04b80ff001e02045a28b2d16de008457888d515ba197418685e5085a134c018805911be23842098c430a961cc400681610ca6034c00e8c7900b2237c470800d0026310c62a841300422bc446a8add0cba0c342f28b6f00120a54664849f0aae13d4664801d18f2016446f88e1001a004c2ab88e308263154621800504ca12b400d8a570056004200dc8d50042235c2198add16de2bc4606802914d9006646d8b430b221b0420f86c90c42031406385ab09c2134c026886100ee0a5465b80890e620b6c365864b02c213c452b8a6d0ad2088436d8060802332dc02e400f800e008446b87210b6a22040018b5916b6079c34b80ed01a21a2c020400d80b2310c01088d515ba1974186854b16de1cc403a8797003629b2005c00301fe016462188df16de23740108af111ae015c02d88e118aa104c00780b50b0a0cac53686250016054c4718cc9001a))) (q (ReplayFast.packedGroup 3 0x13c04987390e1d0026000802115e2179466488e318aa016446f88e108260014005801d18f2310c5b78cb700be0b6c269801702c2010c01240018042235c003800911c61c8447085b500b2237c5b78011001a10cc2c288d500020f7c398801314ae1ffc1038b430b45004e5b7802111ae0044006843311aa0f7c3988adf00062cb40e24011800e008446b872111c216d402c800f000e1c8446f88dd00422bc446b800314da07dc1318a5715be1ffc2368875045202642d085030d92023c2d3400f80422bc446b800314da00b40fb400d96de2cb403c400b80422bc410440098ca22372002c8d300b6237400588d50042) (q (ReplayFast.packedGroup 2 0x400e800301ee234a000c8d90bbe0084578805311c20164004803b14ae001446e802111ae001c2c1800115e217946648c5511be104c005801d18f2310c5b78003105e017c269802f001a02d42c2800f0f2e234c53680ff165a007a006c05911be001c37e88a10042235c002872111c216d4440804900ca) (ReplayFast.packedGroup 0 0x8dd0ca2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800084000008000000004004000000000000020084820000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800084000008000000004004000000000000020084820000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800084000008000000004004000000000000020084820000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 77, 83, 86, 91, 101, 158, 170, 207, 230, 235, 251] 0x800084000008000000004004000000000000020084820000410000000000000 hsat ?_ (by rfl)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ false
    have hv : Q7.OrbitH7.ext p d 41 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

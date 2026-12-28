import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635469893)) (.fork (leaf 0xf21a432849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x640a813024043084)) (.fork (leaf 0x14227448821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc157b2f4)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f636c6985b)) (.fork (leaf 0xfa1d439855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62d459893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdd5b3364)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1de1bc35867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc558a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1aa2744a815) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x122894)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12622c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1478de))) (.fork (.fork (leaf 0xea19431845) (leaf 0xe7dc8250)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1b435865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a473869)) (.fork (leaf 0x16625449883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea15429815) (leaf 0xc8589310)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc39867) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc5d8b3)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x17a2744d81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe2dbe37a)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xba16c2a853)) (.fork (leaf 0x1822c4578a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x110197) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x124898)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19623c45883) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb8569236)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023fc70881)) (.fork (leaf 0x14227c4e899) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x12b826)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69893)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc4d82302)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d432855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f636c5d89b)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe05b924c)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c437869) (leaf 0x107607262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x123896)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ce394718a3)) (.fork (leaf 0x19224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb4561234)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xeb5cf252)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1942682d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622a452889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e43b839) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1be36c678cb)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13a2544681d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1288a0)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdb5af24a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c718a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13b846))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbd5732e4)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5b036)) (.fork (leaf 0x1822844f891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12c8a8)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21a432829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12620c09803)) (.fork (leaf 0x1c629c51883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc357f23c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762dc59833) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdf5b724c)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2c45788f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd1d9c336)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x202384688a1)) (.fork (leaf 0x18624c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe95cb252)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239c64869)) (.fork (leaf 0x1a62cc49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xca58d240)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc33837) (leaf 0x1368bc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1be35c678c7)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe3dc037e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc31853) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c457831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e638c698b3)) (.fork (leaf 0x1b22644b889) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd95ab248)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239452865)) (.fork (leaf 0x13a2444688b) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xba56d236)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xf15db256)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a22c448889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc6d8623e)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1722dc5a8b3)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12781e)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xba15426845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141852))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd5da4246)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e639c718a3)) (.fork (leaf 0x11e23445883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb6565234)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xed5d3254)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 1 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be35c69897)) (.fork (leaf 0xe21bc3582f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1422741081d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xce595242)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1378be))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe6dc6250)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2744d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdc5b1360)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbf57723a)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x79072)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf55e3258)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635469893)) (.fork (leaf 0x1d21e434865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844e821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f636c6585b)) (.fork (leaf 0xea1cc32855) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc59893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762744d88b) (leaf 0x145683286))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12689c)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023c4748d1)) (.fork (leaf 0x10f195) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd159b244)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x116a2b)) (.fork (leaf 0x18622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb155b2b4)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023e4748d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x129822)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16625c49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba15422815) (leaf 0x120890)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xee1cc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da394668c5)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17a2844e895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe35bf37c)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x20238440861)) (.fork (leaf 0x1622bc54831) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422644b889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd85a9248)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1962ac45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb956b236)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x5)) (.fork (leaf 0x1822844f89d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xf05d9256)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16228448889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11f88e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de39c578a7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148689288))) (.fork (.fork (leaf 0x10915f) (leaf 0xe0dba24c)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021c437831) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd4da2246)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb5563234)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235c63897)) (.fork (leaf 0xe21bc35867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22c454889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ba36c6a8d3)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe65c5250)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023f44087d)) (.fork (leaf 0x16e2d459893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdbdb035e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de39c718c7)) (.fork (leaf 0x15e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11d80a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x6a054)) (.fork (leaf 0x14227c48821) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf45e1258)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c69853)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc3d802fe)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d432835) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17a2ec4e89b)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x146685286))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdfdb824c)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x10a16f) (leaf 0x106605262))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2bc5388f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3d479873)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd2d9e33a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x13224444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb355f2bc)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0x130830))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xcb58f240)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e43b869) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe45c1380)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc48831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e638c59873)) (.fork (leaf 0x1722644a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12581a)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744688b) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbc5712e0)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf25dd256)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x12e25449883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc758730c)) (leaf 0x1171bd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23746689d)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe25bd24e)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xea1942a845)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd65a5348)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca38c62865)) (.fork (leaf 0x13623c45883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11b806)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023fc7e881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xee5d53a8)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde1ac3384f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xcf597242)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be35c6785f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe75c7250)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21d439835) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4e89b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdcdb2362)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce38c53867)) (.fork (leaf 0x15e27c4788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc05792f0)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x12d82a)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a432829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844e821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439835) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62744d893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12681c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1bc3584f) (leaf 0x131832))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023c4768d1)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x140850))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xd0d9a244)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb0d5a2b2)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe7dc838e)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3646a855)) (.fork (leaf 0xda1ac3284d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13625c49883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x120810)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc39837) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ba354668c5)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1181f5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1458da))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe35bf24e)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc31853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c4578a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc718d3)) (.fork (leaf 0x13225c4a889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd7da8248)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19626c45883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xb8d6a236)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4e891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12b8a6)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c69853)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a224446889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11f80e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d432835) (leaf 0x13583a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17e2dc578a7)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe05b9370)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c437851) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1722d41c835)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f63d479873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd45a1246)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb4d62234)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x110a1f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12a824)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1b42682d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1b235c6a8d3)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14685c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe5dc4250)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f63746d85b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdbdb024a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c71867)) (.fork (leaf 0x13e2444788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbdd742e6)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x6604c)) (.fork (leaf 0x1c22844f891) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf3de0258)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3182b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14620c11803)) (.fork (leaf 0x1c62cc51883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16224447889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1cc2a835) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x14227c4e89b)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdf5b736c)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ae2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd259d338)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb2d5e2ba)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148860))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe9dcc252)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b43582d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c54869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e43b875) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de39c678c7)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe45c124e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c457891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e638c69873)) (.fork (leaf 0x1422644a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd9dac248)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xbbd702de)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x87)) (.fork (leaf 0x1822844f899) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf1ddc256)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21b435865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c72869)) (.fork (leaf 0x340580a012223846010) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc758723e)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ea1d432835) (leaf 0x11462126a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17a2ec5a8b3)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2744d895) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12789e)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd5da4346)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1da394718c5)) (.fork (leaf 0x13623445883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb6d66234)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xeddd4254)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1bc35867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc558a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de39c678af)) (.fork (leaf 0x1aa2744c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xced96242)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc6d8d3)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe6dc638a)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf21d439865) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762d459893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2744d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdcdb224a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ce38c63867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbfd782ee)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2102202402803004)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf5de4258)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a432849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11620c05803)) (.fork (leaf 0x15629c51883) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12223c46889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b632c4d85b)) (.fork (leaf 0xea1cc32835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62744d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdedb624c)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xde1ac2782f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc5382f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4748b1)) (.fork (leaf 0x115195) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd1d9c244)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023846c8a1)) (.fork (leaf 0x14624c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1298a2)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1da1b435865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23a473869)) (.fork (leaf 0x1a625c49883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3946a8c5)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744a81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe3dc024e)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61dc39853) (leaf 0x133836))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xd219c32863)) (.fork (leaf 0x1822c457891) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd8daa248)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3a472865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643274))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb9d6c236)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x85)) (.fork (leaf 0x1c22844f89d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf0dda256)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a228448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc658523e)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1942a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2ec578ab)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe0dba372)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23646b899)) (.fork (leaf 0x1021c434831) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd55a3246)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1922a444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb5d64234)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149862))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 6 3 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21bc3584f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13783e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2744681d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe65c5388)) (leaf 0x1de344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdc5b124a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee39c71867)) (.fork (leaf 0x15e27c4888f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11d88a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x7506a)) (.fork (leaf 0x1822844e899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf4de2258)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12222408809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14224446889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc4581300)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2ec4f89b)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x146685508))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xdfdb836e)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e29c4782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x123816)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce394718c3)) (.fork (leaf 0x15224444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11a804)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b43282d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43b859) (leaf 0x11762744c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1a233c668cb)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x128820)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f63746d8cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c457831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e634c59873)) (.fork (leaf 0x1b22644a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12589a)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2744888d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbcd722e2)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x4f01e)) (.fork (leaf 0x14227c4c821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12c828)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235462895)) (.fork (leaf 0xe21b43582d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13625449883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13a26c4681d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe2dbe24e)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1cc29833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x124818)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15623c45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb7d68236)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023fc78881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xeedd63aa)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xde1ac3382f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xda19416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c5786f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x122814)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220430841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14785e))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe75c738c)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x143856))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdd5b324a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de39c53867)) (.fork (leaf 0x19e27c4788b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12d8aa)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ae441f446984e60a6a233c7cd155e1f2a130c26113e91196217832488c727c434389b30d59118640a829488bf1a1c4fc4087810e15744f8445d87560c944fc445b853610743af87d288b30f1c1e7809507de0a6222bc83d0492210a22ac9f1136a1ab2229c98f12e511464f881590461113e3118652889b1da441e444b908a2ab4421444993621fdc41e444193f225e455d8974885f235c46c8294883b1f7c3ec829a88170c3c41e83fb936227e21fcc5c113d90fde42683f684c3098441583f790a20a6a1fac5c513d90f9631188d90c190f8632e8a950cad0f7e08c811b05310f663fa87f9052909864fa882704c220aa1e9c31507870c341848292877b0bc417b8298877739e474442f585ea337a1dcc2f519b90ede17a8cda87630bd466c43af85ea335a163c2c717f50eb61638bf8874b0b1c5fb43a1858e2fd21cec2c717e50b5e16b8bec87370b5c5f5439985ae2fa21cbc2d717cd0e5616b8be485c30b845e8439385c22f3a1c8c2e117990e061708bca86e70b845e4435d80162f021a6c31316d10d2e1898b6686930c4c5b2434586262d8a196c2fb168d0c0e1818b3686570c0c59a4305860a2ca218bc305164d0bce58c831705e62c2a193c317160d0c964d8876b12090c6e4d88970862b0d8c1a8430b8cba29fc32d43018ea6245c3c142fd822227ba17accd300023352025c9ef021a012c08942e7967e2d0403fc54100fe27d2170cbc505722f1a16bcbe10c522f8a163cbef057a2fc2081cbb1175e2e0c51c8b8481ef2e6407b8b9a8017002c5d58b99173605c4005831106262eac0818b5916d22dec005831305f62eac0818bad17222e4c5c18b8516ee2d9c18d8b5682e32db451b8b6e82072e6c5cc8b4f145a2d42005c32502060c4c5b5831116ba0c2c5a68303167a05c416b82e105ce0bd4163800b1d0e3a14566400b80162b6a163c2c715d10bd617e8af285cf0bd458042e185ce2c4216bc2d7164105c61808b2e82070c4c18882fb06060c145bf8b8116da2dbc5b48b5916b62d3c5a88b49166e2ca408182f305c22c245858b0515f205c457b410396322c4c58a810306290c96189831105f62e545cb8b83170a0c645bd8b6916b60c6e5a38b3f144e2d0218ccb8517062db45198b6e862f0c5c57a82b315ed0c5e1708af8862b172c4f7431396be0aec5b0431185f60c2c5a542fb86220c4c17d82f305c22c6c58e8b1516122c2c5828af902de2bda189c30516550c461818b3886170c2c182830116590c2e1818b3a860b2c8c0018b2486072cc415b8b3286030b5c17d8b1e85af0b9c16b8b0e85cf0bd41738afe85eb0bf417a8af085fb0bf41808e851d062b2a180c00b15b10bf61638ae685f70b5c1798b0c85af0b9c16b8afc85cf0bd41738aee85eb0bd417d8e831d022b2217dc00b15ad0bd61638ae485e70b5c1708afa85af0b9c16b8aec85cf0b9c1798e811cfe2b1a179c00b15a90b9e1638ae285c30b5c57582e105ce39f473d8ac285cf002c56842e1858e2b7a16bc2d705c239fc73e8ac485c3002c56942d795c20b1e4f48adc801727945674009801229dc00542c5801229d400542c3801229cc00542c1801229c400542bf8012299400540078012295c0054005800a285400342bd800a284c00342bb800a28440034003800a283c00340018002283400142b98002282c00142b78002282400142b38002281c001429b93d6279c500429993d227944ff429593ce27ac4fe429393ca27a44fd42918016278c004428d938a002a145c945001509e6464800a84e71e0400342678efe001a132c77d000d09863bc800684a31ddc003424d8eea001a124c773000d091e3b88006848b1d0400142438e76000a120c739001508fe31b8006846718d4003422d8c66001a112c62f000d088e3168006844318ac003421d8c0e000a10cc575000d085e2b78006842315b400341fd8ad6001a0fac569000d07c62b3800683df159400341ed8ac6001a0f3c52300050796290800283c7147400141db8a32001a0e7c517000d072e28a8006838f144c00341c38a1e001a0dfc50d000d06e6285800683431424003419d8a0e001a0ccc4e50005064e270800282eb137c001417389ba000a0b8c4db000505be26c800282db001c26b800482d7001c26a800482d3001c269800482cf001c268800482cb001c267800482bf001c266800482b7000c265800082ab000c26480008283000c2638000827b000c26280008277000c26180008273000c2608000826f115c0044135873a0022097c2c3000904b6160800482530af4002410985760012082c2b9000903e614a800081a70a4c00040c585220002061c175000902660b98004812f05c4002409582de0012049c16b0009024609e8000811f04ec000408d82720002045c0990009022604a80048103024c002406d81220012034c08f0009019e046800480cb022c002406381120012030c0690001017e033800080bb0194000405b80c6000202cc05f0009015e02e800480ab016c002405380ae0012028c0550009013e0298004809701440024027809e0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x27e22edc97713f117664b989f8821f043c4f7410d821a27ba2ebc5d913dd175615b852a8ba717744f744bd8ba627ba1c8c5db13dd0d262ea89ee860b175c4f74171801212f2052c391014a2ee45dd8bb1175e040c0b880a51772040c5d78bb1177617a45cd8b9f17120c145b6858b16dd05c64f6812117322e7c5c4830516da02bc5b740a58da60d245cd8b9902e20d245cc87350da602941828b8b16e20d1431982e706560c5c32e83271606286c582473586922e6436989ed170a2e24052830482e32e0c5c48171060902965b680a516dd1c760ea871b84fe095a28ccd910a32364a38cc701152e1c1238bc9f913661a1c2e146ef816e02cc14946ed8ed6112236fc3a90525044e08989ee89cf0acc3c4850109cd1b6e431886714091b6620a89f68cbb197458b434986922e8a250c4a11c991b562508e4a8da70d245d242e785ce2d0a319c63316a51b464f9803700b20b32366c7af13e51b0e1048a4104191b066a182f91a891aee63e86c318fd1ade6c888531b251ac64f982cb020a0b32356c3c306ce0d5a354c66d03a20a6c353c00505311a9665c872d196d1a766458c8d18fa31fc6388a5518d11a5e6a187e11a891a5635689f08cf30d3c5188358859f0b3c4f946778e521bfa2e3c5930dfd16664f982d314320b3a1c5c2ab065d0d764c4898314090d2e1558497078d0cfe427884b14090cb64f680f1143203b218cc97706271fdc4fa431193e2156422a42fb888e05f420c42e187120e2c4f782d78ab2174a163c6270ca503de19f885313e903d615984e6818320043fe8294801719dc33c82c705ae0c0c5ef82e106960cb400582fb06220c4c5e08baf17862db418c80f516de2db45d88baf167e2d04060859913d903d65a38b5b01ee2dbc5b68bb1175e2d3c5a880f50b8e27ba07bcb6916ae2d9c5be8b9101ee2e9a196c32d16ee0d740818b8c86970d74081834b17222ea40058bc28cf3061c6044677981630621c9c187180d0c0e1c9867706922ea4181834b172519de5df834917462e645cd8bbd176228ec5d7434986062e3c5c68319060b0bcc5b9430385e60cb45bc42f3869219dc33c8303060a1974179467985ce2d1233bc63316a919765898505162919466628007198d193667f80051a010e3e32689ef1b7e0e3c6e0464d9b7e23046e046439c3a109c70f44a1894227e231cce69058a39aa1a6ce71001239ca1a5c32d16fa0d34319831116b10cb61a5863905ce0cb231cc63316ad0b9e59f82e713da01f45a0418797fa2ffc0c389f68c6f33c43b68cf2844f089c4f84459873e116231ac9f10c4e1c8c35a4633969e021c5a84631975e2ec430085fb053518be4f886270e46118a316c29b0c570aec14c43d1874e0a8c1e8461993f21ffc2c14615913e226450246098fc61822305c929121d0ffe70083ff1c0518263f4829a8c0f201429a852a8be7195c11081db053517c64fa85eb156e20b22f5c82513e9088632982210cad172e18382ff0531171639886210ca5170e4fc8971156e25e2118c23113e117064fb843d082d16ae39485d28b53060c21681a68b4b27bc2eb81ef0b37178c14d458783ae07641494583931623344bd457981720d4a2bac5c313d915ce514820a8ae308dc0a5820c8adf00e4079456d891e08ec104456b83b201aa2b4c0a313dd159e21283a7078d0fbe1f783f10531159620f842b140507be4f785d703de174a2b1c3bd0599158641389f48abf211c234883c8abb08e414c455b80f603a22a4c5fd0bfe28122a3c919122a244c48b829b0bee15162fc8a048a87380448d8e028a83081c511820a884f109c4fb414d829a11b2297c40f13ed14a61d5840e8a4f180c3028a048a4b14d42de4461902e1182291c78b05291486492851f923e2812250ce471c9212844c889f48a3b1c9434387048a33217c42d829a8a2f125c19745158d9a2812289c761095a144648e89231409143e6198c488a1b31f411e8c7e8a1722dc445450994fa1772283c9b1101e1da4279c847150e210208ac11513dd139641789f489c724fc20644e18ed624ec23344df887e134a26ec8471512211226dc9f10e62154c346848289b312341054405880a280a26bc90915562432206c40d13ed132e3f884ca881b1034534841089ab216450244d3881a27da0fec1ed03fa1762268ce31058238ca234c1f508d1133e3b48904899b3804701892912560a6a265c5e71195129e3b589b1094d045e08b89ee89930a6c3a8882e898f22d4225411193de28ac08844c592ea2a844bd44c386a629841a74087810e156c4f744c19ace35ea25fcdcb057e373225bce53096d12ee35b89f089732024409834e8917122c72e44b78916396a25ac91512262812258c5d914f6176a257c9cd135a1cbc4ed44ad920e2b04485449d93621272241c48313e112ae2bc852a894f11cc41e44a58cf21832240c9bb0901128e70083f31c05128672384991c91127e3ea8a7f0fa512763b5883c89232174502448b9cae0b0c72c44898c4e241223dc47b13dd11e64f7850308f1121e348868f052912162178970890726cc240c6270d5911ce408847288ff1c0c550870888fb27c44048455136a115c3598223053511ee2e98a8b0ba911e64f787290afa174a23bc219053511d6346868b052911ce407829488e31f6c3ee8a0488df1d943e5446d879629741e6446b908a) (ReplayFast.packedGroup 6 0x246414d407f80fe27b2443c0ab10d51d3e3a785309107103c524873e8dbf0e9c36f455b93da09a42ad488182a210c4155834b14ce0f1243fc72513e121f64f98031093121e6151829682bb05743a14877886205440d18a45034906f60de81c1053121d603d832e893327cc155843105950e2e4fa849913ea0f0c1b1838a90df09a40a281a490db108c294486b805e063430648698b1a17521bfc37f114627d242ec8d311aa0a52362c4710d8a107242dc8d30eca1de23acc75911220dec4fa4759912e27ca156c2ad0eb227ca42cc63d0b2e1bfa422c24f0405170621189f7073e170241dc9ed01e22894075483993da04c403b80ec906f37946fa43b19bb636dc1d847b19b2a36923d5cd6f1b0d1e866b78d808f0735246af4781865634ca3bfcd1f1a65194668f8d388c9b1944326477d9906325a354cc8319391a961ca8c6c8cbb315c636464398ae31ca0f5c1eb1891029e0538c248c73303c6124637814e307a316cc0f183d0ebe1cb87ab1a950e5e19586a51a690cae316832b072e0ebc674462d8c6e3482195c62d06561e84657462d89961e0c64c44cb873a1e04642439d872a1dfc6374395872a1df462c439583d6197462541eb830e0e7461a4187814e0e5461040a786e6061c6084029856601240144071913a0afc265406b856e029c03881eb00d50c1e18387e70fde0bfc31646138cca072435444d18c7a1ca42c886fe894b18ec46882b90c46184c25244ab902214cc15b86810aaa12aa179c2f30f610c5e1798b9f062e190c5db437385e60dcc31c8ba08943134425047ad8f5a1282418cdff1c1d20be6fe8e0e905b37fc706482b9bfa3832414cde11be1209e6f08dee904b36bc1dc481f9b1a368240dcd8f1b3d20366c68d9e9003359c6be47f59a7e35523f8cd411aa91fb66a08d568fd70e9469542f599460bd23f2cca505e91f8e63d8c8e8fa731e464747c598f632423dacc5118c5002e0058c408f67002c61f47b1973e0dca179c7b105e62dd23d8cb7117150d36730834c875b397c1a6439b9cc239921c9ce5f1cc902960528c28864f0294613400b814a002c6154303864e304a052c7b107260eb41cd80a506062f723d8c327182d1ebe1938c14869b398c1a6448b9caa122a250ce4309411b5671f86d489a3386c26847ad9c321342319ce170c6512fe70a8632877336f41dc43b79b760eda1c7cdb9097e0e3c6e244bf897e37423d5cd310d4b18dc68e43a599de0e921d0cced07410e6667583988c9b339c1cb4637875e1a943268ce50c6e33d2326c64d1a051a966868d0e85eb32d417a438199660e021a2ccb106891946656832a875f1e841d7865119561a9465d46518ca233223d0cc950f0732043c0cc6b0eff31543becc470cbb30c41cecc1d072b061c6064373976a0c5a0c3c643030e0e741ca8bd717660dca0c3c1871801190e5ce863996e22e1a173cb0505cd0eee58182e6869b0eec1a686391cdd0d361a68e7687770eec32186391cd9190e1a68e7489a3134471786431c4913462688e388c6718cc71686431c4518ce2688e3687730ee41c78dc8877312fc6ea43b7876e0e3c6e343b7897e374a1d8c3b1071e370a1d8c4bf1b9d0e961d283b10c6e33f21d8c64d1a150e966868d1687430e841d2863719f50e963268d088743343468a439987320e8431b8cf88743193468343999a1a344a1cbc397073218dc67b43998c9a34121cbcd0d1a210bd617a83970d4a330a1cbc65119a10e061dc83810d4a33021c0c651199d0d161db83450d4a32fa1a2c65119990cae1d8832b0d4a32f2195c65119950c9e19383a5014a2f6c1cc4327830e301218bc31707420e5c1c08bd8862f061c60142e7868a18cc173832b062e0c9c32e47459c4e24f4714467f91aa184c33f828e8c1736d41b68db28633126c24b83188ad70adc042856a827f0ae40c4815d027d181e12d8151041516fe3b0860a8a6300043c787670e8914ae15b85310a55160e39485c6813b0adc04e808500d515ce4e885c68a930adc3034547846e052c2b9857083d302e40f4827f031e095a1f8c2b70ad505361f8814c8a4b160c4fc44b3922624542a48546895f27b42c0852488bb0adc2554429873e1172004c009095d0c06002830087cb0ae41f243698cca07245d88baf0bde17a4354813113d90b164f685bf15060fd2096c369058a10a42594105820a04b41e546d7834e28f40d445778a7a0aec36b88670aed1dee39980091282230c4ed4111822204520fec1fd13dd026e15d809a8d6b1ad44f846b38d6627c2357c6af13e10cbe19789f48ef300043a2477785822522161c2c3138d1dd600287828ee70b1425940ed81da27b22dec5bd13d916ee2dd89ec8ee316fc4f6476f857615da3b6c82d13e91d7641489f4852f000414b475b905627d228dc0030a351d5615f88ca8e931ed44f947478f6627ca3a1c2b9027d0cc619889f4866b0cd44fa4333866627d23a0c2b700d5039e07389ec81e303c44f640e981d227b2075c0eb13d903be07789ec85970b2c4f9460d856600a220ac41513ed103e20789f68827104c4fb4411882227da147c2b90c1908ae11589f0845308a44f84007800e0a3a117c22f13e10b4e16989f285a30b444f942cd859a27ca39fc41713ed1cf63d589f28e770b144eb473992ea27e239bc97913f11cd600489da8da725c44fc45dd92f6))) (q (ReplayFast.packedGroup 6 0x1940864ad59a5e35346a786971a361dfa49fc367061e0d422c7c58f127d24ce4d986d2883703a403480ea83a3106c49941c9985a30bc0e481d10531166e2f0859a95a727cc155842305952b460d28093034d2b3e4f982a505a52b362818304823b047408f8a02959702240348202959305440188181034912164fc89b309092b1e0818373146e2e62562c3c312d92b0e15e829a944b27d44c78a2493370ab43d98778926b24d43ee89a8904b27d450d875c8f5f16244e887188c9b15f4384460b8c1620921d8c99b0c160ec21c7c60b071d0eee1dd87ae8657266432642e787762664173832b1a710e664cc839889970eec17384cb19390e864cc83a08fd726643f5430387760c0a053c2e70776029a052c3bb01490e5e1dd899905ce0e5a3c0c2e7077626643c046a587760b9c352439d87760b9c1ce43af85ce0eec4cc83af1abd18de17383bb0c6d1ed617383bb0996325a0f5c3bb05ce07aa0c3c3bb05ce061a1b9c3bb05ce0dca081c3bb05ce040a1cac3bb05ce0e5463947ad80161ed23a2c7450f5912863a284a08c671d1431944bf8e8a12fa414c99b1051209e4cd8826876f182c1db43b98c1636c41dc48a793363772254c99b1bbd0e362c0858505290abe453873a855b0ab415789f482e312a421d838d051205c2078c9ed023600cc078416182c21d0a029c1a500a606aa55dc9f5052a2a643a58560956f063c0c88292956b14346454aab93de059c27b85a4954f097c0c181a481df03bc50b80ec95471d9c4e04a9f8eba2a8c3ad4a999006201414a4a93936628264c58a08952327bc051811290ef00e41348876860f350c1838d44951727cc01788c49507140c49d87ca950331f41278c7e94ff27e434389b50da529ee4da8a778aa2210253ac9f11366189c35a4a73976217a45d74a71885a060c537c40f14da1042535c79114cf22c44454a6580f601f42b04a6393da03ac51180ee94c327dc216817d0825297603a82390419296e0a88a5a8ab727b401c83790ab50c5e24b831694b700e421881ae94af1c0c3838591090d29463608d371a32348a418c7451bf6272c41884a1097e27ee24586d5096e29424d0c6af15321a523d9c7850f120a52193c8bd1162130a005c3bb0f66002c4f48c1a80170c9c005499b93ee375c1d58dd887772f4c0a98bd485cf266c17389fb13da13c41dd499b93e60eec01e82e6933326644d089f48c1736d46d98a530c16266c4f94a5386f627b2528ce67069925364a689f4949f060c21e8418948b00b42128a4382a2069251dc0ad12d9010e021802b0c1928e63e88221083928de5d88121175d0936126890c94670124518c02d0c1928b62eb81a10979289e2f285e7140928964fa82ad0a7e158250dca8309c9286613282510eb928564f7829b09f21692509c9ef0bc215342eb40418056010430648a98ed62442452c2a3056b0ad414b437b914a22a41bd89f2914b22944fa4a1180621832507c9ef0ab211ea506c2230ca909361268904941727dc0c18425081d1d4e04c82988e9327cc20e829b0ea61d22504c8cd0e71281e4d8844a80d702140354971907a25c442381f5053528064da89ff8ab220f24e5ce091c16128c6f98df6862f01ec4e542f398fa1b2c63f410385e6040c18b49fd851628124fdc3bb00760b9a4f5cd231a6d27a661681c5185d0fb61f689f093cb1d54502444b87ee13cc225876313c9279e1fb84f293cb153c14d49e38aaa0a524f0c61d121a08cc32d49df90a2153c42149dd9bce37da4edc6cf0535264e163862713252766616866d185d275e6298c5a93ab27c430d865b045a12ea4e9c9f10c361ad4116865a9397054410249c798fa1b3c63f49c582a20f324e1c6b304461a5210bc4e5042e15824e0c74b0ef126fe0ef81e1052526b6041809a93531f3c55487d0934b35ac6b949a3985a199461749a199c20abc671499b9b660dfc6da499999c20ab467143ed8aa2210c10c86b287d70fb41f54995908e07d441e49938372196a4c8c50313dd26265d88baf026204cc14c497b851e0a524bcc29b07ee1d7c42449779b12366a4bac38913dd25ce15b829292e31d7c42382650fa925be4b783f7108525be544855112bd25b61b3835092d70e2433c40f781ee0a621f5c3eb14051afe35f829a92cf316c6384883910627da4b2c5370ba9258628184e092b727bc45d895a92bf0fdc14d875f108d256e4f785590a0612f24abc5330ba92556056836706a913ae27580f4847f08fc11286b492a7174c5438304899327d413083f70a7a13224a6c3f705361d443b6494993ee060c4a3c9f7084a14ba4a2c9ef0bc2153c2eb42fb884a0bea4a1c9f50eae267c2b0493f8aaa1752499c437083124b627b865703960c12491c43708361cfa48fc9f10c4e15644dd8694923702a40558292922b24f42084913927a111c3e5490193e610b401c82ca91ff0a5446d80f491ef24f420844df82fa137a364c3ab11a11b1620e86c90d8923b631f81830dfd23ae49d82c691d310b40a888e9030a0692474c42d02a20a8446581a491c313b407a48dd84da096c38248db8c7a18ec14a48d18c7e103a465c17f052509f613e825691931f2c3e782470be5231e016855a918b0b3452d82d0918327b429d85e107f122ae46788d10529225e3a687789127108c441474f919e1d3a448c25d015a075412b4889922e) (q (ReplayFast.packedGroup 6 0x2efc3694bc5828e0f1a5e1c9f50a7e2f021a2c82906890cae414832a870320a41c047e590521f9217ac82905e90e5e41483968f0320a43c043af90520eba5e0c9f5131e15825dfca9d0bb92c662bf8b18977b15fc44a888a977702dc023860c977302e4057895a8cff188433f4bb78c76160a5dac9f7073e2ece2128412975b096c13e4bab93f2263c3fb87389753111c206445393f21ffc2294ba782a2096c4df807304092e964fc89d110121b4a5d1c039154d275e645869d0d76275a4d7c9f90d0e27344d785da9743125c1024b9f8936263410243ab875627da5cec61d0cc2196a5cbc9f7085a060c20749d593e2275454489d2966b1e4459a44dd8ebe213426e4b958a061ca41104b939a861fbc6a24b918a1a321a5c7c9f7085a23424adc95b0e6227ba5c6c7910a021f2a55ec905157a241a5c5c4fb0fde1f325c4c3d71be52e1e39886270d7128667008e031256286256bc98b15ad2e060b3816b1299257e4ef895e96ff188c23247b98f7217ca57ccaf913e92df6002829a96f701d407944bd8aaa12f257ccaf904c12d963438b64931301d44c4499989fa266211ac23b046a280a033c08300cd14ae2a5852a8bfb27e440986d28bef17dc2fe84cc905332a41368ca6814b20a40528a4b184502960528c3a949730b46178a4b183528667008a191c052de62c288e096ef039407181a296eb096c05c81830e3917d624d898b066117be2f785f505352dce05684c296e30aa41e2416183ae0ed40b04b6b80f609a41028b69949a080a5b3c03b04d206b243fc72d04ae075443f4a2d8ab228b21adc35b06de0d845014b658e4618fc37f4b6393e6108c15082ca89d71e342754a33830a28ca5b0c58d0b220a525afc5350ba920fe41e8ab3107d221645e88b106b10206442835080d30a642ae807900c701a4040806301352d760c5825696b7302c31c8c37187227a45accc1b0c592d5e3ad88c506db0db44f94b558712130a4d6c503133109f60ea827c889b203c2264857935a1adc6cb449190ae12425a9c8b5117a0d4a5a8c20b00da025c1de4a5587ee0a6c3b1884694530d8c1ac49998e620b1a413c9ef1176283a19ac20b14520832199c9f5066628a419a47e3892a1dca3e2c7e30f8a31f463f8c7518d2295463344a9911a1ffc44543b9877212a21ccc3b9104d0d161a283989053029461e44a9895220a21d2c4a91bd90e3e1c78d951b510e861d08999074a34b2598c3a11a51229e1d08d26871f0e3c45343b79b5a0eda593c0bb16612c560a08b1495d70974056818b04f90e2e4c7838a914b0c24452487593ea125c43a464d8e521932555c1651555296e1348a5a9467027c5194aa38f0a2a8a538ca7113ed282650489f895272a4c4fc44df89be27da42dc80f10b52b0e33d853710d1224e44989f6882f24f420b4a9f808e2c9a2c7c80b0b1d286e3f385cb0fde2b0a50cc40915d5231654f89f484cb09444fa8265143628623fec8c513e51d3e3fe874e8b8317044fb4639877618e2089c9ef0106044a4d0c9a113e12d3e3148627046209fc4f84b4d936217725a5c98f0bb52d264da85da968f0ecc1da8292968b19f42ec4b43931627e25a0c85d0e712cfe0a88202967b27e43fb89b114112cee211840e856b0ecc15a4b399b560eda59bc5030ca510ce2198772966b14044644b338fee26d44214b31817a0a4a597c7f713f12cb605680f29657093414d445d8a6a11723a0c25d0411162e1c4835a816b02ec3a040b1816202d414940af815e162c4f64a1f93de044c50f81148c17182c4134b299a36348a593c09f02f628c2592cc1b184528860c381eb0a1e27a460d434186821adc4fa406793de044c510811680c7018c03382089647365c4d6c8a71b4e0e3a040c08101160822034c06901120822341c6850d060a524c4c021003e00642ae89ac868336441a08d92824f008400f8bb1175e262409389ed14e627ba590c59b0bbd2c760348b1c94bf1a5c4f947b19a86297c6a243b18f620ec2291c78d0a452c7e6f18de6963b022410347cf916e140c3e74b1b93de22dc25e4b19916e223c4454b17835a28740d54a8d8dfe2a343834957824217ec4f646758cea155c4ab40ef81de27b258ac3d912c901b6102806d04152c4e4f88c670d762c466388c86961f125c03d820e958f27b45c28ac6961b00cc0e081ae935b0f7c4d6455d846e1572585c9ed007209a407348c78c3a24ec32a8a970cb11a364f6836713da02ac4634481890227c222ac9f10aae1a3422a4b09900e202c14a4b078aae175222cc4970552116234ecc8d0d3a319c6384b0591122432581c1d50ad912c625889ee8a4b26c4292440585e6271c14d43ff9c02380c1ff84049603097c0d34a5993e60b3c52c82cc88ef270c359847710812bfe4f984230ac52bae203829912522baa368c6b10da20a6257ec4a91bd52bee0bf8aec95f314ec14d4af78b2e165414a4a2f821a28bc0874af5810e20f2579c8b110792a5639286949213243c54a890895e310941e34aef808a044203fc7110a7e16f203ec07d00fd2bb621680390349158e2b189f295d7000c14d4ae9810e18ba573c2230cb12b963b48778945722c4270422f93e208bc515822a95c70514570c269040909c6138820495bf24ec1924add806a0a6256dc295085e1da43c5877895b31c8c42c4ad7919a26c44be406585fa) (ReplayFast.packedGroup 6 0x15dc2384cc38ca22c02619cd4f186533063918a8c997332e46434cbf86d60b5265ec41d0f9d28fe5d8812b175d0da62878369185d0f261e78a3f0791094e141825682ef094c37f415d82ee057265dc55315852d7e5af82948aeb263c4fc41cb89de15d40e581a10ca932e635d8c6886d3302c1b44b9397260caa315ce011c06133420484070c5532de5c189ed181627bc5cc8a73105132d648b8761121d32ce555829a99630a1c0864b91972227c22e3c7250b8d32be1d28df884b3096412b4ca78fce0bfc1958c8517272fd43be48319706302c653850f000a20c256ac9a3060d27f66a18d45172627f20e1c1c30b791ec661987b115a932b669b8b0099572c4c2868c86982b00e460a43698a1e20a41b48c2c993f327c1c04ca997120f6c5204c37986e30aa653cb8313da302c2878829134618c2652c2f1159d328e3098c2e960335346194a4d80722c02114ca4d045128f66398e028413081c51e8208993b143c62e4c9b8e522cda64cc1d50c0d2fd6287865c8f072fd43c14c979a4a34da64ac65d17e532466a68c331ae5310e4c58c42991f264c5954c8d950e10160028404990b30b461781c905763102589cc5d16252b2612d8ac8990700143184c1980620692589cc67162631c460c4c819b0a2c8a63dcc9b068931e663983c485a30b444f94a1d8926280a11dc1d5091a08ec30342d185a628741684b2b93c22caa639c40708120a624cec4ef0d9921ae3a88774842f1d5c4c582168e3b011c04f886a89eb028412e871c89d713d42754997933a265c5024c6f85d628c2636c29518d715545614a9b8e5219dc54d870298cb1b0468c4a85950a1322631c36f0ee531663bf8782898f057c1fb854f098d315e42888c498ab27cc1b582ca945f28bc4f74c4d8ec63132628c72b0e690a3e310828e92bf22ec4af4c4f917a22d433c4c4d9252241a625c7610fce1f32624c76309e529de4288a76988b1a146224c478c3a24ac48541c383860fe21afc38506be0d4a622c55716bd27ee28080f486f70dec44783528baf18cc4fd40cb8a7e175a064c0cb01912b5e3fb8ad6942b302c41448bf917e1cd2509ca131429032606481a498871d5c2b046658cca231a620c6650cda0a6a573c22d15cd05860a28160987f27bc3948b16950f31f41278c7e89ef166c55584f70ba72a1c2e94c3d916a222a3a1c1450e85187e0d081cb0cad135e30f84d6987705444de4a0d845a283261ac8a1157500fe2ba84f1034900ae015803e8f031e043c14c099242249c5024a7d8fa229f43ea4be78a02194a5b6cd751b09238627f88e0944324a414d49fd8fce0a6a36ac76b0da909e613c89fc8dab22ec2ac89bb107d12de36a84b6937b126c4c583c6906330245f3482998122db451047fb937a20c23c1c7fb0f050b9e6048b6d10520b9a265cb6d1812132a400c7fb100113063fd84c0814f2db4053478196da30243c046a596da3024352439d96da30241ce463796da18da3dacb6d18121ed20f5cb6d181207aa0c3cb6d030d040e5b681028a1f3024287439598122db41ca47ad98121eb2005cc0900163144632448b937a122a25bc9bd096d30ce3fd8d62986330246274c2b98123132614c7fb1ac9250e45084f10b79175e45089428a1314242eb4c27871a19d2612c76b121d00fe01f860c946b0d4451a835898430e2405c834e983f187448c890a8d7f00c416546bd8d7a1afa014c031016e00a260ec0311775048e13d81230225055e0ab8742962f27bc2be88bb128a28521d7c9f306d624021cbcc090ff62db41cb8783181a0eba4fdc9bd094227ea105c50d18cd025e0a58b17012e082a60ccc8918a6197260bc98b00f627d2354c6a906892d164fc898d1689305621881a4974305245d04c1393de22dc566412f825e030c14c4c1193f21ffc5a54c0f82a22e82606c7b11a5d26f672789bd1ca11fee6ac8c0d1ab21fec6ad4c0d93ea0c3c6ad469d98ee1a72385c8db0e521c2a53cc3f914f20fd24bac0af0afa25d4261424f849e092c14c415d828e0572604cc4303ba311255ac9f7085a220a344c9f118d231d455a41dd8d1207744f84c0787562342602c0ad06d60d42520c3cf14820f2a601c55d0d850dfe1bf89f29803184c1f04a578e52295a5ffc6ef13dd2ff601b82f714b1158e01b856296df2dbc39e4bfb95fa37e25fcc78f0f220a52465c18511952fde2a38bea97eb1dfc5f9c77d06552bfe4f98299006a2bfa5f8c2ab05a52fbe36f8ab7081d0ec63d083b097db14043e84beb8aba0a6403c820c97d31d843e84267848e099c4844be796da07240938a2097cb05445f14249849209cc4844be384d229725f0c1b703552f7e3b1890904e613ca5eec38901460d4a584c38901460d5a213c42708211de614a8b090ef104fe0a4813e96df22541bd8358958f2db44f78b9914e6061a1b9cb6d06e62b1a5b6cb6d015e2dba5edcc5d18e22e425ecc50311761f5a5ebc8a71a7517ae4fa88a10a7e17aa4e2c42513892f5639589390e692f4e0a88b6a86e70dcc0818a7317352ab64fa8353069e228c40984e48f2b060c13ec42d0821062e0c5827c8f271e4c3ca85bc9217242c556890c86c30e0c1b08352923f27c4398891e97a315d41fc803d04da06925e7c7110e312f3633e87188b97350c2e58d4497970d146438c9a9793350c50d8d44978f0154027810e977f)))) (q (q (ReplayFast.packedGroup 6 0x27e433e8d47931e349a031c55d00c60a626a2c9b10b8504fe0eb813e9a8701d404d4d418526161c09f4b4993f21a1c5a44aff846e08e457f4d3f8b2622d429184a8969727e433e8b4a84e32da4138452593f21fdc2924d39812a080a5d9c17d176531b61618a0487b30f646364d2b831a34aa69ace11097d34ce1c3835280c701d40314d318212157213ec17d04f92c4662d8b1118f50b5e39282d69a5b10bc572406793de04640334d29846e34a2665cccb1c0134ae0c482929a53053c2a04aa391ae2a8a693c5db15821762089c9ef0232044a643cc8707012df63658b7d049d0b9e1738b0099a327c44dd8cd099cf229c673407f93da161403f4d2180da0a62608c5e901e503ae01c836b01d529262ac86b2942727bc3928a1288c727dc4f889f908c610fc49e8c1108c6109452485289823189c192412d84d604b25aec9bf16b92ace4fc89d1182117ae55985ea9a3f35444004d1d97e61aec1174d178d2e346a626c42504b63132241c8cd090534561348aec9a2727c43138993047f1a5411f86b49a2334bc34b8c58890727c44d98627090629d44c9823f83e208fa626c15103552a9e4e38a81174d29b61b58a348ec310940a88aa6880b275c20289d9186d1c4e3b0891088c727c453689f71376189c49e89f90e461a1c2318cd30c6a2cf40f88425099e054438944cf8c7a236c21784ce8e2727c431389bb1326275411f829b075631341e54405991610143894cf1990a0e5a5e1cbc315f1059e0b3829a94db27dc5368cf1084a0f5c5204ce38786338a335c3f70cd60cfa678c9f113f21a1c59e4c638d0e1ce25e1c7511049290e1348a42921b0e345e7423f921a093411f829a96370e9c207499193222c6a095c9ef173604aa389cc8b13ae2a04678470791422f0a249c9c90e261c1a1cdc49318c50da64f78b9906d10d361cd834c9083210c55488409a1f2744285466d8cda195267fc41d19fd33664f787290f0e27bc2c988b70f9e140c66c434382220d0c07745c593de140c45d84bd12b617145b0496191762582686c76b11762a0a65fc42d197d342e28181ee897b1ca431d88db16c212f265fc039197d2de62808b789a13232c2074c578a7a315a683c0a312b534160b281668a17164c28543b79b2e0eda0bcc0a102f1162e051858a8bcf1ca42f34d03966234ea680cd99076d33fe27d87d095131c8c31e84fd058d25ee46d897a89772a2425d474382fe1d0a67ec6ef0b1520c631389930cb629dc14d412b98ce27c46298c1b18162e0c1b9862d025627b2293cbb10a4e2eba0b0c17f02c104ae418865d025533ee46d82950a021c8c1634cf995a20a62595c72913e218bc31389931366153459540b184b602c2612c62704990eb64d88c2487270e4c1d64cab8c4e32aa67bc67d0e221eba67ac61d120d33ce33887230e11329e68d89f3160230cc6a18d45194e1dfa678c1c9186d02c6058871a99df14d42b04ced8c3e0a6a614cbb10bde2eba53bc6610cc6281203fc9ed114213b403f42f3955229da095cbf305e62a046148bb1175e18c40958005150d33ae081837317362e14129c7110c9905e612f817904a533a6081862c99cf34ec672cd511855338e1b18a3499c317cc3e64b21985a30bc4d181c91736184c00285031176153c2be87291641337e44488a899bb00e41b580e899b727bc2818731104d328668c8ca090af1eac42b437586ea03ba655c9bb0ed62af2654cc5318b6190c655420184d208045764ca39b16366a0e6cc2d039a30ba650c6510d2e2c02622c59519ad08be629839d17e6082c3da422b845e08ac0438478988705a40af8af8987316046224c2998162fcc3da89c7174f328c61648e1985a310461747e5802a00345d3457b8f1215ec47043a18fca0e8217ac2f507411fae3f287ea89170bd43f5439b89160e6a1c9c48b072520066148800986330a46bc4c2b985235da052c0a518610e06650838097fb30e4615403f807e27b2556c4c315592fbe5f789f68adf09b42b74b81988627d210bc21713e92c565fe89f292eb16244ba4943928627b23cac79513ed2c4e0b68b8095d72ea44fb4a7982722c5222cc021003a11624cdc15502b6266a452c1d515d51a966548df28197032c4fa44f794f227b21d1c3a311491006282872d01f60c12097c4f71625022e045812e86571a9419543ff8802100c1ef412387fe048c51e41c1838218aa66cc1ef0839335e4468a6693cf23e44f34cd593de04745484cd393e21a142ab872309012bbe4f7811b15dd1a86350869f11892e7638f8b9c99a3189454a42db85b619e204ec06f013930266048e02999f1bbc5aa4a9593e2156454a4c1d9b3635fc6c442b185620a5a380c26d04be1c022b5c0730ad52eb60bc8bac8f6b1ed4195417b82f63072666c7150e1e12d251eca3d1c01332e4908e0298a326dc6284cb98e5a09fc37f4bdb990e1aa2091c12313dd15167008e03124e380c26685f71242151227bccb917b5071e0e382c4899735fc6c2416793de059c27b434589960d1203fc07f13d933266ba8d7f1b0905d60ba8294998f0d9c1e183508ba7153c3b745a593de166c2e985a4950b2a145c047338e6622fa3bec50f0c85131e0b484c68d4b1a94286877c8bcf13f432945218bca166c2f3861d0a42242a4d0c9f1137615643988627134133160d58a1703512d6e5ad8c2a8aef) (q (ReplayFast.packedGroup 6 0x3de28c800301ed27560be8d14890327c424085511376189c4ea8993053622243b189109b9f10bc6544cd793e226ec6894aa593f21fdc66b414d829a373a366c6cd0e8f2a943a345678546159a6e5c75d104a01f407449c18f6627020b7c7911162165c404816f13a2222a114cde9060d05be49d859702de27cc3c8863d13ee1d643b588b10a0210b407a42278452089a07ac9f30f961f5c07a82f91b9537be0ee86d2953b26c45a68a9d0da5374e1d5894894d71404270416f8b2e374c27389d11012165c53587910ed622c43d2816f12761f5a6e9c13d0272236a6e8c1dd0cfa0c5a179c55110a226d43fb82f3166503365c280cd1705373e14c83ef1ba12ffe2fb8c089423004400785050a062ffc50844d393ee0ed426949378a0624ec2274009926e0022339c8b70ce5230e212814c80ef27b41ef80770531002646180089b530fd427b803d807a27ca18bc269062d0ec61cb83b08433075412e8a5c840f125c10341f5843207d435742cb96ae0ab41654d9993ea057c0b483f70fee1d72614c16b02d228dc61489ee938f14344e389f086330c644fc4d95917a0bb4233449d810e12726c7cdad1b9d34b60528c0b06052d760568b5c99ff04ec6c74bc393ea22845e140b183aa02c2622c7f918892eee1c488bd0ed6119a032c06513dd07ae6958bba825f07ac0974cdd9b3227da5dec16519fd1ee60aa8d2c897b12f44f747b78f6e1ee2363c8b11ba50a4614886c6976736544fb4b3f976627da467c711167d225e467889695cb233c57247f38fe62ef2075c0eb13d90b5e16b89ee96f318f45bc427d84fa27da62bccdd13d9314662b89f48e0f1c1c4fa4b1b963627da621c93918a12ae60b58c428bb327e439b8ab90bb1131626289f896fb18ec6d444bb93e212ec35a413f875204fa367c6cf16f92a8e4018aa2813b076404e4c398ff230e2635c7f918d503de07b8d909bdb27cc1b1887c969b2d344fc4deb803a00640e44de98046007c0e4403f87f209b401f47538936263460b8ae283570f343a981aa80bb303c6d0806880b7016c02e82089bcb222414d8763121137860a88de08a9714b42a54de188620d2a6efc9f709a6291c39f4ca1994227ca6eec9f7074e224a6edc61d0b352fbe4fb842317dd37664668b4c9adb35b44fc49ff937627fa6b0cd6113f1349e69389f89baf26c4423461790aa22bc03846118c2e18444bd4dd5892e0a8c6554dbd87e636f214bc6df052d01961c480648baf381471d85d68fc710ac3f1421d80e607641024175843a05d26e9c8bd117615a41aa4dd185520f225b8cc7316e20a626dfc151092e2da460747e7847236fa07bcd93068203da3afc75f08ce1f343f382d2872327bc2cd829b0a9e0e426e7c25b162a01a22d5c9ef09fa16442d5475380a61d4a6e6c62311ca22a26e5c03d059937264fa82ab10e9371e1c6847e9b8b03f40794dc38b361dc26e0c6df10f10fae1cf83eb08d935961cf8d64840f01e41034dbf80f2080a6dec15308d92d7612e8b5c9b7710b452c4db986ce2c2253fca7f13f136de0ee86870cfa15c44f84a4d885a29326dac9f913a2202453fcb49157e29fa6d9c67d131a1ce2631c8b113621dac404899497e327e44d98c62963f27cc2118bf08ff738ec1d28525163e1fea6d8c079041136be24d87369b5b075412d8546997b1e1c65e4ae58e9a2b926d5c93b17b12af649d8abc9b531a3c1f24da78ed626c41fb8846825f04bc63d449d9162127257acaf5022d11be458846e9b4b0144013810e9b4309b403988cb00a5158e4f9842d0032006c2b14d598a0a1f2a298c42f052a1184298407780ee03ba56dc80915b505660ac8d589b3f10945e24bb3888e2eca6cdc8db0b0536662238bb29b2b10fc5304d8f8c4625ea031c2690aba018c0a58540995705442b346738f0e12a2147c673051d31de62d868918ee275a451c93b19550e562128151037a05f4662433785560cda1b6c8a306d901964f782930dde0124032420b87be03ba097c3730776308c61b8c5d072a04bc1054d8d876a0ecc48d4cc191b633026c3c7e10fa1360e4fb817d084a2c6a2c5c3670b153606390847e883f27dc0be8439083e10426bec9f70766137a3dacc690f6930266048e00996322ec2a7884881b327bc0428cb081ab035406c81a49af70eac39c4d7980de2b825ddcbbb052535de4f78b9b146e18da257c9ed114212ba6b8c39f07de27126a0c6df1a811b1e36386c494a73464688494b929e252c487454b8a9617521b8c37114a5225e3b38896967f09b459f493393f21a1c4994d6f84da05440d24ad393e60d8c5694d6d8d0e1b4a6b3c1dd0cfa0822654c9f913622e92522c269148931b637689f88d5310944fb435d86ba31b21a2cb8513da27bc5cd8a37045d082e1b983bb184630dc316850f1952314c1ce834504161aa2527c42d149d35962128a4e9ac722f41c489449a5302bc056847e99af27e44c58d62977b1e1c66b45238a462ef2210cd2900c50e6e210826f07352b860a88ae08edb01f43b64d6390ba17626a2c9f9085e35120a4c1490a8130f63f98c3c908b01d44224d61890e17626afc9ed04d233726aec4c11019356e4588bf9111535660be81bd0375355e51982929aab246c1a84d4f8c46197a138c26d04e135364c784c898930fdc624829a9a9715f45c2445393f219f44e884529a93) (ReplayFast.packedGroup 6 0x15060618540842307b410886b28e8f10743a387489c8338fc0d54cfb927633ea71fc129078d0066010801904ba157403a81d50d8538f646d82529c73060c31f864c9c6f27dc21f827c9c6b27e43fb89b5098919ce2c989d10ce51ee60ad84730f71381670a80af08fd33e6152842d19f13726212817d0db1053e0a7855d161d36ce4f784fd0e5211420dfc1bf0f951ec63d88b00986718fc36c4be1902627e25d4c013001a0f0c18a477f960230cc606877e974727d41bc8dc893c327d43fb8a24862327c43988621062124b64f789e1125a0a6a5aec9ed00de357a592c9b11b650f3e3b983ce8a2f27d403985168ee7126c2624495861a2d0c4fa4365892a09ac1b28772961305f45d449b78dbe251a229c9f908a62b04559494d885e27e22b6c07b0ad906665d88baf024e255c5e441938332064c1f046cb8d9608f44f8488b93f21fdc5a5478d884a0544102807d167517c639489cf136e24e445f4015981600544fc4571823600cc0794015802a1fdc4fa8811101e204c2b88b5b06e62e0c0818b9900f60d9c051826d06aa0404079856f005a27cc65582b90f1900565ad8303002a27dc4458c1b184630dc4ec89a31bd6040c5cc837317061c4439485b90b6609b42f8831700f636fc24b81dd119e2c244f845f182a210944fa826107ee126c2f885df055a0ea41d7894d12c2153c6ab862f00de09c228ac5030a292c263678a49936a2922464c9f51702262c702488b84da05f4212815117c210320d3c17d007210b413e81b7034d0bee0be84250a510a0e1418b5c832f0dac5ee401593ee005c008857116b6040c5cc83731706028c562819713e6004400a8b5b06e62e0c2dc85b3060627d436f84250bbe2584589885111c230dc17d8b248f2f118c20c478d81462b122efc9f50be21d6c1568c3a8b1f031458441978b1e27dc008801516b60dcc5c184230dbe2e8c0ab81970ec1163e5ad8373170616e42d982a106d615c40818b990146168413687110e52163c4fa85df0dc628d41a98bdd13ee03e445e842d075e30ec44185031572105c2b087971191177e39489f70f1a00e41508011002a10b41d78cbf17021b7c0a88c15020a29040d188ed013201642ef478d93e22d9460a45df83ba2f9414c458f802e004403d86ad020215ba2b8c9d10bbe2d6c1b98b830b6627dc71a888b0f1e15c471b878d1aaa121c2c74e3793e60a841d7457196b60dcc5c185b30bbe27dc0818b991c6a33dc445878f0ae21e346aa84870b1d15c6051826d13e6366c3f1836b0ae201bc4658c148ae309b42b7857107bd222e2d088090b7222d44454e3596b6040c5ba8b9896f704645bd45df96b60dcc5c185a113e21cc42d688b70a0615642ef4e059c0a15826cdc9f3007210b41b586b080e301c42884d55890e366a658c8cb08211dbe63b8c9e8bdb17b43b749d78d12275c63a84f518cd2dfe2d985d48a63214465842ef8a0a0bbc233443b96fe14c221ac4350876280a69dc019004201a250aca150cb92e36387871514092bce0b6816918812b363b5893b17191fc63b58af28fdb0d9c6aa421f8fda1fc46068d3a84372b344f7410d8436087c0864dab8ed636aa4d6c93b135926761b9862c8d8b156428ac8bb0bbd0a463ee87db0522145436247498e9227ca209c9f7085a104a3a4c41d133a1d2265bc6ef123632da719c1c50cbd2e465c88c7a83ef07dc0fc81a496b32d641b44e31984630da308c13b0282056c34786109843204c4048c209c5f23346544dcb93ea13941b68dca9c5b0a6c20e87ef163d25f64d887f712f938ae3438b7513e109d613a8281140538a649e8794976b18fc5da4d0f8f0e343a713c18517692cde3ae88c51c090cee49e8b36824b31d4645409b824a0cec04d4e25947e323264aca15192932b669786971959388e6168c2f0cd219bc50242af8e2a27241574e2191122442487c90f13ed387e2cd8c0e9ac31e446b049918936305c197490f888e09f21edc3ab127a0f6c487476393de22d43948d0d1322140c3c8878f0aaa12f449b829486031d8c124826706012a7654e89f8981f1c44607454793e6151c2168563194a0a620dfc1bf0fa938764668cb493870a6c35e85510d7104ce4f887250ab2270a073c13301cd386e30e85e6934b1adc4d24433892a10ca6c7c363194a363a2e9c53b0ba538664fc868f1951385e1d58ca892a71ca4682445192a627ba11bc23708a1385605d8a0b017a1b7c4fb4e1382a2014a60ac15118292af667a861d157a0f3a4cdc8d70ece266a707c49b1a4d303e29c84f6893327cc1bc803909310536607849702a201e4029814c952b27c43438a9497a310bc54e42b1853a0ac22e9c5e110a2174a59dcbd1007e27ca4a1c9430349055e59d89f68287050c0ab4e0d927a377a17fc7e105fe27ca676cb9519d932ae14a87b316f12c564f9842d1629073e0f78305039e0a6a60cc2a119551f8e4f989d103ba160c21686c919511ad621686df02a230621bec37d0fc50b5e4f788bb05ad07c635a81f10d290c4e0b5815f02d2126c24b8af9062627e2702c2ad075d2d164fc88cd168937fe24d849713ea1ffc6934dfd8ec621544234df98fee24fc4fa4df591761dac4ca883d083a15543d98daa99eb24ac67a4a2b8a0a01245154df193761dac48343ff93de140c45d87310ab20d2208ec3ff0239146614a87650ef1))) (q (q (ReplayFast.packedGroup 6 0x10946ec487590ea27d26ecc18514dd373e4ce8bf517e634bc62c8199072d37261b883529b6319f41294da58ece203c4ff4d959c3e27b24ffc8bb13fd35be44a80ea9aa73494328448993661222516c9ef116a164c3928a2c9a73030c69c4d518cba2fd40938ba697db24ec5f6474d8e9a216a0bcc9ef0a0605e410d4b8191422e026a5c49b1316271269fc42500a5297e21e873e8b97172c52f4d3d9a3e32c44004d3b8afa1ca44764d2d81522b1267fc9f305320ef401a4cef98160dca01ac36b006933b611c8db099d72f1c6bc4b5b98362d6a65bcce516b232c66068d36994b27bc1c48aee9917096c7094c8985261b7c6cf415d8dbe057263dc9f305e2391263ac18304b6095a058c183016131864fa880519dd2ff660586388cff18ec33f4a1d891a2872525c39f14812886212815114820f141d5849b16991a562128d6e8b7b09b413485bc89e30eac59f403d89e200f20bbc1dd0e5a05da0f2c90719ea28820f1c1e503c61a521b9c373186e2ff4525899c806b00d43fe41f78d1e121c23981f698bf204c5a64c5d8efa2f2c5338c578a1a2efa43ac36710e931164f48c36986b11cc54e4aed93d22fd2526c49716d5024e526809315d930c602686529857213c53b866a8bcf18f42f34c0f919a27e2602ce1504ad2f9e4e08688907f22ec41f480b90161fc25e8c8db17cd2efe6338bf4977b2ef44fb469593e21c8c34a4bbd885a34225dcc93b0ed61f5a26cca03046a13625dbc9f118d214346388c8696f330d44fa4103820630dc5fe8a4b19d12d6e7278c2317fa302c67445eb8bd627d24cfcc0b0c7117ae3ab899f0bd6032a0c5c7ad031507ce41489c10f8a1a240f940a79c9e029a5accd5318552cc66a98c309003354c4004b099aa230c210fcb31043d2b965988d3c914f229c10f4abb914e34f21c0cc890701299e6448c7a93af34b462f49d59a5a3182005cd2d001502960528c5e938302946304829814a002a321c8290c851976414865c8c7320a462e437386e618e21ddc3730775040e0818638936f274469f4225875608924c8ccb113ed24c65e889f8912f26dc4fb48699b9e27e228ccbf90a31210e0ad89c0904f056c67f48078f0e31123dcc8d912611e2e6e489f68edf2c244fb469f9bb227e2342c01f1a750cee21f833a8c5b389c4fb46119c5e27e211bc23713e116a64c589908ab7303c4f6452b994a27ca1bec8091bf109be137837c8a1f057c5de450b8ff214aa1bfc0b306fd142628489ee880b04f43dc4305977e27e2177c93d05dd042e282872d02160c121c5c8d50c210da62a9868510d100ae05b802a84030eac6f741ff927a36520fbc785112d069e3c48b7882f307bc67640c18f0e2234060850a820317a459640ff8f16201c57240eb8f0e299a066cd4b1735031e4668bf0802b27dc01c80ff0cfa09a400a8b5b02060dcc6758b9b17322e1431f8cf715da07fc729401593ee10b46058303014a00e407f867d1926005468d8da505ea327c0bc8e4d080a03ac0808b85019a1c441298e39018e18ec31e886f040202ac36488d1196e0e2c07c80d30a1e0cba080c26918160dcc0d380a316b103ae202872304d203ac134867d0e2238e460a40eb8ab627d40fb83690fee32ec075867d09a227d44c78593176e2234382869f157503ae1b580eb02020d4a1b4c269170a0dcc60583690c5a306c4ea81ff18ad143e54c8bf083ef2e141b98c0b13a225c40d380eb183604040fb44058e4609a401c8c0b13de2e6c51b810310522e1467b836b01462dec2d489cd139225c41a881a7117a204c60d89b50c5a143c6168c2f174e19bc3348491080916a6134867d151a18fc60a44058aa2210a0c5c7c5031507de316836883e7327c17a418b8ede0bd20bccc610d1103fe01c876113ed00566058303014a390c6058303014a00e400a848b0fd6324c12f8179002a122c3f589f71926060c68a81ff085a00e40fb825f03162d6c0818b9b1732028412b80ff06d603ca0c5cc930306097c6058303014a31847268e4913ae39544138b8506d218b460d8bb9031505e66298c5f18ee2d6c0818b9b173227dc0c185a91a2a27e43438c0518ce31d4645840518fa308c0f981791835390e4f88e4309161fac3448c9313ee302c18180a518c22d6c0818b99030613d2602c9f903060284281872304be1c6c5cb83ab0f2a24f40db88eb0f6a2a244d986fb1bde17f42308c04904f27bc2818723104d00566058303014a36945ad810317360dcc5c2801500161f1462f826918a619c44fb8e39182939560818b9909ea060c4fb4e5386d6028c079810112e139464f88c690a1a1f4a727c10307752e8e4fa83c3174539366308c5d0d39392e4f88c690a1a0492724c9f118ce1aec0924e478ab226ec5c34e45854e1662721cc6913e2002c28687d29b4b002c63087c485c30b841a94d1d8ed6375a5e3c49b0989294e65589f2926f36945e381a28f6b18ec3948936873b0e743da456b94a627ca1bfc30d0ad50cb64f6832d06fe03b2547c9ef07122a3a112c39f044a10a2658c42d1961089611283ac9263188c56f4921926224841d64af588e2281449887d4883318fc4a343cd884a232c20c412982520f324b8c36b06a506fe0df897085fb0bf445e8af48f6b34743da4a8f93de013406c474980f62b8a2c6ca8f0b1a2d8446d89368d4f049c51f86a70c61) (ReplayFast.packedGroup 6 0x32920c4c18913fe2ba42ad40f781ee12fa4ffc9f7084a220a22dc81b19460e6422d4837906e0d324f1c81b194634b2172c76b13fd063664f8ce6814f27a4053418993ee062421289f90cfa26c43fb898f1af6220a0c4c9e313ee27d40c48309061a34ac575418993c627d44fb836715d60d441ac818d031202a448d82e51b81278e5e289f512c21262253c8bb13c6129a5e2c9f713f219f44d88bc505f62eaa61ac82f18bd2f164fa89ef13ee109454f8bc5061a1b7c4414bc593de028c4b689f4863f0c7c1918d9f078520a66f383a5186a272c3a28c36864335cc414431d86420c745e24d9d896e0e4a6cbc82f15fa128c6f944bf964612fc6f389ca9b17379c61a4d899a5e1fd468b88a69ab3115c14d4a018eca28025ffc9f31a322ffa414c81f1b0a182c414845b90562ce43a28bfb069a382441b41ef83de116a696c60b167220ac5fd8c5f8e8a382461bc393106f12fc25b438f9b2e0e3a416c8371c0d0e961d2882c95fb2bf44164c3595fa37ea615cd8b1b39207e6c4881e905336246ce47d390521f4a3d6c7ad0fa51f1641487c48017002c3e247459c761d12250ce3b094112de71d84b690e701f42ea437186e221cc1aa41ff83fe130a028c06700a1053e00d814e83ef07dc4fc4b81909630aa009c0131a5929be61a89f88cf7317c4fc45f98cf617e23fcc7f913e9297e6ec89f69497292c4f748f7970227d2421ca5f13ed209e0aa88428c8705044134227844e27c231cca6f13ed10ae248864286cb10ac1b245ed8c7e23da2ecc5d918f912461b98638822712442f640518226014445e8d5880d70c3403546c58e4a15f436240a7814e30da6ddc6ab10813656260881a9b0310c470f4d3f93e6346469f470d8e1a3602397c9cd0e5e1c126bbc8bb08cd35be2558e3c97ff348c6568d72907b155c41e4a798f7232aa362c4f90bc61b122fcc58114f117de5ff85f90bed2ac63e68ab10fa12c663ff8b189a9b05446ff83c69a97002c7284ce79a3227cc697869719cd35065c28d769a7f348c6564cb183320caa644cdd50e9929464f6857d02d2294263fcb0919622cc2300cbb10c022eba5f4c41d17d20a6a63ecd2f1a062a3a168c2ad05a1315601c843105423152622cd251a6e1ec23c0cd170f01308e63f86cb18f92ff601180210b952ece0b5816d13f92c964fa83f70ff12b5e4fc88cd16492a3e6728d170b75031e06389f892fb217471a478b93ee10fc1cf878a926f34646508651166121f643e8882837710fc0be81ba901726ec2ab880a8ff314dc3fc88c4920f27e44d88baa91cb27dc0be8aea821f27dc4fc867d02fa043c4728aa3131e1c443fb89b1175635ec46c878b084a05440db8cab0dae331401e84ae8f8f00c436f453393f223342398b2489ab1dfc6b9410f92fa160429982b713ea1c444fc89b1095620444fb893713de05f45478d83084a241c36f8a9f122a135408787c6920f27dc21288828f8f1f1c4d8876b0abe193c4834a8f93ee109444189150449294e6118c44926f24dc4fb4a5182d636524bec9f911ca24ec4be88d911ae32aa4bec64f064924de0be8aea8ab719f44fc42f798d2156c4f8403593e60bdc01a48e593ee05f44f989f71126103449e864f085121f61ed84108a9315244fb415982b20a62438cc9d176d1df64f786ef151e0a4a3a6c37f1a811d1e2b58d748e4307ac4f745d1802e338a2e6cb01166113563b58883122a0ea40df86ef064d11ae39787210ba21734235849109aa0a6a02cc58900b11c5e4fa87f71a9901664e8805889ab215426a43f990e20fe22eccd0314a116ee69183f48ab7327471c41a1993a1df2087c1a1021d1526223827c8a8b13342a2855a87eb2b9465b42cf93ee2d1c5d941f7885e1c5a0cec9f3055621f4644410f833a0fd2020c0ab0081014e3a389f280a327bc0418119022d00de44a84611a1d009e4fb89f91a7e27bc0138051006e27cc02980b31196043c6ea41ad8f0a1d32029c051006e27bc0198027017202cc4f680af13e627d421280530c7e232c00089f9035a18fc46588e480a301444fc41959b7627ca028c9f700a234fa087c9ef014627b40d3893b136223340fb86d30bb211cc6e685ba80b320246b7405193de27dc0c18051004e028c4f6817f0dde18fc05780b311ca06544fb8059136224dc00089f700aa0164027810f0d2232ac4f988e9059d043e3fb80010dfe2b5c396810f1c1e021c60c854914a524de4fa8a591baa069c0fb88cd08e61b4a0d6c1a71956121c2a481ad0dfd23964fb813b02821a3c49d842f0c4626c41f287b911520ecc6ef83d7126e375447285d8926f27d46a5897c8e6b22e439a41ad810e1cb449b4051835a068c52389f6804f009c02881ad0346291c4fb4051809e01540884027804e01440884b938526232c52242298cba2fcc68d89f318b208a41cb4337892e0cda525c7290435038606e80e10d850fbe1f78a4a96b32d6c5fe45ff93e231a42868b928bef17dc26685ff181129466728a5116b10b9e1738d72962314345884e3998e238be2868bca9c4f314c62e4e1f85560b52709c4c511c62422574c3ab195104560888ae9022937e64fb8013001e05fc44b4d4d9a9a27d26f7ce4918a631da55dcd23157530c62828c30952b2a544fc4b0d84d2054421288ab82fa2c322ddc141027622ac413453993da255c29c85ba9bb3)) (q (ReplayFast.packedGroup 6 0x2dd46498de11ad21ca45cd8e111b46302c23b4829856e2ef223bcd2f18a62e0c6778c5b0776029463b8bb718d231c44f8850d1796340c3e283a11b1227fc63e80030d6e206c6f1860b0ed624ec6f98c1b13da26741e98c451ae6328c4f18b391c02380c5fd840719ea24a407b863108ed0a2e0018b3d0516000c3fb860993ee0e7c6ef8391873e26c41eb8bc713890a2e0018b3d1952368c6f180031afe27c44fb8b7519261fdc4d8893b075a2b7c30e85c3139a1ce44c081c7173627247088c0b00061adc6978c53170633bc62d83bb014a31dc5db8c6918e227c42868bcb1a061f141d08d8913fe2034305893b1be6306c4f6899d07a6311419e89771a5a2ce47008ccb17f616fc2038527072203da0e3c76b127627b4281857d117614c43e682670c120a2c2cd829b171a071a23bc7ab190a11da1c8cc8507211e466228d728ecf332c2fb8c09067e226c3b3438f871e1fea3b3c7e9115a1d520a6c37f02991d1e3478691154632aa381c93b119a307a35fc7ab18562ce435b881b1646182c3fd46018c0238921dfc3f7178508a668d8d2f183608a21c8c47716d904ae09587468637378c6bf86b7101a25dc6c2860b16722c8c41442079c0228641df8239040d000e4fc800313ed01762be87291109000e02e89ed07222aa4381831b0005127660d8b83133a27c42868c6918a61afa001c8cd127616244fa8059116220241d68325183e1d8c566876b13620d8c24e8767127627c40ea8b4f0abe000c5c5855d085a2b3a3b3c9d117aa24ec631855f037e13ec3c78ab1090e182466687ae86370c6c1c889ed0b121d8a35fc3d30ecd0c6e554839113a227d44f6880906c61c0c4f8805d06fe10b40b086bf0f221e3c243831a8d7f016456a800110b60a4c15686be95ab18440b784868f0334bc62983b71a0236446c983410f42217c5e487808e070e444e889ed00ba1c8c3438ad510b22a3431d870295ab01744518a7115512aae466893295530e444f6805913e50e4602e89ed0722233449d89f5075a307c48b8c3f096a27cc1b189b1119a24ec1d68a351026239c26244b59276233460f83ad122e30fc45189f10ed61ee40d381ad08e6121c53c838d0a960a6c20e84fb09de1f345ba88b9115a333438c89c9096612d4333851a918734bc68d8cef18b631c45e58d231a6e306c5808ca7033218da442c54f0bc214522b2ca73072d10d66978d1b1a4634dc4f8850d18d2314c653431b919a0c6a1e9c9f10a1a31a46298b8313da17fc5f989a30cba35440b58630872327d44f6843506c610b422c89f102c218e40c2863f19c60f4c1e189ef015e22143948aab12c20e4449d8b94872327bc28183911276312c58f443593e6159421a816113ea0dfc4fa839f14be377c14983c307ce21e22b2c96113dd1166216836319b618e451a818502fe0f0a21ac9ed13e6069c02e81ad090e27c43918cd311b6116220ac565086a10523c0cba70bfe3162114c397134608a23b3cc1b0ece37a46e747679a5e306c62c8ad51b9d1c0e4058bf9127626d440488b110161dac3898919037d120628b8c0b085511de6978781072d116649d88cd090106760b5815f13e226d4239855107da2aa423b40838c62197202ec9f913ea017415580830d1e1a444f68363047e27dc0a6c497127637841b18dd511961b7c0ce803114221ecc6558d810ece361a02ec9ed01062a84348868713e227cc0d3868f19561ecc4fb81dd0002017449d87670a1e27d40a6845907521bbc239826288b334344f7414d884a05444fa8497078e0ab4202405d884a27b44fa839f1186116455e89ef0afa1ca402e89f5092e0e7c4e284250e060e7c212825b03060532381c70307ae30ca02ec42502a2125c136805c957b05c403c49b3864e06fa44ec9b10ed624ec440c22515791f1e3b3842f013724ec244408393f227b4041809b13ee27d46f084971102054421882ab078a37541d4893b0756311c1d689290dde30fa04dc9f713ea37544f9808312c227bc37780b30752026a3b8c9ed181217dc44e87708a2f38bc5534083810627e21fec21d0d690fae1fe83c48107020c4fb423f93ea0c3428b4083810627d424b89ed1bc2220411f8de115d20d8c6ea849711022ea41f5819c847f24ec1d5842313e226cc39186270912344c11f87670c7e236c33682b70f8e1b5a389c9b512761dac313842f1221020e4fc89f313da27d438989f701060fae0d3893b1baa1ee46e0896108e627bc1bf809b04c71dac4d883ab044a0eb4193855e8137232c212840e810727d44f98dcd12c227ba03cc365084a11640b08dd502a2125c1bf88cb052600ac6b8855d010601e43f3826301360faa6e6c1611baa0dfc52f82929b8313ec19384e08c0b1814288471393ee27cc4f681a70e2632964f88627127630da389c9ed13ea125c1cf89c507e6375421289f10e4627cc0d3893b0c4e26cc1eb81f1082a18fc465899313a60adc14d842f0e25317e51f8a868cdb13ec3364c3799a6119261acd7f103e36146158d2c954f319c63889f117962a9c62e4bab93f226d45d5468993aa1a222ebcafd0bad2f166b48ce6965327e44da847306092c265fd80f695d719443d88d7281ef20bc61a87451c02380c1c9840901ee12da41ec9b5107920de3a28836867b2c2419e8c7e93ff347c69e833d8d2e2ca219cc339067a280a25fc9ef0146) (ReplayFast.packedGroup 6 0x380470184b71252101c4958633190a18c41d8882c88b727b44f7857d1c02380c66584cd124e251446088af17190b1638782c486231a2c18844598e5a30c203ccb8300f227b221acb8313da27bc5cc8564881330ac59c8de31be630d47008bfb188e03da1c8c76709990b9e6f1860b1816306c65b89771a5a2ce47008e0317f624ac20380f7190a0b9c6c2433d99e21eaa183c1d513e6125c6c741c798a633bc62d8c1b18162674553412b97fa2ecc642407993de2e645398a148007000c4fc40099a5e327c5eb8a8f19ca2f2c6118306800727b400481c713e6000c61c8279136a1fdc343872313ee0e7c03c85030afa1b142ac88bb110a25e430d86b9084a2834116893d18660c2a03cc003001227b40e389f3034e30e413289ed13ee002400181c713e630e413c839f025601e218dcc8718ae0e02095c183084a103a03cc1c713e61a5c6978b830776314c0528cef18ee1f1468c87eb0fea324c64f8bd71a3e27b40048003187209e425180591b46336c70889f718b6306c605899d00f234fc19e839106362af40954391987209e425180591b4635a46b9831a84f3069c3e38a7884cf24ec24141c793da000c0048c39038e29c43ca893d0451071e4fb842d001226d44f6800318721fdc39181c71316228c6da8a7f1c6a26bc22c89c907561b2446988d510ba377c20b838d0a0211fc32986570e1e2e0441282ad08c61aac4204265931625f20e3c723127608a40e3860884531ee43138cfb027a119203ccb9b13de31742408bb1175e049c4ab8ba6801300244f9807912c227ba004c003001208a45508b3c8453000c29280099a5e314c5c18cef18b60eec0528c77176e27c42868c6918e227b403c89ef14e62e6450a8bdb1a061f141d08d8913fe000c0048a7119262fcc622833d13ee38446f1839f094637846b48d73045227446d1831a845327b44f78c0b19262e0c539857d1a5e33bc62d8c71173228545ed8d030776029463b87c5074236244ff89ef0ec625841c84009927601e44f788bb0a061dac3e6800913da15f439484510bca000c6978c53170633bc62d83bb014a31dc5db89f10a1a31a46388a73173228545ed8d030f8a0e846c489ff045227245508b3d04ce0eac5cb826484cf26c43fb8739075a260413c4229927627bc45d85030ed61f344f6857d0ec6368c3948d05110a13344d889611be61adc5cc8e1113ee14946f18229172e0eac1128267162d08a66978b8319de316c63889ed14e628545ed8d1b1a4634dc60d86371926329c605833d045235d422d43918452368c35f433b9172310a0a6c1ad195501e60a6800300f22a84292414d93da000c03c814d0e8e27ca0e3c93b11fa235c5e8842e829b27dc4f68003038e0eac211873f0d92053403c8aa10d221a3c4b4828b0d6e1a945cd872911fa0cea0a6c9ed000627c44fb80790d1e1a440a68d6916ea324c0e388d711b61d1c55089690516368c4ae8c0b18a62e0c6778c5b18d231c44f8850d17960eec0528c77176e31f43e283a11b12130449d8df300061adc6f18e111836267423b8435173635cc64d845b11e2380a1c7ccab0eca209a0e3c0030fee071c4fb8423073e0e4439f41c7800601e455087f713ee27b449d83ad13622b7c30e8b4d1302071c5cd87471a3637cc348868f0516368c35b8de317060eec62980a519de31dc3e28c5b176e0e846c48c6918e227c42868e111a5e2dd40a68c931ad22f2c46184c118fa35cc40d8ca313c6182c59c8e010ff616fc2048b230c620c1c3d58a150f050a2e2c4888f1ab5071e3bd81c6839714044634079851623341c78d2f18a62e0c6778c5b0776029463b8bb718d231c44f8850d13da000c4fb8b7519262f2c68187c5074236244ff828b1c221adc03c89f113da000c4fb8b750d6e0a2c1d5838f171e377c54689d104ca1a945cd88fd067501e64f98d3f00b20cf46d1881b039605c403c84a31ad235cc18d41cb93da000c4f988a1034e1adc3dc893b11ae10bc1c685350a16127470184cd11e2072a132c9ed00060eac5c78a8d13a2368c4a78959127637846b487f7192638443dc88d70ed60e3460584771736140c45d8d0d110a1f3413287b6871f0a2c4668d2f18a62e0c6778c5b0776029463b8bb718d231c44f8850d13da000c4fb8b7519262f2c68187c5074236244ff8e11071e27cc69f833d0f0205c403c84a31ad235cc02c8da306351e066978c53170633bc62d83bb014a31dc5db8c6918e227c428689ed000627dc5ba8c931796340c1c78d3f067a27cc45081a70e3e1cac3e283a11b1227fc14588d911ae10bc1c685350d6e142c40d849d13da13340e187150ecd127602c8da31be6378c7088c1d1a590e3e3948b9b00060a2c35b88290d4a34bc6298b8319de316c1dd80a518ee2edc6348c7113e214344f6800313ee2dd46498bcb1a061f141d08d8913fe0a2c1d58de11ad231f435b881b1bc61ca45cd8e111836274402c8d1b1186302c6bf849d1ae626744bb8d850f420e643c0838e8d4b27dc4f680030756377c25189f11a5e314c5c18cef18b60eec0528c77176e31a4638850d16ea324c5e58d030f8a0e846c489ff1bc235a463e881b084a378c7088da31afe0c6c4bb8d731a5a230c5c486a5034e22844e282ad085e126c630482993ee109414583ab10b627440b78d4d085e0a84414485b85160eac4fb8ac113e2))))) (q (q (q (ReplayFast.packedGroup 6 0x125c1c4822913e60b9c1d583a90dde130c4e882c913e20dfc46586df08220acc0248043022a26c425c8ae91c320804348848715b62c743b482ad18f20f6a173c00313de0e244fb80711baa27b44ba8df9128e1bbc46584c306fe27445b289f08593274434387231266216437f863b08c108a66f083a91baa0d8c114830d19f908a66ea88cb1bc200a436f407180e227e2058c7f70f720e3a03cc7690911012e043804a80e327dc0018071073e10f46ef407180e202c466d89ec80e327b405889ef00e215fc4fa87ff13ee1ca445a89b1128a01e40c18dd309c62f7c65486f1125901e603889d1016227bc649807913ea02c44f7807113a21ffc5cc86910d1e26dc1d8407995d210642c1407193ee27c405889ed13de27d42be872900f20eac3fb89b11a0a2f1c03881831932138c11e85d3044a3122038c0b113de2e644fb80791c2227d435b8d6919260e64038850311762a8c25e407193da27bc4fa87f7075626c426289870afa1ca4682847f04521c3c4e6893b044a22ec1d68c3f07ee01c203ccd6918a62e0c6778c5b0776029463b8bb70f8a0e844f8850d01622e6460589ed13de29cc2158c6900f22f6c10f84c1183626744a48c9307a634941fa89f51c221064394857d0d6e206c6828da31be6378c1cc88a10452273422d8d2d1afe25da114c9f513da1d1c54640b193ee02c4001839f087a377a0dcc39f087a377a058c0b113ea27b40dc83ab1c1a30e411441b98162189c56f41938bda133a058c9f713e202c44f6819300b206e2058cdf912920e9c05841b993ea064c16488d9075610644d887f71c1a06e45cd8b951be906e61648da313da27d43fb89f10326228435b8d6918a62e0c6778c5b0776029463b8bb70f8a0e846348c711836302c4ce8c930a2e087c260850d1c2237cc6f183d31a4a0fd440d860b037227344e4894f15720cf46298b8319de316c1dd80a518ee2edc3e283a118d231c460d8c0b133a145c10f84c107a634941fa881b1b46378c20380030d82314c5c18cef18b60eec0528c77176e1f141d08c6918e2306c605899d0a2e087c26083d31a4a0fd440d8ae51b4627c428689ed1c02380c66589271252149c6bf82e6880f34b46bf8976867b34646508d731946278c59c8e011c06332c2668bfb124e24ac29389d908ee03da0dcc9ed13ea1fdc001819307120b241d5841913621adc6498df91c2237cc6b487470632349c5468981130e1cac19e419393da0b2446c89f711ae0e341d58419084a14bc4d889f50fee324c4f98e0d037227444478465085e0ec45cd87290be230f452b85e71c36064c387871511f219ac27941b99ad2314c5c18cef18b60eec0528c77176e1f141d08c6918e2306c605899d1926145c10f84c113ea1adc68d85bb10360b241d589f71c1a27b446c88d7071a1064212852f0fee38446f98de31b460e645cd872908fe1c3c38a8407139a253c0dc8d2d1afe25da232c2b70d22232c18c8c18837327d47008e03181223c449589291136196c32981b915f1101e39483ab1c1a235c4d889f50fee34ec45f84870bce13f470d88f907c219ac27943999bc6314c5c18cef18b60eec0528c77176e1f141d08c6918e2306c605899d0a2e087c2608d1b0b76206c6d1860b1a4627c42868df313da0f4c1cc8651139a27243d88d731946278c59c8e011c06332c5fd89271256101c494852701ee32141cb8cc8859326c44fa87f70d6e35a46298b8319de316c1dd80a518ee2edc3e283a118d231c460d8c0b133a324c28b821f098227dc0018df91c2237cc4f684c5178e26044c3846511420e2424e89d1139a368c19e8b9b0a6a26c45e3842518321bbc1a982c90f7222746fa45359a32348c2dd881b0a6a328c6b98ca10bfe30b461789a30cde19a4335805d1176107451389e48a6b378c394857d1be627d469685f71546120a24ec9ed13ea11944d887470b85120e53c85550a290cf66d18c53170633bc62d83bb014a31dc5db87c5074231a46388c1b1816267428b821f098227c42868de313da0f4c69283f51036182c19e8c53170633bc62d83bb014a31dc5db87c5074231a46388c1b1816267428b821f09820f4c69283f510362b9400189f71b4627c4286842502a2378c4f686c118321bbc1a98d7f059225dc1e28d2d1c06332c494852705cd0cf668c8ca11ae6328c4f18b391c02380c6658bfb1256101c4948527067a03da23bc3970f5511964fa86b71ad2314c5c18cef18b60eec0528c77176e1f141d08c6918e2306c605899d1926145c10f84c11c2237cc6f18d1b1a4616ec40d846513a2368c3058d7f12ee2ce46968bfb1c02380c20389291256321423b80f688cb35a46298b8319de316c1dd80a518ee2edc3e283a118d231c460d8c0b133a324c28b821f098227d435b8d1b0b76206c69189b10fee27cc0018e1113da170c348868f07622e6c14586c113ea1adc6f98d691bc6368c3058d7f17be25dc59c8d2d0ff638047018b23080e3614642846488ef17fc5758d8488cb35cc2ff8cc2876335a44fa86b713da0e641458da28733378c6298b8319de316c1dd80a518ee2edc3e283a118d231c460d8c0b133a145c10f84c11a3616ec40d83d31a4619443d88d7319460e6459c8d7f1be6378c5fd882f13e214346348c1b1706302c4ce8c5313da0f4c32887b11ae636145918de71bee272c25085d70726) (q (ReplayFast.packedGroup 6 0x1e2c55a89f705f605f4487843102a222ec3b589b1044a10a41d6846709fe13e44e889c91542157c3fb8813101e204423989f502ea334424b82ab062a08bc1e28e05124211aa058c025005627bc0bd89ed112627dc3c583ab0dbe08fc15b80b081ef1a4440886d2807f314c4f88c690a1a00fa053c9f1136a11cc0ce8d58809b29244f8402b804a1e2c015403f95da2fca015c9f9007e27b401589f3154622ec3b584490aaa29e201fc9f9005600fc4f6857d009a27cc02c8da31ad634645c183bb18a60b9c052802514e62e640538c770fd6316c70889e90706324c64f88a70982302c5638c5d1a4616ec5728de31afe207c3058d191a4637cc3b78d3f1ae6010c07b8d851c02380c1a08c2b076e24ac584404d93e2013427f82d6809b26c44f88a951b4a1894253403f93ee27b44f989f913621dac015803f154620fc2aa8a78807f27b401289f313f2016401f89f113ea1094026408388e637d201fc9f9005627b44f982e5102209e2015c9f913ee27b44f9802b154629e4012802b136200fc34882fb0b8501962438d44805727d401286a913de27cc4f6802b00b201360be8dd5027e1bbc17d891509860c943278bba805727b44f980591b4635ac0158c0b0106339c633803f009a27b44f981a713e224ec032839f141501963138c36809b324c7088d6b000a34fc4f986971a5e34645c183bb18a60b9c01281250fd61fd42608d7f00e100ae4fa8dd5004a05f43548151092e27bc026844709e20704143813f06fe1d34032802b02b2008c3b589b116e224220e0c9f1004a13c43b5809a8353049c215403f93de00944f986971a322e0c1dd8c5305ce02944f689cd139205440be84250ede34bc0e08aa31afe1adc01f81c113e627b461c8278807f27c47258b750fd6324c3fa8c9f17ae347c40681a9007e160453c41a99b0604fc377876f13a2368c5508de30d6e1fdc4d88d7f1c2237cc17d8d2d0e7225dc1c08bc4807f27b445085f7035214ec01f41a993da17dc0d482c5072107064f9802513de1dac4fa8d83084a05f44e8840d110624541d484290dde193c0ff41a9807a13bc0e081a887031fdc41183271a3904965cd89ef17060eec62980a513da31dc0928381014e308c641438f93e20a54341862109750c4618889f08327108c1f740719bc6207c3058df300e235cc4bb8d8503250e1e34385c6870738545d640f79afe37cc6c28c2b01ed0e061dd8c53014a31dc0928c5f014d020e6298b9b0206316c6338c7113e22e0c1dd80a518ee27bc4f68c870702180432e400598a62e6c0818c5b18e227bc5c180831796299c0028a87147e1972041c10318b62e0c4f68c711796299c6118082867b27d46f6823e866f27441c484c280d3001403443218fee2d3211fc9f505560d8c6f0823f0dbd0c1e0ee891e85cf02943e242c993e6108c15382f105a50aa65d88baf0c62180c302422f892e09b41fe421d8b7a250a103c8d91c31064e59c8b2317f6379c41789cb106d015602a81a280e337cc6f18d911b260d0435b885f143235ac190405b82821a2c2424025800627dc03880250326016a0fac363047d064e1cf843d092e1f946ea83cc80f301e414a40f79bc62ce45fd860b1a5a03dc0b48a1880b727e402d819313e2189c1d58ade837327c40fa8a7a83272524012408b81720e24261405b800627dc012807100b60eac534808b03aa125c4f681510306096c5ba83071b5a25d42718c8b0d0a2fac4f7889516e200143c68ddb1215022e0388025000627dc02d83a707522c9c53484c307060e1c0ea849702a2060c12d860706ca36b46458beb046a0aa41f5405b92920092024c54f0961010e63f8048804b000c4fb81b913f2010c0c9800313ee01c44f689750086022c1d5805b004a27444048e1915d222d43488522832727c42ac862e804b27dc001807113da25d4021808b0752306c5c18c0b133a375421281510e5229cc6f983bb18a602946778c771926327c0c584971bc6316c6d18229173212040c9821f04da08746df87e711960a4c35a8da1147a1a5468c80251a46130c5728d3d1afe358c5d3839d194224dc708804883272e0c6298cef18b6306c4f68043181626746498a73000601c44fb8dd512ea022c1d48229173212046f987291a0a26c46d183ab00b610941dd80a518ee327c0c58de308fe18fc31d863d0bda38442088473032634644538207139a27245508d2315ca34f416485550a9611742668d6b0b7630d46b98ca107a608bc61288e0859326c439488db099e1da430e864b07b6169422886170591081e5c183bb18a602946778c93031631dc64f800313ee01c402189ed00b625d404583ab1be61ca41d4847f03263464453863b0c7a11cc70884250bda26c46d1850d1836302c4ce8dd51bc6316c28e8719040231a43488c71099e145c30e864b0c82348c6178ae51a7a17fc6508937199e169421a816b1aea081c61a42c98bca1442114c3890dde130a0c9c63b0c7a11cc21285ed1362054439489ed12ea125c1558229078a34145ef8c470536166c2d284f70c9614b40c9408b9baa054439484970832383423f826d128e232c15b821d13e22cac4cc842e80b710940a8849713e62c546f682ab1bc20d8c36f83c5061a01cc19b808b119e359c02d87af1751012640f8d2d186a26944bb404393ee01c46ea842502a227bc4f6800312ea) (ReplayFast.packedGroup 6 0x27b40d389f903fe1ee46528df312c22e6c0b8839d1c2227244e683850d2e34bc0158de31b4634645c183bb18160dcc4e08be70f8a1fac3fa803d13e602e434b8d2f1a322e0c1dd8c0b06e627043e28be70fd61fd463489f903fe37cc4b08b9b073a38444e489cd070a05c40158de31b4602bc70a80b3016e324c36f8c9f07322f5c60d8d1f133a08c46388b911a460efc021403d9b8200f460d899d04622edc6388bd71a3e043c4f989f9070a07fc4f681a716ea3292087cc931722348c69f8c7f0086378c0e0860b13e627b40d389f9194a1ee44b08b9b127600ac5c18e03076218ac1548581071a37ac195842f154615ac6b58d750f56102206cc76b1362109449d822519ea0544236403d8ed62584212893b13da05f408783711776057401e80d9036a1b5a1dfc9ed0e2217dc1d884ef09f61f7c28d86670ee10dc63b58961127627b4388810f1776057415b80b3061a02143d98dc1143e0dc429c8be8876315144f641ff93f226c40b8842513e627b40d3802b0cfa0e7c1d88627077e07fc1c243bf99a610bc38983f308da054c5be897b08e6266c1e743b1870a07fc4f843a393da2a8c2578caa83ff05840ff439d870a27b44f98171005610940d389f90cfa26c444589f5073a0e7c1d18723047e1b641eb846d02a62df4537847311ae309c21743a393f226c444589f50ed6109449d81a70cfa0e7c1d189f1030600fa1d1cbcf0b0210bc53786230456190a1cec9f9034e19f43dc8a6f0756235c505890c845736f448841ff86fe08aa0aecd8302fa07fc05b815d0ddd0e660be8425081d07fe0ff840c870b27cc05c838392c227ba194ca0b11a211fa176c43d176902e60b8802b13e60bb405c826503c902e617689f913ea109405c83371bf202cc05b82290dbe0f0c43c82e90e7d02e64f689f902e200ac17689f507060e2405c867d179e16142c0842f0f7229ba0f2c9ed13f20544212807f0a7e228433e87110fee241c4d883ab11b2235c2178529082e0e3415b85f90a1606140e188cb03ca0c7c2b383291469079613c85df144a187441a81e507950e0e212839f10850bb64fc8171005619f44f689f313de0bb403f82ae85db05c44f689ef005627e42be87110cfa1ca4132842513e612ac4d8838313ea38540c184c305da10321c1c2530e5e1c1471e84190bda301c26789c9101e1da430e864b1af624240b3845113060a1a157c9f9095610bc4834287923a289a132c43d073e377a0f5c917190902e605c84c28377261449782ae833f1ca44d888cd06021c0c0d6859b090505c60b888a313da05c44fc89f3058a05c41c183810f16000a0b1c9f918720992023c37f02c60a1c5a381eb008e067c0dd438193f210f41a08ddf13ea0eac1c0438382e2336c4f64381931638d20b8c9f313da05c425281a70a650cc62528532808735fc656804284570e7c52f842502a2125c6ef8293078621e41ea83d082e305c44f989f9119a26c44f681a7035a1ee449d848708e60eb4473873882e30e641c08383000627b44f8836502c610fc0b8841f09be0cc41ee88bd070a08aa1ccc35f13e90e0e1c0838287230e8c316829287070e0c1af89f487070e2421e8330870327cc4f78961087a0e7c6ef422b846a08aa1afc9f9136223344c587f709890d061c4843d06610cf64fa87f713160efa198c4c31bbe02cc05b8b46865f2afc2ed42b586120ad203cc42f00f10c9667285bb17fa2ecc64282f68643124463842e7883a36aa065c34f0986204c065427993da27d413c853f1142070a0b3c9ed13de29443948166846f27d419f823685af19f4388857d09561c2a162c1ad034e19fc2398c2719550a2e49d8e03099a23bc287427993ea228438b42599376189c39189c2847f060c31f8a8c846f265c3ad4231970633bc4f68b59193a2ec45d781270bf62e9a117cc711721087613a8259140507d62658c2a838335fc40f419d84120cc4698832e83331b2c4ed412d939a1cca092c9f10d0e247a058c91909ad01c646d865e807f096c70a871a804b27bc45a8944800b00144fc4009917a0e240df400580e227b40028025005615f44fb817d02a2108c004889305f6245445d89b10fee0c84112803f1a3901c64f68005004a00ac2be89f702fa0544211800911262a8448a88bb13621fdc1128d1d1af600fe22588211032178c59d400993ee00ac058833c800b0494002839f13ed00164d88025005602c44f7812503321fdc1d58bc7033a04b41008d1b17060eec62982e7014a302c1b98c770fd6316c5db88a718d231c44f882871afe05ec4f689f71c220e9c1d486df16ea322407b85c30efa02146498d690d1e34bc11b800509820a2c0048d231b4634dc01f8070833b1dac09283ab013506660bd823f13ed04b64f8828702f6274413e8ddd13ee24f421c84450b0e0ea436f84290dde0214314835f046204b411a41258056224c012403f973627bc58087b10332061c01f40b1805610c40a8812513da02c401289f702fa15f40ce88a1154622ec3b589b10fee1bb468e855500ca13fc2bd878909da244c53083ab0642170c41086e1043906760588025005627b44fb817d047e00c434a815113ea125c21882ab078a0d8c6c087e11bc20eac2be878b121e245445d876b136208943ea85bf0f3a1e646e141759176203c500415993ea0aac0fa412580560094058827d127a))) (q (q (ReplayFast.packedGroup 6 0x11c4fb442b8ab226d44bc41a9979606a45e583d3086610aa222cb85025d10e621281511c82271221ac93b19b110ce6148ba686432e6c6058320886327bc45b8d0a884f276454288e0881327e43ff841302de102220ac80b0829107e35b8ca2882b05bc217441393f21ffc6a344098d0224c2203c9f513f2263c3fb89f91362374c262403f93ee060c01f43fd84b6060c60240bd805627dc05d8183112e27dc0c1802b06c602f216ec52113d902f601880bd1b02183416e84c28287232c0a14047887a011a164cd2f1a060b221eac72313f21a1c4fb802b13da0f54549800508461c444c78bf111ae1b246e343d5900a200c67d43a393da069c4fa88a10a7e263c388802b07462de43d48c60874b27e44e888cd13da1ffc4c5874f1ac22c62174c2e91b0a25dc3058b23076e362c1fa83a5094637ca1a6ccaf105e0c041ea834c87d70cbc25b43a5874a0faa1faccaf105e0c041c983d5896e0cbc1a783d513b90f9659c83e5096d0fae180832f1b390f9e59c83e597f60cba1eac5431bc5002e1ea800a87bb275c00543db93aa002a1eaccef13a90f4e0d08e2f177e299a1e8c9ef0afa284a1e7c8b318850efe63489f10a1a1f4a0f9cb83077633bc5f38c9f03e6087c60581f8825731a44f88c9102560efa1e6c9ef117605e2165c8b115990b2669782c90596345c4f542af9a5e325c15741f998362e0c4ce8cef05ee268c60d8b83133a33bc63489ed17220bdc0fc8320810726c43dc8082809327bc2f080488793354c26a43bf80562e0c1d88cb119210ece711886711c10ec66978790873b38cc3294399894637cc4ee439187ee199c5c042af8b9a345c15743879922345c26a43778d7a0a6c30d86b8844f314c11340d98e060362135c37704d610ca1c2c9d1070d016e4fc813b00b50e0609e81550f8d004e006801286e32d6c7278a52869f382c69a43419c121282197ce091a690cae6928ae4860338443a242e98982207a165cd1f10190b26400880c858b347c40d42b5993a1a72157c77f16610aa61d5840e851b27441a74287882a27da113c227090106760ce89f484b319c412c403f83aa00fa032c06513f109961648afe8167089c0594153918a054a0a7c023029d094e13289f681ef03dc4fc423198aa27ca117c0110ba1089e677899e842f0e846c441ff993e062c6c4412798a6049c5408c9483f337a435341e5871a2d7a0e0c9f912fe269c2ee419d80e607640ce419f93ee10b4465863882e327e440788d3098905765a38a4e817702ec5d4415385961d720a6cb59045d024614f82b480ff204c4048314808f2d1c209402b812227b4023807f005627cc4fc89f7034e010c198838301b227e4087847313ee109449d8225066218743c581530c72023c31f8b9d030a0f0c4fc89b10ed6377c1f3887911961bbc15b8327085e24c43ea8847115227244e6828d08e102464f9804700fe010c4fb804713e601fc4f681a7066227e44b089ef127600ac0a681530f7211cc0ae8091074e1bbc6e0826282bb27b44f9814d0f0a27e40158047034e0cc40a98a79056e10942078dd51195054e212839f14be18e46ef808f07ce0f5c1e1887908da232c0a982b716fa1eca0a6c9f9136227b44f9807f00b2011c0d3833112c227bc49d876b02ba00ac0b887b908e600240a64171834e0cc421289f912c227bc1cf89b112761dac0ee88d114be377c20783e707ae023c23683c302a621e41f286ef08e626ca0b3c087044d05764f889ed008e00ac0ee89f313f2059c4fb89f913e627b40d38ca513e2011c162839f136a00ac0ee893b0c4e334c21788a9084a0fcc23681530c8625ec239815c82cf27d42f588a1175627dc4f083ab084a07ec0fc83c682bb266c3b983c8829b075c6ea86ef0985043e3078b7c816f26d43b5893b119a189c6e08e2080ff02dc4fc804713e601fc01581dd13da27dc0878cf704ca0d7c15781e513dd043e4a480b98756241a05bc9f713da27d405b80b912ea10941328df9021e08a418483a710f20ba46ef410f93f226c44f680470e222f344e489cd005607744f989ef04a635bc3948c070bda203c3b484c5120a252c4c1861d0c96059c1438450817302dc4fa802b03aa022c4f789a1008d02de4fc89f300b227b2059c9e91c4d011e4f689f3008e01644fc4047800a011c05980030f16228a059c047000a27dc0598381114502ce4f68cdb008f27e4002802b13e627b44f881d913ee02cc00184b5087e02dc4f9800513f202cc4f689f7096a000c01589f103ae25844f789f702fa137c6be80470c7102ce01589f103ae27b400281dd016602e44f989f913622334180835f13ea0e240d68a7912761dac38185811022152c1d6841d0536384c262822911be13bc1848b6e817300141af89f501660d044fb40b793f227cc4fa87571142262c63087f7042e27dc0a6838b067a10746ef84ef0e7a0ecc4658426816700ac00281dd016627b44f789f913e615f4002819f005627c40eb81d913ee10f41c840b3967a27d203cc9f9065e1b4a015c02b13ed00f655589f8805727b401589f900b227ca015c9f302e200ac05c803d008727e44fa8aa313da14fc4c788a1034e19f4388876b120e1fdc46c842f0ac223141c683a30bf21e4c3d18833093d00f649d89f313da069c4fc8171005607fc3dc847301b200f403c85810ce900f663489f30172) (ReplayFast.packedGroup 6 0x27e44c58a991681020e047836717ba27bc05c82bd01060d9c5ee89ef0ab20acc2d588bd0cf237e41e1408384a6020a047c08f012e0eac4fb88cd0296001424b807b04d2083c06189c4811f27dc4e887230d0e092c31f8255011e2a341c289ed13de0614225424b812e0eac4fb84250a5d025e4fb89d10e461a1c4da8daf012e0a3c03d89d1136a1a1c6d7826902962dac101824b0c69025e4f6802b0016162440488dd047e10b404b8201081d0a3e4e88687136a01ac1828ad90e6e205440b84610d46236c14741898312002a13cc9c711c109264fa82a310e908a603581df0e9107e60ef8ba083e70da414a41c38fa61f1435d8c5301490156134803300aa298a073c03301cd06a601d826907d62d9a0b3c63f1a29055e21680390345054e430886311c103b603a811901d904ae2128a4281b309a44f98039085a2b4436886d6812b302c0d4408d812a1502002c00b0009010e2ff83b08017002c02189f513f21fdc4c789f9136227b42c08585085e1312021c043011a27bc0e1408d93da15f4005404393da002c2c089f90b0a10bc01582ab02a602bc4d8876b064e0c54187840b0ee6375c49d8909008611a427d8156808700ac4fb842312761dac440400b93ee00ac4f6871113f226c433e80d906be1fdc4c7888b120e35ec4e489cd11ae236421188d111261cfc20b81f3001623f40e183d707d20f8c2038a4107aa11fc156872d0e3e20945c086590a02059c0f2400b811a34bc4fc80d906be27dc3fb8153005626c433e898f1af6224c11480431a36101c6498b83077633bc48388d907aa2f9c64f8bd71836002c10b89ed084623446d88b9b1ad237cc20b81f31bc61adc6d18c0b133a07e419289eb1b2a04ac305841f16720fd45918d7f1b0908a64fc80d9005627dc21187f702a626c433e898f1af62344449841703e60d8c1178a35061a2ef20f9c7f7136227bc05e8b9512bd036606c89f5038603644fc89ef005627dc21689ed0c7229c431f8db08387054c015836313ee28d41878ad708460aac1cf873f07ae290206cc153005627d41b189f913ee03641178a35061a2ef446586df1422070a06cc9f5005627dc216808d13de22ec1b189f913da0aac49d80bd00ba140c3af80d90535055e01582ab13ee108c1b1808d0ed6055a0e1c08d1276054c015836313ee28d4187822f0ed60ea4377832704c613845c58b1e82af1f343af89951c59054e0a989f513f22744204415393f20234165802b066219f470b8de0809322f402440bd93da27bc2be8952811b02344f789f90cfa26c44f680bd13a22e9446b82d6817b054c05e808d13de27e44f687110cfa15f4397802b13ee108c4d887191ade193439489c90ed2141c46b82ed0bda092448282dd0c961142046c153005627e40468e1518420cdc56b8a9d07563782046c9f913da33dc1c48153005628a41878ad702a600ac4fb8423045e08a41d48157011a0d2a0a9c9f90cfa27b43888d7f136200ac4fb86c1170627d46b486b711160d7c4838ab3090627344e48de30756236446b8da30a92170443689ef17362e3c1c68389080e33bc6f98cf319261a2464f81f31aba182c0a9816502d213344158301072612dc1978bfb167225dc6728c0b03f22aec1d18d1a82a727d435b8d69080e324c0f98d5d0c1627dc0bf8b8319de1a2464f89ed0a7e27e44c787f704f2346c0a98da9181617dc0fc882b0b760c044bb82da82a700ac4fb842313ea27b40a983f703860db41bd8b630ddd120e4fc89b1005627b44fa87f7131e1c4433e84c507562e3c203864c86430c845c8439984d200e4474434f865e0e641a74477919606920bbc17700cd104e2ec8c0d19c90fae52381a2839727dc4f98bbd018a240205cc0b913f2204c4f981cb07d627dc21189f90cfa062422989071362065c1d58c0711ae23644f784170e522d841ec8db30bce386c30f89e687d712644fa41cb839622ec0c485030e5227cc01c89f706d61ff41f589f5084602e44fc88130cfa24ec48389b10ed6312c36489df19c1072e4f780a313e600e44fb836b0ffa08c41f589f5017227e4409867d031224ec2328413139a27244838d1d0ed621b4426884b109e21445c588cb05360adc53b81cb085d104e1f589f5017227e44098d4887d727cc01c8ad313ed0f3e4e783ce87cb0c041f542db87ca0e4a05cc9f713e611dc209836b007210b4166848313f219f416d80b91bbd120e4f98477082627e453689ef0312140c49d836b0e5210b401c82cd0cfa120c1ac88bd189605e4364890689070dac057835087d70fac1c94413882627e2240c63d1669104e23b89d10cfa104a23bc49913e9115e1e48c6519210d261b38cc716aa00b4518835313de141445e85590692283c22b847688fb27cc1d7803919f111de2f7883a88d722344048af701d5119645e88b112e111761f6847c88b722f4556406b93ee01ac49d86270852282a10dc5ad043511064568dfc84bf27e439c8441102625b20f4c93b0ed62c9441984fb08cd01ae4fc867d00d6374c0f4890713e907a64fb89f91ba6060c33e80ad1952130c009889718de1032035c9f900d627d433e89070756282a035c9f113ee02b43b5849912c227bc035825f030610940f48b1b05260c9c20682ef1461112e1e1858a884f268c213444995ba1ff2223c099034510ce45a850312761dac5fc87d6808f)) (q (ReplayFast.packedGroup 6 0x26c440488cd13a2177424d8ced130a00ac1b186910d1e27b42c483cf000610b4060813d01fe1da42b1852b0a8e384c484855d017d0306002861113f205bc24340bf84da08243bc84b300fa0fe205bc9f3085a27bc45b800506d600e42c982cd05be054449e89ef0a061ca40b38c4b02f205f40db8a5a811302241d58e19011200fc0c28005074e0ea448d8a311b3627e44e882b3000a28ac57489ef1ba203044fa4089800a366c4fc806d13a237fc347849713ea2a8c235407f85522f1a036c42502a238fc4e2403f800a0eac36f89f903b227444d88809153a33aa012c1851489006603f88e1007e27cc00c89f50ea200945d3807513f202b44d189d904ba01ac3fb83f700da077c0a28205041a126c044828f09c901b603689d9003227d44d183f713f21fdc03f88e1007e27cc3a889f7030600945d3807500d60db4272849b15c2291421281e116360a4a036c01913ea01b44fc87f7004a01fc5d388e1015a01ac1a988bd02a2086426e89f0803327dc0c1802500fe2e9c03a806d13f202b40e68c2f185a074c4d1825d00d60d9c1b28019127e022c1b08d3313de280c43f848f160608a44f889b5069100664fb802503f201fc4fc80ad007e27cc05b802506ce27dc03f8ba700ea02b40358019185a27c40ea8b7517c627bc37e819b01d22d4c525407f80fe0aec0e48025092e27d44fb8183148a109405f81d503c226fc36f829d0f2d02fe4fb80190dea01fc24b89f513f21bac05f801913f200944e489cd185e30b40e981cd015a31d408582bf1c462dd44f789a313b2269c19640bf93e226d431381f080ff0aec03f89f7004a09740358183148a10e41d386df137e35e203fc9f7007e27cc05f89f50eae01fc03689f9004a02b46178c2d0cd219bc00c86f501fa2dd437586fd1392273436d8aad117a07f43fb88c481fb27e44f889b50e4608446cc40bf80fe27e400c89f7017e01b41b28183004a0d9c03d80ad185e30b40e9825d00d607544488b6b050215b40cd821d01e604d426140bf93e203f44b180be81fb006401280ad0dea27e44da825e817f0094036801913e21c8c4fc89b50dea2dcc45e83ec80ff0aec0e489f9004a02b412e898b182e27d4114836702120f0c01680f300da1a340c08025015a09745b98a31117a141407e89ef10fe0b5a036c01913a227e2024c15300922194711403f93ee060c0128039085a290a012c02b004a0eac5cb402593ee006401281d507fa1cb401f89d9185e30b4579800513f226c40368de50dfa27b44f785e10a9e1422036ca71005500960158a7113e200944fc89bb13d2189c015800b000638a44ec8c2f185a2bcc00289ed049a2c1464282f100da27c44dd89f70056002c4f48003085a096c04589ef060e01fa036c9f5067a0fdc3fb898b0a7620945ab82d0804b00644e889f88033009400c80050a4901a63618203093607742ed401993ee27e400c818313462764034806d13de1ca428186f30d1e1a4405f87b313de22ec0f740bf93de140c39489f31b3600e41b581c900ea03a4228406d89ea1a1c4f840698306096c08980bf13f20064034818300d604944ec802513460fdc0a8825b136a0e8c18c806d174d04964f884f512c227ba089cc1513e5042e035825b0502042a05fc9f90fee0092034c1e103be0b745c94019804a00646e98368803330bc61681d3039a00940348113030601ac05f89f109ea27bc00c84c70c25044e035825b015a0d841fe80bf13e20a04085c1510736136205fcdd3049501a601287f713f101260a983b2804b27e408589f5009202fc4fb8b7513de27d4085804903ba001446689b1001627dc4f6825b134637a46f583fd0e5a044c40488b50afe1774012849b00d1044e4f4810b13ee002c00189f5009207741fe8281136200ac714873304d60014466842d04b630bc616866903a619bc4d189d9017604944fa8363119a07346f48c2d057605ac2a781c9077a0a9419c82d50666066c187867b173e0cd40e0898500fa06640898a04824b2e9c6f28ced02ba126c1598171090d02fe34389f080ff0aec0e482a513e227646f58c2d13de0494367833503360d8c16a4049800a23344d8800b13d2000c01589ed04b630bc616849703d60754342861300f217f4404807f184202fc0248a2883d726c448f89ef184201e2085c31703aa27c431389f9136a077408589f500f60d2c466873706ce042449d81eb11510d2e4fa81f913ed0c5e4fa806b062d04262fa81090b5104964f886270e621534357410b93ea27dc0fc830f069627e4466820f136217f41b38e2b021604944f7434b869627e20fcc07b00d6096c6ea849703f21f945c9410b830601ec12d80ad16ea0f0c12b86f313de00b430680e916a6042a1a5c1dd03aa0d2c03c43a38aa226d4420438592fe27e21bdc9f306d60a4c01786b086d327e40ee81d50b860d2e4da89f085db09744fa82ed17450cb63fb895e864b20244fc430590121a7a176c07b03f100960128cb285bb0e9c50542db93e220242ac845c8203002c00140e984ba02b408080e885af153c23d42a387ee116a04acc1b181633a45ad8c53038e143404a423d9c1a08820ccc23d033227c2147c8a1065909564e6894113721cd2125c9f9136a35b2107c9f90ea61a7a022c3df008a04520ffc05913d9052e4fc88170d221b4a061c43d09a5025e63b81fe811f) (ReplayFast.packedGroup 6 0x114281876b0a6221dc134815117ca03fc600815682871eac42b841f076e0d346c58df31b2e128c1f24135867e3472096c6df00d901161af80048037007400d89ef01460112092cd7f0d6e320208fc9f50ea21444139889909c904766778b850f7232aa089c173058d042e1888b6081e71ed4079410982fe036207fc63f182903ee4da82a312dd03ce4f884db19f503b608f837481d7028c4b888bd1b4d03a64f78729127623344d88cb50799039e00780110fd9036600282690871034e11a86c281831a1c39186fe816f26c449c812c811321cc361407393de05d42e2405986f60a62026c9f3054e0bfc2cc403f93f210bc5a6403d890e27e201bc1d7029100961e18248800f00b412e8367165a03ec200805913dd000e0038611009a00dc00189f306d6158c05c8d9b021227e44e88007007a27c40ee8063093601ca003c003009a02e413489f3085a0dac01c82cd006e158c6cd89f9000e27bc394802502a208c40b3808903ba1a1c4f88c03007e2f940378cff02860a4a044c15104d227442c988ed0ae637fc52d89bf16a1013600189f913a2001c4f78593009a3744654872911da1094154404d93f2001c4f780eb13ea155410389b6806f0304001803713e60ebc216803901a60134054891b119621ba026c003006e09a406083af01a60ab44f9803906d604244fc800713de1ca42c98c13009a17a42d780f314ca01bc60b80b713210136001803704d227cc1b5803901820ebc0698b5d0836232c06c4037806e001c21a40379276013400389ef0a061ca4110863f000603b400389ef13f20424687804d0f0e1f3c3cf88b70e52164c2188481018203ac00180371b1a03a201bc003009a001c4f787290b26304c13489f90212343c3ac8431116e120428182210c7600dc33989f500f6039c34689d101820eac12589f1011220e41e180ff02c2307a076c9f3085a00e433286d681d3155421d40c1800e27bc0758555009a001c4f787290b2610c445b80c1090227e44e880e90182001c4f7804d0a061ca4110863b11b62fe423740e9997a27cc074878f172e3552074c9ef0a0622dc3e787cb048e073a060c93d1bbd0226001807b021203ac04389f913a202241d5824b13e20fc436f408993f22744001807b000e27bc2c98089018227c202bc9f3075e366c2168039053e29642c3829300ae05145fb40c1884a36fc468806b153502264fc89d10e52164c34388ed084a103a003c00713f101fe0c2802d1b8a28c2034c15104d215c42ae806880b708e403a8068800f1094084805b000e01fc00180ed013a022400189f30462067a003c07f00062744076809d084a26c406089b101da0d7c0848425000d0306165893b01120ebc11882ad119610ec154814a80b727c439189d1136a35b4343805a81132744403816f017d01fe07689d102123524001808900fe03e436f88cb148901fe00183470112072c07689d10fe6201c2cb80be800f001c074807f018102fe55180648113000c08480a301da0d1c085826913a2076403785711806366c05f80888217054421289d113e21a1c4da8d6d0bb60eac24d89bd018a018421283ab1196103a030c0611af103b6076810913a226d420a8d6c81db27c400189f506ce028c1348b7500f636fc67b80ed0006028c134836700f615c45ba810919ee042c07fc00304d202246ea80ff0531042e33e89d1131a349a084c80913f103fe3468587029d03f60a88a4c81d727e440489b10fe10306001867d04d21a4434781dd0112374421080c113e903a600189f9000e19f413486910d1e077451989b1101227440bf844b13ea186404480c10842126c5e388d7085e2bdc0018be513ea18fc1348c03053201f403782bd119608c444684eb04c1030625f89b70069001e0018a33071227e44d88809014627445d285db0c220eac46c88d71ba6126c6ef89471bf22bdc2128419086e110c22588ed0e02160c4fa872d097e2d2c61d8067073601b44e2855d08420a6408e80990b0e100c00380c506b5016e154805b11ae2bdc4764091830a02ac5184077842a2a4202cc0ab005a09a403d8c110d1901364fc804d0b2e165404889f10d0e21a2026c003009a27bc05180c1012227c434389b513a206241348059012227c46da405982a210945748319115601b44e289d1101209a402c80eb0fe61d644fa807700f634e2026c09113e21a1c392804d136a274400183191b6a0624134842502a222ac574806d049e080c03a8394818302444f88687136a03044f78a2d116a1c9416d40c193e6000c1b580391b3609a40be80a316f606f452d40918006229404881d703b227e406080030312054452689f5012227e44e881dd0fe6201c2cb8868818327cc3f1823100721c8205fc9f9035a1e1c45884a908d6201c2cb868f154902460a88003031202fc0608a4d01210306001826902fa02240a88425037a06bc441802d007d02fe001818917c902461af89f480e70c144fc40038056001421689f9101205bc46689b1098a27440a58e190a32238c3b5800302fa21f2001c9f903fe002c001802b000a0d7c4fa80bf012236d44f881610c2207744fc89b1101223344e885dd09360d8c21685630a561574104807311960a4c01880290016000c4f789ed116a00144f984790f6a155421982f9032a27d41d240bf800a36d44f8835f13ea002c30881dd13f2)))) (q (q (ReplayFast.packedGroup 6 0x4d605c89f50ab6241c05c89f5077e35240cc81810692096c0c4893b02e204d40b880b913ea0efc6a481990302062449d85750ab60d243d98537118a1dac425884f03d2062430e8b9d0a3e08120f4c38b03d20e4427d83bb12c904d609a85030e522d8464d837b11f22a0c53e8a390b92173c2bb413582e202e44fa83bf1a9206640c0800b069a028c1a4825b031224ec6f9857505021dac1b2850f051604d40c4893b0e46189c67d8df1061608cc1c54135879e03ac2328b9d093e1f7409a43cf80d6324c0c48b9b16b61a2464f80b913ea1adc1ed819b1bc60d246b486971a5e346424587f519ce3654305882b06020cbc5fd8b391afe25da1e6c1890e4620c21dfc0b9039a27d2190cc6900d6324c19043bd817227d42ad83ab120d0eee37483e086ab062432a86e70cb10cc60c48723066908ae5cd81891836302c67440b993ee08ac00583bb01721a346ea826393ee109400986df1a1108ae1a4822b12c227ba115c3bb0016028c1a483671276258456b833113de2f842808bbb06a902e605c8349034e0cc205cc9f700160eec05c80a3045606140bf8ac484570ef400589f70172028c2128349034e24ec11581ff04c627dc212840e84c70e7c13143bd801602e40518dc106910eee00189f68503000c6d1422b8ed60fec49d82db02e20a04311839f04550ede211873e876727c46348b10819b26740668ce8875b16845bf438f8e460e3a19ac627191d0b664ce8c3917090aae5e58bdb192600645fa4297909e26ac420417782ee2f920a2c269028a2bea101c239040509b66058302831f060c60a40f38c3a246460788a881d300141af409f8c16027a061c06d0531027e41583e70601015e4fb89f3044227d41b182b3027a05bc0798057000a0404136863d0b2227cc1b1809f0116063c06180e884db0f0c58f815905560b6414b8292813f0d240eb872903de09b40a283350472027a02bc9f3044227d40b78013056604f407982270c7a1ca42c881ef04da0eb40518db30b5a0d2403d89f306c6015c58543ad93e6004c136834900f60d8c02b856e83d30d240f48374866f2cbc45d8336874b109c4fa434d8ab6114a1a0c34d06810c061a68300870722346e440b9870602e204fc3490a8d01fe04f807e81970d2406589f887473794002405580aa27b21c9c4c9069103b607689ec85db248c4fb42558e4e095216ec2dd13ed030e06189f6844f01ac17640b38166089a1c5cb250691024e12e8092870301ac71e4225844a27e21bec25d165907e60fc800486f701ac38689f886eb1fe41a4436980d633ca1b2cc5106910d76035849313f10d6e1a4870713f10d0e350834883c301ac3a040b583c202d219ec45707610b9e2f58348847701ac11d4015801600544fc40b98172002a0e1c1c3077d01364f9804d089108c64f98399075d088627f893b0c7a1ca4110813d01e627dc02283fb165e1dac0118531006a1e24173402389fe2cbc3b588bb004613fc45d876b046221dc022423193e624ec23340238e5218f449d83e104421f340ed833c803f008c00f839482431adc6bf85bb12ee2ce457e8301072612dc1978d8b024a32441e489eb068a34bc66e8c1a81f71754410884081f3360c1ae800506720c244fa80c501f2017c5f0823113ee377c2128003127a118c468824d0e462d2407d8be116920664391825506b60ce418489f500be186c5ca822106161414331822d0cc208cc19f82c3166e11c453b861500fa22b43aa81210b4e0d0a07dc0fb09f6194c1b28dba81f70a8c14d875101f50d964d787230332195c110839086bb0c244fa835e86b727bc5f082e480bf02bc02f80050146256a02fc05f06120d7c4fa405f80be0d6c0158005033e228a1adc0a3015e256a113cc1b0c6e089a1a6c4b707250d2e45e887b06a501ae035800a869302e40054149829227e209ac13513f1006e00d89f8823b04744fc410b821627e207dc0fb13f103ce07989f881d703ac4fc40e981d227e212ac25513f101ce03989f8868f1fdc4fc433d940e27e2060c0c113f102de05b89f8817f02fc4fc4083810627e219cc9b513f10cde21589f8821f043c4fc4329865227e2199c33713f1029e05389f882eb05d44fc432d870227e2131c26313f1026e04d89f8862f32944fc4311894e27e2187c83d13f1045608a89f8860f23dc4fc41ad835a27e2182cc6113f10bce68e89f885e32de44fc42db8f7227e216bc40513f10b564f089f885a310ec4fc42cd8bbe27e2165ce2b13f10afe1c589f8855338744fc42a586fa27e2151c2f313f10a7e56f89f882df05bc4fc428f9b6e27e2140cb7d13f109ce1ae89f884d71fdc4fc42619a5227e212fc7f713f1096e55189f8849f0eb44fc424d987627e2124c7f713f1091e5b289f8846b2f044fc4229889a27e210ecb3313f1086622a89f8842b2a644fc421194ea27e2106c62f13f1082628989f8840f136c4fc4205895a27e20ffc47313f107f623a89f883df11fc4fc41eb91ae27e20e9c96313f1073e4c089f8839b1fdc4fc41cb902227e20e0c98713f106f634889f8833723344fc4199939227e20c0c9cd13f105e655089f882e323644fc415d8d1e27e20a9c8bb0ad211920a7cc910249052e4fc8691100a349a01ac03513e6108c63d836b017209a4480839900de0764601414993e61ca44fb868713e219f40ee87f71362) (q (ReplayFast.packedGroup 6 0xc041978bfb167235fc4bb404d87f62cbc5e383ab081d00de00d804506be05444fb82690406036200dc037003601144fb83a9078208dc0378b92806f0d7c4fb842502a20114134893b006e27dc2128b2f07f62f1c1d5840e806f08dc10183c7078a01bc1d586df073e093c048802d18e6013c0d7401b93ee109458d400992762cbc1fd8b4b06be01144fb8c0b04d205442128237138a01b410183c700de0e540d58399183618fc0c188cb13e634640048c9300020314001801b06be378c4fb8281165e0fec5a58c5306060294022826902a2080c0e48e3118ee327c5268d690d6e062c45380cd034238bc139860b0b7602bc286850502e6140c05f89ef1736160451b8b85068a354c19e8143072e344463484bf07120434031401b8b1a08c2004cb2f07f62d2c022835f046e01bc4fb842502a20f1c1cc8d1904d2080c03681c918160c0c1ca8c1b1c62314c05281ab0306324c0c58c77193e229c4f980030d2e232c0628001149a35a44e282811276378c35b8247076609cc30580090f1202fc01e850b10e623b433b8a19010e1cb44f782310146141408b80d1024100261af89f7084a2cbc1fd8b4b02a20f1c022823700de09a4101806d0356232c0628001073227cc1ca89c50012006c3e085010f7a00f402688ec80371f644fb80030ed624ec11887290a6217ca004cb2f07f62d2c022835f046e01bc4fb842502a20f1c1cc89f3127636ac00d803704b62cbc1fd8b4b06be01144fb8501017e00f466980f71c1e0eac004863f0181002601b825b0a0200f405f83fb01ee0eac5978cd306be383c28280451b5627bc051876b127627dc65c805105fa046c00482bd00da0a62004cdab006e140405f825b007a142c27d89ef0ed624ec59783fb001229543e480fa803727bc5dd8bb91352028c00d89ef04d205442128a3302ee08dc4e2806d078e042403782990526026406281a301b61b1a118c9ef01462eec1ab802701b6111c14c40f5965e0fec5a5835f008a27dc31f88db148a04ac15b8cd302961b7c50b81510936080c06c40c181b2019603a8236806f0114597876b13e600dc0328155027a0b5c01f881d018203d459787c905e503d60a9849e818327cc0a98bb880cb011401b8dab13de27dc59783fb169627cc211836b1276030402289f70a02019415b823081832ee44d488bd116231ec2bc82ff018100de4fb8045006e01144fb82d7055a0eba01bc0370a02019415b8230806f27dc0228b2f07f62d2c4f9816708460dac3b5893b04ca0be43df82d3151603d41508065007a0adc6698e0f006e0a4a132c04513e624ec3b581530f9500de132803685ff028c4f9836b046201bc034416782a2059a060c9f119a6236c06040fb84b62cbc1fd8d0d0ed6011449d8bed135202fc01e8505029628bc04380fa837f176c0a5815d0dba23fc3d3873a809b24ec3b5872d1a1a01144f780a30e4627c4028871f165e0fec19d89f70f96127c282850105fa046c0df82f3057a213c425829905fe013405f8af50382052a026c9f306d60132170cde31b16365c1a78300851727c419c845f02660cda13cc6b7183909ce2dd8d94846f05441348b6915c1080e03a820282232bbc7018a3d11e204640338459022108ce1c4891f13dd02360468d20845727bc2ac87230b2213f42d582e100be313a0f4c6b71b29079e60d834504f22fca0f2c38f13e1053e6b4814e831b27d40fc89f682db05f406c4135961a0012026c4230099043e281872907c100560358c930916005468c40b993ee02e44f78961069102e605c89f5165e002c08781350006028c4b888bd085a18e431f855b017227d40c4834912763524179890714d606040cc822b1096213c479894d04662e7453b8537155e1e643cd8777046d05360358c9303120532097c55b13ea062460d834919d226745cd8b8518d60d6c3a58380823f05b40b2855b06721c8c2ab8376821f346409a80b913ea15d41408d6900d6324c1a48697001634bc49d8d490302066405181e9023e07941ed812f091627ac3fa8c9103ce05a40b6810f084a0e7c35b835f1bc608cc3d988d106ea212c42783cd1afe1a240c682e88467156c05c89f5120e23cc1af839f084a06242ba81e91a9206640c0893b069208cc29b83751096213c4688ddf173a0f5c57a88bd13ea0d241c18235055a2902119c55b017227d448383fb0692096c0c4893b11b625345ce850117da24d457387db067e09ca0f3c0b9026a079c4fa857503d20d242ad800b046602e409a89f504563522119cb370a6e241c0b8894d0f662fb2115c199030224ec2ad890707ee0e4447e84fb06a9079e4fa857506920d9420e41e58312306c7188c0b0605047e4fa8349001630b461789a3009219a459b853d11c2107408f886a825f02e44fa857506ca02e44fa8575026a07a40058a37045602e40058a37025e01ac0058a371926062460d81e703ca04d41cf842511a107960f28961069107965cd82330e460bdc6058ce8825f27d409c814100d60d2412d855b1926062460d8ac303ca2e6c5c28c0b025d08ae05c89f50aea01ac649818905161ed40b8822b17e20bda145c349017227d412d818911b624ec3d98cab052a33ec5c2850106421ca451c423380d6156c649818918361c246058711088907a648188fb098904d605c89f5077a0efc6a481350dce1bdc37184250651) (ReplayFast.packedGroup 6 0x20c02985b70b3e07ba041c0050b4616e4384407193e21c8c22f83390d66155c0f24061800a01544f889f700e20e7c0a88269084a0ce404189f10e460ce422f862703e2084449d805513ee01c41cf806102a2109431f823f11d6274c185899303320604280829b0482334c0d583f30a2211b42208b2f13e9020e60a86d913e60f5c0d389c5148211b424d82ad13ea22841358305129a2f1a038c06100aa27c44fb872308be0ce4313893b042207c4038863f047e274c18589930332060414d824112760a7c10481d3088101c6002826900aa30544f981a7062d0186002815100aa27c44fb84250f1605f419680c901aa331410681c5036206d40438071022d015602a8061000a306c4f889f702fa1e2c212815110ee0cb466289f3041a07140d881b5010e01c451788bd14d60c5a038c93b13e2189c3918503040e01c2030c0550ede306a02ac00500aa02bc051895b13e101560028c9318160c0c5c28373138237bc64f8c6703860e844ce8083019a087c0148da313e2117c19c805506ce0dac4fa8d691a3216ec030876f049228246f18d7f0d6e247c17480bf07910186002805506ce27d46b4836b01b20154002836713ea27c422f8339141200141b381cd13e90156014835100aa27c45f08061092a031a030c00513ee27c407c842511962e4c1d4840e80ab27dc04180ef00aa001404189f713e203e45f0806113e2117c19c849b092e35ec6b480e901b22d745de40619bf201845c9405593ea1a3402a830d0dbd03be014835081d300a44f8845f04660d4a06ccde30052368c6498c0b06062e141b989c11bde327c63381c30742267404180cd043e34642dd81e90c1627cc4f883391a5e1a5c4f58c9103ea2ce4170893b10ae15ac3b580d9165e14c46bb84f9051503661a289e9017d01560028151084a09a41b3807b092e11b402a80ef1a7201b45658298819b314c60583731926071c4f483d2817f00146298b8513de28dc5cd8a150251020e4fb8005017200a44f8845f067202fc4fa8367010603640518389146636e419986ad17c20c3403c85db0dbe126c21280cd063a082a06cc9a113dd02fe4f880bf000a02e44f8833901460364199826b1695036600280b90712028c2ba89f103121c8c1a4845f067207341c187390756377c49e8463055a18d431381eb02e208d40f188db052a1a4c0898368817f27bc12f85750312117c19c873919760eac6ef893d1512253205ec1eb19f5005e092835f05c100460028011002e2b1202ec9f102ea27c4085895a80af27c4392845f067222ec09985590d8a029a023c15115e100b60c180d880571b344f94029800627da007cb9b16b50036002800d001e00445c9400b804200741538192800b27dc001804513ea002c4f7800500560d8c51a4005808a27d4016810106120c3400289f70056232c0148046805b01144fa830d000a00ac00589ef02f60b3a002c00503360fec3b58909005a05e402b88e70cf5015e0158057001627bc07489f506c628d202bc76b000a00b40de893b03360fec192816f1c260b42016c76b000a0fec01580e913ea0d8c00589ef0336184401684c517c228d2018c3870656104c0fa4029801627bc4fb8029005500b6002819b07f6239c484400b87f6001449d800b0336093c16d802d07f6001449d80f313da002c154859b02b201740cd83a3049e1dac4828503016e1ca42be863d034e13a402b81ef0c8e33343f4851a805b07fc47384c4801701144fa89ed006227c4015800b017a00b415981a700ae0dfc167402d8e5227b42be800b0bc614542aa80bd006227c44fb816100ba24ec28188bb0ed601144fa802b029202f41fd8005127603cc02289f513ee10743f781db032a00b405f829511b6353a0a4c7cd087a0524015827d0f69052614a80bf0053061401440bf80020dfc149400b87f6001449d80f313da01743b5819b11120a6c4888623017e040400587bb083a094416b80570621002e4fb80bf020210f4015842d001618fc208400b817e24ec3b58bd9029204041fd8005033627b402e88891222188c02289f513ee0c4400581ad1629002e0ac8729127602fc281865713da15f40f7876b07f600140cd805d111224443118bd9020203cc14d802b13ee10b405b8045006227c40ff84c5070a0c4400082430eea21545c6866f0016232c023802d0dad05263c48056801700ac4fa83630936002c0028495033902fe4fb843f02fa00ac216841080470fec011883f0aaa02fc0a48d4483cf1fdc4fc41bb851a27e20dcc1bb13f106be0dc89f883571c4c4fc41a384ce27e20d0c8c913f1061e26789f882ef25444fc415993ee0b74015842301d205645648bee8063156445d803101d227d43b5840b02ee00ac1b18a3512b505de01580af062900c619282e4805b00b4018802a82e727d46b485bb04f1053e0a789f4829b35044f6414793de28dc5cd8c0b030d04a6094816b03cd04a65c28b9b18360d140938ba68207302c081412195de157208dcc69029904261818e3119260ecc16c83d281b702bc68340cd884a367c0a381288183302c1818c1b19de38c45ad8b211709018e1fd8045120e2f1c11b40599bf2355a020c04500de27dc1d483a71725007e022806f00ea27dc211876b11260ea41d386df1a561c744f788bb003e1044443804105de0162027cdf31b460abc162860b1056))) (q (q (ReplayFast.packedGroup 6 0x17e00381e904f2027a00bc007002d017600383c913fa316442b835f05c1015e0018005005a306c62989d71c9627d402a8c93193e352c17a89f71816003413481510606161c52e8ba71c620ecc10f8057056e02746bc8be109360fec26282211299015e0028a1913ee27d46b48b93028a346435b82730006001400381451a3205846f989f502e60d7c59c8de307722bf45fd832f068101560148003000a27dc1cd81d503ce0d841fd818307fa08ec0068dd304ea2f1c0e88d790dbd00b601683ab003227d44fb805301720154184830d1196251a02ac9f7005a0eac00c803713e9014e00280fd000500de0028029084a1cfc073867905c621e4131402d800a00a400c89f513ee0ce401684c517c2039c01b80b900261b7c20c8e0d04a60cc201bc003000a00644fa807b092e08da016c02d0032000c0028029093627d41b3845f06722f4c05c803313de156472386990d36190c01b805702ee08ac11481f2806f117c2688b28806700a400280a31b720ccc2fe40198066189c0168c9306be378c029893d165e00dc002835f00a624f4019862713ee0ce421e801907560e9c1d48c8f030e0adc5c940198052000c002835f00a627dc21e843708862cbc49e80330c4e0ce420c82c71326196c19a850503d605c400c89ef01460e245ee84c306c2043408a836d06de033c06b805d0aea0e4c05e811e806f02e403980550332017c00189f70c7e1094026803680bf0b1c4c9865b0a02000c0038029000a02e462989d70daa2e6c5ad8c77193e025c35b8d7f13ee09a40a88a4d1ad2017c0028c1b0daa2e6c6058ce916b6314c12a8339012a0f4c5c28c2d11c230e433484410a2206aa02fcc7d05d22ffc0758af302ad0176069800280a700cc31389f706722cbc49d8429076e27cc12d805d13ee00cc49d8055033209543b58b2f06720adc2ab830f052e2104456884d00a620c202eccfb027605c416d81ab178e0fcc4e24055800627dc313893b08522cbc22f8e0f0011014e00284250c7e30cc52286de806727dc01983ab073e1dac04d403393ee1094441402f800600140c4806502d900b6001800503aa27dc015802d0c7e224437d863b0df218f4109802f000a000c22f81d504ba01ac10a81f70aa60222017c9f500f6125c0f0402d800600144fb802b114a26b2015c00316ea27ba00cc3391332156462481fd045a2e1a003c0291b45000e02989f100060b944f74003800a00ac4fb802f0006360c1414003800a001c4f989f10c4e1dac49d802b13ee000c0508053067200644fa818d0e46022c6e0819b035e337a003c00513ee001c016802a805f001401589f703222912016c1830125000e00189f6800f001c4fb402581f20ac2003c00700560076002825d031d001e002801d0056001c6c18282800f001c00cc0050056014c035825d13e20ce41658723005a00ac1658b3d005601ac0fc8d69030631340128de30d6e35fc6298c1b07ba34644eb801918160c0c7188def0fd6319c4b389f10e460b2c1408627123e2e6c674831b114e3574305802f005627c40c18723059635946e984e30df6335a017cd2f127600bc3368c8d055500be1408d1902e62ce44f5828113e61a5c0a782e0805b01e42ed85c309360eac0a8802d108a0842012c00500661d8200ec005005606445224007800e00ac02989f114fe0632003c01d004a001401789f713ea00ac050825d13e200a437e81ad1146001c0c1802a800f095c0038005076a0ae401580a104ba095c142827713e21c8c035807b04de2b8c3a1848f0c520a1c10c8cab01d9001e002802b0142004403d832700aa001c0484055800a01ec1e1829312aa041c05a402f831a00aa012c005005627d403d89f704ba0094017800313ed00be1b3807f0af1009600289f5005626fc0ef8024803b001401589f513ee09744f98055045e02ec55b802f003a008423e402f800a00ac4f989f506f201ec1ef837d005e089a02ac00313ed014e029834713e9014e002802b17c20c9451d402b8056014c4f9878913e2018402a805f00ba001406d89f080bf058c4fa405d800a27c4014805d06ce015c03d87230056014c4f987890f0a2abc13489f700aa117c1a8805f17c20ae40388cab071a08642ab8b07061e088c1d680a70b62169c3e181ef0c82146a02fc00506ce0d4c562807f19b5014e00289f100c227dc014845f06720514029800513e200a402e836b00ae01844fb842d028a00e402a833902fa0bec13e8e370dae24f405881b30552221c1e88ce313ea05e459e405380be014c0ad813d00020cb4047891b033e2ea44fa405f800a27c4014805d06d6015c03089f7085a0514015805508be1c8c02988db0346020c31c818500be2f841e181a10b3a16cc384405f800a00a41b5808114da02bc10d826080bb01844f8845f067201e402a802b048a072c6604057917a0d2c02f8358805700144f8805500c200ac4fb814500ae01744f74057800a27dc216802906d61c8c22f80a311460d4431c8be10c7e06140418ac513ea06840b1859d0b6227ea029c00513e2018402a82b70272015c051802902c6228c4fa8011033d00ae00289f100c2015422f89f30372069c02981550b0209540e58b0700e20a442da85b10055014e4f98061035a014a02bc0550282015c4f74053800a27c439189f300c2015422f83391956236c31082bf03e2) (ReplayFast.packedGroup 6 0x213400f8c1b13ae392c605801d02ae0c0c6498c411c62327c08783b3012e2e6c2ec8ce900860ba2015c9f31a321a5c4b0825b13de2e6c0158e4f192602942458e4b0fea327c67382e917fe0ecc5ad878b027e360c54f89730239007e5978179003e0bec03140358e460a8c01640258e460a8c016401b8006004400d40198ab2087200ac50d0005004e6298011800202e2006cd2f0003000c00289f70022014c4fa800d00260e9c36f85871af200040194013802a004c01280018022014c4fa80010ede0062012c0030022014c4fa8015002605e40044019965e05e40de849b044200fa00ac0050022014c4fa80ad00a9004e00180050ede27dc008805313ea00346b48c1b18a6275c0a88269084a302c0008c9304be004c3b78e0d0832004402989f504be0004707819907f62f1c00c800103d605c41884013846e080c037873f112e232c00a83fb06be2e646f1806d008e0dc467481c9018a062c63b83d3189e327c10f89df14320182008c02513ea00d4014800506ce27dc1a980130022232c131809105d6103201ac005004a27d44fb80a901561b7c6fc83c3006d00962ad876f13ee10940008729004a0eac0f58171006a000431e83d8806b0d7420b801907b100962ad89068033386c0124015803227dc01a801506be27d200ac0050052000c5198db9061a0c245f08587002900d600280a3066600641af89f4803300a4002801901460e2426140198006001401a800107f600644fa8b2f13ee28cc5ba8057167e01640f5817101ea2d8433b8221007901660018005165e0fec5198057178e002202bc0050756080467586de806b27d44fb8179006a00cc20c403593ea05e44fb8033000a00a44fa89f717ba0db447280a3071206ec0bc80010e520fec00c8b2f006a0014014801918a627d44728c1b07ba065c68c80a300aa324c24589d700021ca46b48de313ee01640b28169134608f4266802d09fa392c6058057129a327c6ef8109114e018202cc005005200040b889f5032e27cc1fd8b2f1be900d6262803510a21094031807d059900d600289f50146000402b8425018a0932019c00507520e9c1d58b2f172601bc0314025816e1ca41fd8b2f09fa0f841c884f311ea23e42f3401993ea2cbc000818900d6156c63585750e520fec6a480b7003235ec0cc863d0b2213f4384823d07c20e441a14019929a241a00ac00500ee355a000c0150ab600041d589ef07f6241c01989f4802b000c014800513ee00041d483a7075627bc4b58be11466355c2c38d7907f62f1a000c029000a27bc051800113ea0e242614001800a00045c289f7028e00ac64989ef146e2e6c00a8029000600144f789f714660e2405183331b721ab41358323063e075c5a28748802b35a400a80b302361c8c00c816902be05ac12c4015802a27dc0158c9300022e146778b9b1c9e27046298c77193e062c10f835f1bc600a4002800313ee10941cd89ef0712028c25f873f10860d840cb84431be6346455d812300b100560148005000600045c289f7028e00ac6498b9b1c9e33bc4e087c513de0e2405183490ab600542ba80251bc6109403283331086105c0cb8419039a0e0c6f98d19120e0d9408883a5056a327c01a40658aea156c1358d26806b087c03840258ab62cf2000c9f7000a00a44f783890146130c4f78025000600a400285850b0227d40518035000205741528bdd01be0192000c003000a10944fa81510b3a16142c0838d05e2000424d8575046e288c03780dd08ed01964a6806380c6000a012c003004a1cb44f7827f00ce09ec1448029000a000c4fa8b2f006a2284212815101462f741b080e301be03945bb81a50c7e01940f787110e1e1c54138849b143a1d6c2b082c1026e0cfc15681811441019e014800513de028c1c484c3000627bc012827f0e5a27d45a18b2f00ce1d5c4508307060a01940d688da80ef083c00240738bb2017a033c029000a27bc0cb89f280cb00142d9859d03dd0166209805e804b27dc0018005004a0d24032849713ea228429f8d69091a126c0c48b9b16b60f6c00a855b13de2dd464984250736028c03384bf147a393c1c48b2f00ee0c4c58988c5074a378c427884b120e349c1d581990302105c39f841905da302c22183cd025e33545f382f710e2021410f806100b10196014800513de0e240518079000a27bc1c48a33004a019400283491142156c4f7838901462cbc03b80730756241a03cc4c313e901de01480ca80e7000c002815104d227bc1c480a300da011c0908b0f144a27e2032c003005200141a489ef014607640eb81fb0dbe1ab44fa88a105ce0b540234025800600a400289ef146610940a880a300ce0e2425f805313ea01940ee81d90b0e1b7c597835f00e60094707829903762f740628b7701320f2a039c003000a00a411b804701be163a032c003000a014c4fa89ef14660e2401a806500e60014001842502a20ea40bf87430256035403b80e080e70d7c039800500a627d44f783fb165e00945e38d5703d605c415b8caa80e735e40964025800600144f78b751926314c5cd8e4f014a014c4fa810318ee327c0c58d69097e028c033842502a228f41d38025053a0ecc10f835f1bc604141f78cbf1be63464038c5bb00bd01960018005005227bc13484bf1806037c5ee4061800a10f46f9805f0b76346416f82a1197d)) (q (ReplayFast.packedGroup 5 0x140403e853b0ca603c414780bf11fa28f42e5804e803b383c0198008802f00246bc83a707522e4a005c00300562cbc22f824b1c1e0eac0044007801a001c000802b00262cbc01b8d69002a008c60d89d7001e030463b8de31926025c64f85d903d2182c3b583fb0032286400e800b000e00ac5d3802d004207d459c8016804300040098b9b19260ec42ff8c0b19d1002e00680070056000400980110006001428289ef0146324c64f85d907ba007c6f1872d0e46192417e8c2f005e09e46f98b39002e2ffc1d8836b001617fc03480d1029900760008013000e0034015800f1bc600dc6b48c930046275c0608097002a31dc64f85d903d2182c00e80210002000c0158a97003e24ec3b58b2f04b60094001802b000a096c54b801f12760fec322842900120544309831903521b94273803c804b231c32c841d0c461f443c487b3007a009470783ab001100864f98d1b179227ac64881f51672005a00ec00d0026001c00080030056008c00f893b0ed6378c01b8d691926275c00780c1012e005463b8c9f0bb207a43058b2f003a096c07a844f14721e243d9803d004a383c1d58008803b001c006802b13e6346c5e489eb192207d459c801680330004002802b12760fec3b5800f165e22ec28189610a621f344f98a1b06d600e43fe400f80260044003800500020034015802313ae007c00a80371ad2324c35b8de30576003c08c813113de2e641ff88bb16b631a400e8a4b012e327c2be85d9170a07a4093860b192e0ec40188b39028615ac49d896102ce346c5ca805c801f004c00680070056000401b8d69002a324c011803510a6003c64f85d904f22ce46f18d7f0d6e0f7410b82c90c162cbc3b583fb09e6000401580050022000c4f780a307f601d4010801f165e005c5ff836b00d1003e00989d71c9631dc00c800e806b0014001802b047200d44c4808713de22ec63640359a860012017c001001a00ac64f821700e5008e0018011000a00ac212817d009a00bc0208236803300ac45d8018802b00d45cd876b000200ac00a8022806b004c001802b0002001400880371ad2324c5978de31c9e02943e2826902a2010c01a802a808700741d98c9f042e2d6c0be8135003e010c6f9876b07f6016c51e802300be27bc6738a9f14b6015c0db8a6080871e2c5ad40378022014a015c01100a627d2012c3fb01ed007e008801500a627d200ac01502f22cf200ec0131c9609b40524015802a004400680070002004c001800500a635a435b8d7f1bc6009463487ad00560044002800d000e004c00083fb0ed6014c6b4815104d21adc5978d7f1bc600940c0819901fe054c17989950092) (ReplayFast.packedGroup 4 0xac1af8001005627dc0c1801b141500064fb800500060004015801f006e2cbc3b583fb003227bc051800710a2002c3968009037a0574372800d09362cdc03e81ed0a7621246af89f30f6624ec3b58d0d008a27bc0518051117a2cbc1fd833b017227dc12d850f01f61ef4007861d13ee0d7c49d8225057a096c45e8d0d008a1ef400887dd0c3a096c1fd833b0ed624ec38f8a9700261c7c59783fb109e0cfc30a81c1037d004e0098b2f07f6070444f81be802711c40e78925058608143c58ae6802309a40a8801102a20fec022893b13ee126c18c814b02ba236c47f839d0351004601380c2801f2fa41fb800f165e011405c849b0382073c238801102ba06f447f87a50f460544526876d046d004638f850b11b62dd437f400f8bb6052c0ae88ff00761e8c1348151149a372a006c00903ba002c396800700320fec3b58005002200ac4288b2f1af200341d388cb00350036008800513de028c1348151138a01b40468995108222f402540098056000c00f83fb165e383c36983ab0011002e001802b003e2cbc00e800300560044002801f03ba005c009800d002200140158001005206f46058023003e001c0058c6904d2214400c89ef014624ec1fd80151926275c00780c118ee327c6818097006e1adc5978de309362f1c01f8b370c7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000808000080090000000000004040020084004000020200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000808000080090000000000004040020084004000020200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000808000080090000000000004040020084004000020200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 74, 86, 91, 101, 114, 122, 172, 175, 187, 207, 215, 231, 234] 0x48000808000080090000000000004040020084004000020200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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

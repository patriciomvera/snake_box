import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14ce92522)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c69857)) (.fork (leaf 0x18622c41803) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x14f8ee)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c437831) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15e6b5294)) (leaf 0x1722dc54839)) (.fork (leaf 0x1b617c2d84b) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f636c6985b)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3346288d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10c145) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844e899) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x15687c)) (leaf 0x1161bf)) (.fork (leaf 0x1c61cc35863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b22844c889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39857) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2b45282d) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 44 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1488e0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b849) (leaf 0x6a054))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23646a899)) (.fork (leaf 0x15626c45883) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21c434865) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1528f4)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233464851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762b45582b) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1656c3298)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1ba1742d84d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a224447889) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x63e)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d239c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea35469895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c456831) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(finish h)⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150e9a28c)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ae15c23817) (leaf 0x7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19226444809) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d234464889)) (.fork (leaf 0xd219c32849) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x173ee02a0)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61cc31853) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x161ebc296)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1da1b435865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c4778e9)) (.fork (leaf 0x15629451883) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x18ff1862e)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xca18c22825) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c71867)) (.fork (leaf 0x1b62744d893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 55 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 63 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15a6ad292)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe1742d84b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2344580d) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac3184b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1548f8)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619431843) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13225c4a889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d432835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b45582d) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1696cb29a)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x10815d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c237c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1ce38c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2022043e879) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762d459833) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1468dc)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ae17c2b847) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x13224444809) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1be2844f897) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x150870)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1be17c2d81f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x116a2b)) (.fork (leaf 0x1aa2744a893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61d439853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14b866)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b616c2581b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1181ed)) (.fork (leaf 0x14227448821) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x15787e)) (leaf 0x2023045e8b9)) (.fork (leaf 0xd219431845) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc2b837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x157ea8290)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21642b849) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2444688b) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d21a432849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1538f6)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da39471865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x14d8ea)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de39c71867)) (.fork (leaf 0x1422744d895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235462895)) (.fork (leaf 0x1021f42e83d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x110a1f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 47 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x15369f28e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x5702e))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646b899)) (.fork (leaf 0x15623445883) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21a433829) (leaf 0xb6565234))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4781f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x176ee65ca)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842e851) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234467891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14c868)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xc21742d84d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11718f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43282d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1662ac51883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2b9)) (leaf 0x1c632c61883)) (.fork (leaf 0xda1a432845) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1762744d81b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ba354698c5)) (.fork (leaf 0x106a0b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822c456891) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 46 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(start h 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14a8e4)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b61742d853) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f891) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1558fa)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da39452865)) (.fork (leaf 0x1422644a889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2c45688d) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16bed029c)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xc217c2b81f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6789f)) (.fork (leaf 0x13625c49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c6788f)) (.fork (leaf 0xde19c2782f) (leaf 0xce595242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a5) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce31c53867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x20220438861) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762dc59893) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 53 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14d693524)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xee17c2b847) (leaf 0x2023f478881))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c63857)) (.fork (leaf 0x18624c41803) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4b88f) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x16fed829e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1aa2644a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c428831) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15eeb6294)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b616c2984b) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f636c6585b)) (.fork (leaf 0x13e2444788b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b435865) (leaf 0x11e88c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x10e1ed)) (.fork (leaf 0x1822844e891) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1887092ac)) (leaf 0x2023045f8b9)) (.fork (leaf 0x101163) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0x12689c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 44 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 54 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 61 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x156ea6290)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21842c857) (leaf 0x79072))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a432829) (leaf 0xb956b236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4781f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xce19431843) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0xf21d439835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10f1ab) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x165ec4298)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233c4784f)) (.fork (leaf 0x10616d) (leaf 0x120890))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3646a895)) (.fork (leaf 0x104a07) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x10ea1b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 47 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1478de)) (leaf 0x1722dc53897)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x4e01c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c6a899)) (.fork (leaf 0x11e23445883) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a433865) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23a473869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1518f2)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842f85d) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a815) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722c454889) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1626bd296)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba36c6689d)) (.fork (leaf 0x11018f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x109147) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c629451883) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2b5)) (leaf 0x1c631461883)) (.fork (leaf 0x1ca19431825) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e22c4568a9) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(inc h 50 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(start h 2 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15b6af292)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2984b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2744888d) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a23346288d)) (.fork (leaf 0xd618c2582b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f899) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x181efc2a8)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239452865)) (.fork (leaf 0x1722644b889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d432835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622b45288d) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14e86c)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2d857) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2b452825) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c53867)) (.fork (leaf 0x17a2744681d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043c861) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62d459893) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14fe9828c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xee15c23817) (leaf 0x5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19224444809) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4781f) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x172ede2a0)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744c895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc39863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1616bb296)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e23c4580f) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844e821) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x18bf102ae)) (leaf 0x2023045c8a1)) (.fork (leaf 0xea19431845) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc33857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 45 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 55 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 62 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1498e2)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b21e42c857) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744688b) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da3346588d)) (.fork (leaf 0xde1b435863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1161e9)) (.fork (leaf 0x14227c4e891) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e6f52a6)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619431823) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ca38c62865)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2b45588d) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x168eca29a)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x10315d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de37c678cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a26c4681d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea3746a895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128820))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762d459893) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 52 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1546a128e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x5d03a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623c45883) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e3346584b)) (.fork (leaf 0xf21a433829) (leaf 0x11b806))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d239c64869)) (.fork (leaf 0x13e25c4781f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1776e75cc)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842c821) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762b4558a3) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x164ec2298)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c23746689d)) (.fork (leaf 0x14224447889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be3446788f)) (.fork (leaf 0xda1942682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c62cc51883) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2bd)) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1a432825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b627c4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba35469895)) (.fork (leaf 0x1021e43a869) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e22c456891) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 46 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(start h 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15deb4294)) (leaf 0x1822e45b839)) (.fork (leaf 0x1b61742d84b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x103145) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f821) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1857032aa)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22644a889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc2b837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x16ced229c)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16626c49883) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1a433847) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x12622c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762dc59833) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14d69328a)) (leaf 0x1e62dc59833)) (.fork (leaf 0x1ae15c29817) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be3646b857)) (.fork (leaf 0x14624c41803) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x16f6d729e)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16a2644a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c436851) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15e6b5568)) (leaf 0x1f22e45b899)) (.fork (leaf 0xb614c2581b) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x10f18d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19a3144684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11e80c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1422744c821) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1568fc)) (leaf 0x118a2f)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e635469853)) (.fork (leaf 0xfe1dc39837) (leaf 0x12681c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2f45682d) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 44 7 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 54 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 49 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 61 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1566a5290)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21642b819) (leaf 0x72064))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646a859)) (.fork (leaf 0x1962ac45883) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21a432849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619c32863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e639c718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1656c3584)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfa1742d81d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba3546685d)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x10216d) (leaf 0x120810))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x102a03) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 47 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14785e)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x87))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d236464889)) (.fork (leaf 0xd219c32829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be2844f81f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x151872)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x10aa13) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2d44e895) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d22a452889) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x161ebc576)) (leaf 0x1722d44c839)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10d18f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43584d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x101147) (leaf 0x2023c4778d1)) (.fork (leaf 0x16629451883) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2b3)) (leaf 0x1a631461883)) (.fork (leaf 0x1ca19431845) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822c4568a9) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(prev h 50 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(start h 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x15aeae292)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b617c2e85b) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da344668c5)) (.fork (leaf 0xde1ac3184b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1816fb2a8)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619431823) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3a472865)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d432835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1696cb594)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x10915d) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625449883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0x121892))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce33c648c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2022043c871) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e62d4598a3) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 59 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 52 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f69728c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x20238460881))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be35c4b857)) (.fork (leaf 0x15224444809) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x17e2844f88f) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1508f0)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023846f8d9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc31833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x160eba296)) (leaf 0x1822e45a899)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b435865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844e821) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1578fe)) (leaf 0x2023045e8a1)) (.fork (leaf 0xd219431825) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3a4738e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 45 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 50 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x149862)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21642b819) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23646a859)) (.fork (leaf 0x15a2744688b) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a432829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1101e9)) (.fork (leaf 0x14227c4e899) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17def42a6)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619431843) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea39471865)) (.fork (leaf 0x16e27c4b817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc32835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1686c929a)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x10215d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca19422825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422744d88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ea3646a895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 52 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x153ea028e)) (leaf 0x17e2dc53837)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x5b036))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646b899)) (.fork (leaf 0x13623c45883) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a433849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23a473869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1776e72a2)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842e821) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce39471863)) (.fork (leaf 0x16e2644b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14c8e8)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xc21742d81d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23746a89d)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c62ac51883) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2bb)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b434865) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822c456831) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 46 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(start h 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15d6b3294)) (leaf 0x1822e45b899)) (.fork (leaf 0xba16c2581b) (leaf 0x12222408809))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2744680d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3446688d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f891) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x184f022aa)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe619c31823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644a889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc33857) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x16c6d129c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c2781f) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a625c49883) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c4784f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xced96242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1171a5) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x20220438841) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 49 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14685c)) (leaf 0x1e62ec59893)) (.fork (leaf 0xbe15c23817) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c4b857)) (.fork (leaf 0x18628c41803) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17e2844f897) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1706d929e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1151df)) (.fork (leaf 0x16a2744a893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61d439863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15eeb656a)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1b616c2981b) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2444788b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b43584d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10f1ed)) (.fork (leaf 0x1c22844e891) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x188f0a2ac)) (leaf 0x2023045f8a1)) (.fork (leaf 0x10a163) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2744d893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 45 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 54 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 61 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1576a7290)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf21642b849) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235464859)) (.fork (leaf 0x13a2444688b) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c6584b)) (.fork (leaf 0x1d21e434865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x153876)) (leaf 0x17a2d45689d)) (.fork (leaf 0xce19431823) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e639c71863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1161ab) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x165ec4586)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc21742681d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c658c7)) (.fork (leaf 0xe21bc3582f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xea19422825) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10f1fb)) (.fork (leaf 0x16e2d459893) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 47 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 51 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x152e9e28e)) (leaf 0x17e2dc53897)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x5602c))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623445883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e334658c3)) (.fork (leaf 0xe21a433849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x176ee62a2)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842e859) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22c454889) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1626bd578)) (leaf 0x10e1b9)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11518f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x15629c51883) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2b7)) (leaf 0x1a632c61883)) (.fork (leaf 0xea1b434865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235469895)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x104151) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622b454831) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 46 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 56 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 50 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(start h 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14a864)) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2981b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a23346284d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x15587a)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xd619c31843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14e8ec)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xc217c2d81f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a625449883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63cc71873)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee39c63867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043c841) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762dc598a3) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15069928c)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x85))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15226444809) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433865) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1736df2a0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61dc39833) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1616bb574)) (leaf 0x1722d454839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de39c6786f)) (.fork (leaf 0x14e29451883) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x18c7112ae)) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1d432863) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c718a7)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 55 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(prev h 50 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 62 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x159eac292)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21642b819) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3346584d)) (.fork (leaf 0xde1b43584b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844f89d) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x154878)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c61ac32863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x10d197) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12589a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45588d) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x168eca592)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x10615d) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2744a88d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea35462895)) (.fork (leaf 0x2022043f879) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 48 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 52 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x148860)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x6704e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19623c45883) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a432829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c54869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x152874)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124818))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x164ec2582)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xba16c2681d) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16224447889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2bf)) (leaf 0x1aa334628c3)) (.fork (leaf 0xea1b432845) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c638a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e434839) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b448831) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(start h 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x15deb4566)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b617c2d853) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x105145) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x185703604)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe61ac31823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1722844c889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2b45282d) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x14f86e)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfe17c2d857) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a626c49883) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437869) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be3646b8d3)) (.fork (leaf 0x14622c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(prev h 49 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 60 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd9a1c1ca6118410dee1648c1c837f06fc610437586b20aa2162c2c518390dc660d87fb06df2efc410436d939e07e21b5c7fb184905d60ba8c2286d316646124367982a295436b86f886cb083c3f987670ebd0d8e5cf8b8286c3306c0bc829886bf1e0c0fc41f783ee30621aec00917b62d345dc8bfa86b72604676898486b32a8c55281f886af263c4c481fc86ab2ef461243518dfa30521a6ca1106990d3e1f383e903e906fe0df89f7069b28540fe43478e02305219fc13d027e07ea19ecc8f10190cee4d789b303f10cde1f183e103e90cd62578c228667260c60f41bf984227cc0df89f6866343448704285850a3c9a196c2851e490c9e1428f22864b0a147904323850a3c7a124c2491c750c861248e38863f092471b431d849238d218dc2491c65093e1278e2c862f093c7154311849e38a2187c24f1c4d0c361278e2484af095c707430984ae3832183c2571c150c1612b8e0885fb095c70342fb801637fa17cc27b1b510bde13d8da685eb09ec6d242ef84f6368a169c2591b0d097e12f8d76859f097c6ba426584ca35a2140c2651acd09566ac828104aa352a166c2811a8d0afe60787768567304c32842af98220d42155cb9f0d262032154cbbd11fa2bea153c0a9091a04ba151c9b913861204225429d87ba07d214dc7390e7630c2146c20b0d1626ec340428b9e723cec144c8ff069e307a142cf1b00023c72134ca3508ca1142010c12f004204d212ecd7f1b02096e34a8c2084af380c1078e04849f388471181879832061c3c28c1a849738446388e12837306e460c42499c5e085471840e78db2039c60e41279bde37b46e18c691b8904960928dd88017002c6f48dd9048e002c13c827b1bd2049c6cc8da91b76002c13d82591bd2049c6f58dd11ba6370c6e28db71b4e0a146cb42479b5a319c6d741279bb2363c62b8d9080170a24093827b1b5609e46ce82691b1a097c6be824b0492093c12b825b048e002c86f90dd1a19002e0058d1a848f091c694425b84b634ca12bc2571a81093e1278d50849309246b0424b84ba35ba093c27b04f2096412f82651b7e37046d68daf1b5236646cd8d8f1b1235dc6b4812704aa092c6a48d4b1a8a34e408c8d36824f35640938d52851309ec13c82591baa375c6e18dc5050636ec6d48d9b050b361c6bf8c511b010a0e6e28dc31b5a31846d74281850234d40ff8d368503092c69c427b9b3e084c6d0427984b209a46c5425984f209ec12c82550496356c6ae8d551a92352c6a28d39022234da13dc2651ad509e612f8d7884d309a4132825d1ad909a612f8d7a84cb358c0018d6484bf35c41058d7284bb092412c8d5e8493093c1248d4e849f095c1278d3e84af096c12b8d3084b7096c12e90dd21b6342a12ec00b1a31096e1238d2684b3092412a8d4c8493093c1248d3c849f095c1278d2e84af095c12c90db21b2342212cc00b1a2d095e1238d2484ab09241258d3a8493093c1248d2c849f093c12a90d921ae341a12ac00b1a29093e1238d2284970924695824b049e43548698d02849f002c688424b848e347a124c2490496435c86a8d048497002c68942499a42091e6088d1c801730346874009801232e40054245801232dc005421f801232d40054219801232cc0054217801232ac0054007801232540054005800a31040034215800a30fc0034213800a30f40034003800a30ec0034001800230e4001420f800230dc001420b800230d400141ff800230cc00141fd9826303c61641fb9822303461541f9981e304c61441f5981a304461341ed8016302c00441eb8016302400441e98016300c00441e397d6002a0eecbd10015076e5ac800a83b32d5c00541c996a2002a0e3ca8d0015071648880068387243400341bf9216001a0d9c907000d067648180068337235c001419991a6000a0cbc8cd00150656463800a83271e6400341918f26001a0c7c78d000d06363c5800683171e1c00341898eb6000a0c2c75700050606360800682fb1afc003417b8d7a001a0b9c6bb000d057e35c800682bb1ad4003415b8d66001a0acc6b1000d055e33c800282ab19b400341538cd2001a0a5c663000d051e32e8006825b196c003412b8c3e000a094c61d0005047e30c80028233185c00141118c2a000a087c0070c260012086c0070c22001207ec0070c1e0012076c0070c1a0012070c0070c16001206cc0070c120012069c0030c0e0002067c0030c0a0002060c0030c06000205fc0030c02000205ec0030bfe000205dc0030bfa000205cc0090be2002a05bc5e9001102d62ef80088167177400440b18afe0022057c49b001102b61b4800481370d9c002409986c60012046c361000902261af8004810f0d74002408586b60012041c359000902061ab800480ff0c94000407d863e000203cc19b000901de0cc800480eb065c0024073831e0012038c15f000101be060800480db02fc002406b817a001202dc0bb0009012e05c8004808702dc002403f8166001201dc0b1000900de0578004806b02240004031810a0002016c081000100ae03e8000805301e4002402780ea0012012c0710009008e0378004804301b4002401f80d6001200ec0270001006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x164600289148b1725f460f4589848a17aa08dc11b1829161e37c8c148b0b1bdc60a45838df630522c0c88b183915fe4438c1c8af727e4610457993ea30821aeca7706b90ca600083288aef02ac60986ac8aeb27dc610456f800619ba2b5c21715250d6e1ad8c1e8ad3261c60f456592fe307a2b1c981183d13be2778c228ac3083c0b0449f842e127a2afc20b0115045e08b8c14823b047460a402f83fe00ba27bc4f7184513b62768c228ab313cc61144f189e2308a27ac4f5184501ee001807a8aa7083c3af42938526306a14ac29518350a461488c1a8633001c18c4297852e306a2a3c24517e90ece1d98c1e8a6b2e14612452f97123092296cb811849149e4468c1c8a432e2c612451f970e309228ecb831849146e2cb8c2485970b2c60e451984161a02280c88f18390c1e4448c1c85eb221460e4265801217b2123c01d003e0132066c307019a37dc6f78ded048e03346fb81271bda37bc6fc87331bb237746e482651b5a039c6d74247828a3052066c50105ea376412385190a0203341328dcb1b620bbc266825d059e0a0426d82cd1a86311c6a245198a0230546e28dc9019a0992123cdc31b92091c13240cd9b5a03346d745178442145618082d08a270dfc1c381f48a2330945df87fb090d143e07180df03e9143660a889b0d260d42285cc150c720ef2284cbe10895141e1858061025d141625681f489b7136c6ab42f585ea3782219c4332149140e21990a28a030bd46f1425d84ba360a266c4cd1b2513fe0d481af053913f660d80a906160a3a27dc27318e609da1e3cf8d078e3e3a27ccec3106e3b12275cfdf142e3f82274cec3107a3b12273c02103f5139678082571dfd138e7688ed31d863b1475b8c911d5d13867c689911f1d137e5118c308977208460d43cf8896317c22a43138aea2d3c60f42fb86ae12ec0fe42f781ca0b42169cb97172230c2141c451193e112a13dca13141e30c213ccb871362308212cc573034a150a12bc3131831093e121824103e9092e0d682c6849307fc312407f88263f2a038c07100fe07d2092cc1b0f0220c441241238266315409c40ef9f1a0f3c7c7400b8496137c124824f04be387c12b82f705a6002c12c827904f637fc6f68e011b5a0a0c0918daf1b5a37bc6f68d7f1b0203bc3748c148247361c6cd81251b5a37b40918d8e824b36a46cb8da71b7a37440928de485a70b4c6db82fb024e373217bc2fb024e0bdc6e88de70016380226fc1b11c91092e72e8e5b09be092c72644df84be386c18b8321061306c4723425f8612137c17a8de704be0bdc6e944df9bfa0bd46f08dd91bf637bc6358dec85eb097c6e78dcd0506099612a8db284bf09541698db884ab0bd426f84e104be099426d825489c309746c244df899a365226dcd5300d2355226ccf0d000e3c3a26acf47000a3d22269cf5509a63d541c28f5689a7307c48e8f5689a34054248901288ff308c83a855120ed10ce21990a108fe427a219c4331849133e860824521850be6864800921950bde1698dbd05f2133413c8d9885a70bdc267825d05a5133e2668d9684bb35fc12e8c15012a36020d8ce3d036238fa147c28f18350ade76182b71d8913366c780ab1b21132e6f68def0e921d0c0fe44c99f0e3e6c7ce8f8d1f1e3e046528f76809b305431e8c0d0099131e31586f8898b07f4261c21303f513061a4837f065112ee47289508973297c52c8c30894b20cc41883568933264c24c449d963a2c1224dd0590a42416a24cc99903f9125e4e086890d0112563838350892727c461040a1814207ea245cfdf1fc228ac6104487984a2e0467b8b88853b0f6414e42998532306a241c037007e09c223fc5ad184511ee2cd8c24810b1054042841a837306e43d08c1c88f31cb40fe4473844608940fa446f8dfe30520b5c1a502d608040e9446d844a022a034c069183111ae25f84bd03e9119e4d089ab03f911864f98c2088a70a840fd444d944e28b40fe444784e2313c13a44438a7e328c29c4335866a14e21e1c74b0e9a30c20f9c6890df1020e3ee87d9186101ce60c8c1f078615cc0fb83b303e6020c03981fa86db27441b6443f983a1e7440288868873247c0fc4437a14e175c8544433a13e42845d08c208863307445987fb111510ae44f8886884f210c618442396222c5c618442186ae252a1dac3b5183d104673c8e8e881f3b0c1528ec4881729e4525436f98361e041b744098d3a209a1ffc78307fd101e4fd8c20833706640cd8948858f0b1c60e44058a4e30ba200cc1b177e1e0441088290d46064c1ffcbbf06b20ff657f8ced16050fee29b8cad0a750fd6844821921150fce64582c687e3416482d8b1d163e07f21f7c1fd11ca27ea1f6cc5302650f9e5c28ce317150f967d88fc687af407c10b9020878342ac1e043d587b6112a1e2c82b18350f0e60f857307690e9e1d390b487830e9c85943bf838607144a342c9983a0b2464382c4877b305444f86cb0df50eee418882a87732f745dc88b917f50ede57e8d0116010ec6363868083ef30642b981f6875f416428a905a875325246788946874f42bc10f90b08747201c40281f8873f0d645c0439d9112338c447439b931a2ccc4a54393872630521cccc15113e1b2c37c4397994e11321cac98b131a30c21c9c6f9199a1bda1c8ca6118410e3e60f897f19e225f21c4cc15113e)) (q (ReplayFast.packedGroup 6 0x252c672894c8d7b1a2c28c46bb90661a842cd42cb983a0b1463d82ca8c5318a412446b98326063c2d743ef984206fc1a6869107dd1ade31a872d08dd1ad61a681fd11ca15ea359c1ad0887153c22146b18a9e0962356cc1514c218e460a8693114e161a355c1b70ae614da2dac5b5184519b63368c1a8d3b034406a81f48d330c4c29d4295862615cc2c54293852631d414a4697847e08f431f46958f0216ba343c1cf18de075231dc357107e18ea24acc150d1212541d8468585ea336c2c04683846a08cc31f46818c5a092233fcc1b053e05e414b467d835207d222bc4810196115a33dc2ff05a119e63cf879d03f119de317824887730f7406883b88ceb05940cf85608ce73054347872b06a10eee60d8781077519c60fe835711e615a2337c54d0cc919b634e866b90660f161e28cd90b35193e06b864e8cd307d423981608ccf1a642e5429984b6305214bcc1b052e316414c46658a7232042a0450589561412331c03901aa068c017434b86960ca2330c16d03a5197e61285c90b2a197611f823d03e9196e61285ab0466146a32cc17f0ac1195e2ae81710cab072c63c81cc8ca3080410281fa8c9f0bfc16e81a105a10ee605380910771193617582d708610116022820503a1190e36d85188c83298c610463f87160e340fa463b872a20e41ab46319fde3f4c7da8fbe8c4b40ec8254325a05e402c19246239fca3fda167c2cf1fa918867dd8fd48beb3eec7e745eb9f263ea2145c28b1ef917a67b38f7c89b33d9c7c144d389b2134a2f3cec91dbd17867648ee48bbf131475945dd9d3a3aca272ce9d1d710c6e18d8e8e836306c473544d59ca239aa191c1b11cc90c3e7288e64859f0b3c2f58fbc859f0b3c2f48faa859f0b3c2728f94859f0a2c26a8f7e85170a2c167830f06463cc2145c28b1ed10b3e2ee82cf0bce3bda2eec5db0bc23b822edc5d90bbe3b2a2ecc4c50bba3ad2262c4c50bb63a7a262c31b0bb23a4218dc30d063639ea186c1b1061a399a0d8c2fd0362394a1e9c49115090f461e9899713360f4426243ff818202f41ff45e591861dea2f1c8c30cb115f65448a86899f2fa4595447f97d21952219cbe50ef10c565f28b4480ab0c5402a40538afa014a15dc5e50575013e2f1804e84ab09542fa428184aa377414084cf1be90bf612a82fd08fe377a1fac3f5086517c61fa85f08bdb17b42f8461fa0ae419a30ed05520cd186e82b90648c3341548324617a06a411a30ad0352089184e801832c8c233f747f9460f9fb63fca306cfdd1fe1182e7ed8ff08c133ec47e446079f123e7a302cf8b1f3d180e7c58fa08c030c7c7b942859dd60a122ffceed050917f67608ed48bf73afc76a45f99d823b5a005c00b1d0d17de0058e848beb377417e42558bea09546da45f59b62372a17cd0b905f10c8685b82f8862f42e485e4309a16e42f2066c0cd1cdd0b360668e6c801703340058e7084bf0b3472a40cd8bea0c241908317019a097c70e45f5859a39622f9c2cd1cad0be685d82f8874f42b41d34433a13a10ca2f8d09b0865140e84c85028bdf425c28143f5a0e60fd22f6d07107e9136e83784da89a341b426d44cda0d61332196d01106590c9e807832687af40341eb84d120310f5e1eb90248bd73e9c2f4cf9109cb3dec26ac28b1ec90c7e79b831e863b3cd418e43119e660c42269cf2f061d0a2e19184d309aa3cb41458f3c89ab13547a544d389a63d62142cefd05090c1677d830485df3be417744d99dea0b3a191c5e70646136477984e51e05136626c8f108bcf3b742f0cec70bbf3ac42eece9b0bb73a342ecce770637398c186c1b11c9d0bf66f982808363133c0d8831b061a38546f882fc836306c472044cf9bb611fe6d88dc684bb351412e43319a86097217cc33105f2133c86342f985f2433a198c33108fe133c862447f85f243321fac3f5210e11fc83e43f587ea424226dc4db210a11fc83d44db87ea423a266c4cd210611fc83c44cd87ea4232196c32d09a24072196c3d720510c9e19384d120350c9e1eb9026864b0c942689016864b0f5c811431f863e0c941458f44864b13547a9431f89a63d8218ec31d063e0a2c7a1431f89aa3d4218ec4d31ebd0c46188831d05163d0218ec4d51e9d0c462698f5c861f0c3c188828b1e7d0c4626a8f4c861f134c7ad4285850a0c3c2728f0a861f136478c4305865a0c142728f08860b136478b42ef864e0bbc2728f0685df136478a42cf864a0b3c2728f04859f136478942cd859a0c7c0668e1906210b360d88e4485030a0418e830f060a385a140c1b11c85097617784cd04ba0b3c14082cd09b5173e0248c14895f12bc61145cda0fe0c4c84042798b5616d413c4161841e06d40bf816089bf3f7c7f0848b09bd1276479849c8b97082c34286808b870f7c24082828117082c048808a8913122451784508983000426045bf84160314051808a892f18c448d894e85e3082c24b4245848a0bc42f5446d8416029c04543b9841611b20f9cc150d9e07ca1d8c20b0761002600483b88b771b943f6828c8833107c62a841889e7305437d8cc5068d02266118089013613ca2dcc1cf18da07421f6c3ed026d0e761ce8c1c8187084c061459d8b3a30922cac5951849167e2cf8c248b5f20a460d45ad904a306a2cdc827183516664118c1a800f001c46845978002236a10fc21f17a5) (q (ReplayFast.packedGroup 6 0xf364c883cd183d0c96311832490ab0fe47e54439924210e2429c06b04e11676612851b19521672428cc1d115e225c2c0484f94f229445254527983a0bd46678526909b05143a18c1490970c0409a411b823630521c2c385123a307a025c26f009609d2424cc1b1d5a13e475b8ecc8f3703a431f4765982a37143b246d58c023b9c303830507ca0c743058f6f0be63e1430a8f9b0c323ebc2f68fc3074e3f5c3cd8fed07823ffc2f7832709a21f5436a47ada0c21342264c4c90f59210e020820503ad1e365cf878c88a70a7c229483f81860a8460d483993921a9c28c47699d863b1427488471861138e2a58768896f3b4c2718ead1d6d0d2e25b834a8c5718ac124449b8eba1c9c0fe4405a0b2416c24d840490270b740e7421d86b2204a10dc21b043a30ba41bc0a50abd20d606280c703e9207e29481fb163a207a417cfed20c23ffc828832710571f54820482183522082414c68f03f9209e37386e503f120960978c5b026110ae60e86e700e50ed65e08b8c83ef307433c842a80e702fc05d88251839017e45984ba805330640398c1f1832017c2b983b5005207da14cc89b0d26161a04ac095053120862ab8820904b226433c857e90471fec5df8b8c8007000c21481fa9043011c0e6481f800607f22cbc8fb0b2d20762b98c1e9037059440cc2e704dd01ce0338072803f007c0914817983a095c18587bd0d090e2660a86390711204e5de8b8c901f0bac4074027804e008c0e8480f82ca0092401c0a902611fd6099803b025d1fce60f84e11f2d1fc65308c2088f31cac23c478f8282050c617478b80d6010c13641ab807a06ac0e6439f984a2efc1cf47658f2a0bf22e3c5ab0b8d1d6e36f879f0e03192c33b4215842a07f236ccc21173e1e3a362c7cf0f4e165a2bccc210f1615e22e6cc230b9a1d92198c5cd0e021d6c7ce8faf1f2e1b6212fc3311cc23064726875504be39a473e46138b9a1b122f9c7010c250c963ad8701064913362e684cc87af1c041eb45db866217ca269c6ff09a50c4637f831084bb0cc412e85db1dc90c7637f831c8c031bfc30042cd86620b323f0c33104bd06c612e83310361033619880cc8517097419886ff0515177e198825d0bbd1766198825d0bb10c8e12e833106451f6e12e83310bb63b7a18dc33104ba0c6a186c33104ba0c3217ec33104ba0bf2093c33104ba049a262c33104ba131475c42cf86621bfc12e82ce8bdb17342f643f58b9a0fd22f8c5cd0be1136e2e684da89a3173426846178eb6185a30ac75b0c290c9e3808326865b1c04802832c8faf1d6c81847d58eb640ca3e9c6cf0da607e23e8ca670a8d1f3e4768c208307060c2b04025839a00940e942c7983a15341bb82c70a7203a40758504823b103c768411b823a310c08d47cd91f208e23e5c57919ca15d23e4c9bf138207e232bc04705ce195a1e8cf8d07a23e3a3e3c573037614da3c6ca510f191f1676182b51d890dce1b9837903e91ef63fd8c1a8f7737bc3998dec8f7330743fd8c1d086222cc66d88848f6f09741988e6106351ed65398a4a84b723b412d84608f670254230427781260a8413b47af82e2011c2ae81d68f5b3de460f8f9b1f3a1ea61e38f811ec63daa2ccc59919ba12ea12ac8b30ff209523d3c917123607e22fbc37708be0e5e1cb844e80170cc42fb800b1cbe1d52005c2cd00151d6e81584af20590cc670881751c25097612e875b182a18f419846ff8dfe30823d0ca6918291e6e85f82f88d6b1ad461047998072153c3cbc1710399198610086608f2b37bc0a28dec8eef1ddc58146bb8d76306a031c0630f2700e401747918e5e1cc461846b78d6e30523c7cc2111da1e3634984608f17331420340598066016401745438ada150a3c4c94f12a218f43be81cc8f0f1a8c1d84785983a06dc164c30305911df62a88c228ef700f4017477995060a6c53880830add1dde0d98afa8e6f16dc2d185a08e6b1cdc39a8c308eeb06b43b9c54f0a711dc61c0876f88fa0f3a03bc07703f51bee1ab86fa8db33eb47e28fd70db11dae60d8bbf0d291be637c89508e2b263c38a43c9879207ea2e3c5c70b411da62a28c2e858b307417f82c48ecb414c30f86c50ec3418483183af209241323afc5b30b11084673982111ce91d7676188411d89102660d8357094a1022140c3570ad1095635184ba824f095409382808eb70cc4024825c8eb33dac7c047579ce61f5c73a47559ce6082473a47539fbe10bc7f0475183f61944343c0410d0d1d3e81e904c8e7b02a40974339984223b460683388e770c2419047399d323a82394c5ab0b411c9e76188451d8911367ef844d1fc11c760b884f4831b166c0c684ba82f7101c0bd84608473237c2cb4237846e08e40fa471b845608b40fa4563983e158c67583328e3319242b147158c6e2d0435f43b7831a064c1db47079f6e3efa380d0070c82402237fcf2911da3caa37ec7610aa51b6630886310c263ffc30a83270db11bce41786f28df707f417d88e50df332fc4a74695983620c434a46f783fa0d344788a0c8deb0c0c09746f3906a30c2378cfd71fd91bbe7f68ffe8ddb0e0435546eb983a0c0c162c1b705891ba60328662816302c461746dd983e0d5c0fe88f10ad11b6630c90330d8a1b5682086c7a0a24182362c5ed09a20e9c2f7830907820c82361c83303f91b067508eb68d7f) (ReplayFast.packedGroup 6 0x240c0d8428b92061ff414545df92061ff42ef45d992061ff42ec432392060c8a3edc9030ffa1f6a093c903024d10463fe8410898b1ff448184c480171ff40058e971d550b3e46287fd1206231c16743a7886e0e9a1e0c437078125ce4628fac92e31ff474a496b8ffa3a4a4b4c8c51f5d0b86170820303a52596530863d0b0d258e60f88f30ce233041994961983e29fc32486dc92bf307c53f864b0b15256661285a30b6e167a4abc8fd1609015e02b802e9063121422546c390621b0a04ec09d026125360b385609297036c0728580807b00f4473494582e216ac27749418a1e112a49ec48107a902c62ac80b1016713bc05985588c9f08dc3274937881e3ab2499cecf1d321772322c2ad185d18a63228628925f17742f0c5e105dd24b62ae81cc925702b403c81fa925330944dc888c8ba717142e987bd1849249e7bb86231ef110de21b90a7179242a221bc4371835248e75e84b6868f0d4465e834685630ad415881fa923f08bc2fe465982ce196248ecc2111ca124a3fece8904523a2a118c5570cc9047660d8eaf1d760472114c231183a1ff41148c1a922f30941ed85c908f7309423d859489ef13dc6398558922b0534098491388a613ea47bca6111ed24462e487ec921f141429c467d905641420d7c1af0cf924362f384d29217107462c841e8603307418080e5059509de0b88276921312a42d5871c84ef0b9c13b430d920637643ca830c920f12a4337490587d6112a27ec5c909f905860b481608ecb12b4287445594aa29a422a42fd92060bf43b249039b5a036c6d748d39d463adc469490187ae3e12249cc2114c21a4c249471d9846153c38e48ff819611423f6c4a907b61ca223dccaf08f51fae3f587ed03f11eee25485fc85fb0bf409387bb1bb11ace25486b291f71aa450648f78c5a253a47ac5570a7523c634481f891df116c227445d835e06a41a7424b983a0b5c60e822f0495116622c845c842b10a4513821491730124023894e8f130bbc7668ee28b9f253c3c485ce8f1b1e34610484f82ce13ba182cc210d26213a177c8c705dd0a1646385f91d7a0a1476886011dce181c18283e507ae182c7c285f31f3618647d788b90c25134e46384d291db231c18245ff918e17fa475c8c705090a2e463828a909f30845cf84608d9b1b344274215842a07ea1a1c343065123a619385cd207a40e2473c0e300c200ba425c0a910951b564638ea70bf23aec14287390da914f625082878a9e14f213ec28704fa13ea2eac5c50baa14ba471c2d70cf523865df87830eed237660a8a610c72161a46dcc25173e26c429a48d9870213262b983fa87c73e1c2644363984a26e41b1408b846a0f8c052808a91af13ac7e547399da212dc27c873891ab0d5c17d86370d7d1f7e73987df1ce9234e2078ecc91a3231c82484e51d9a3b8c1778f6b1f023e5c7d68fbf1fa63fa4435832720a2187c2ee85e709a617a42f585f5064a40fc826906309a20fd41d3873b0782140c2668625a0be40e431243c9a0b2416c58f88c281df3e347c780ef079106fe0df8c20919f00140fe412181260482466c27504e20bac414c0950b0d06fe41481be90472f8441144679f1a119c7c748cb8f06154a464c73f0e8a0fc2463cef105d63bba066c0cd1cc239a2462cfa507be3e8a461d059103e416a368c6d30d010a36368828c91830b5c07281ad0a2d22fe0d78062917b1b6c36f81f890eb307c03384850765219e1038203185d030e344851880d701ac4338875018522ee0db82d08043120401048b99f8641847eb90511fda21e441543f3983a035c16e8c1d07e60dea33dc2210cf522de3658890880b3fd4227845918423ed420286210c323fbc43c882b20a241842f883a70e760f042f784db20ba413481e88ad90d622ae7f48feb09d63f2c2fa445d88ba30ba3eacc150d1e1cac2374785983a03943c247799d860ac476245fd984a16ac2ce45f98bfa17e47618ec51d763abc6488eac8dff293c4dc8a4a82bf160c0af85868c2f0b6411782d089cf0a74240808509cd18563248778865b0cb430b4311865a1852177c2ef06210b361668e80819b033474146178faa185a193c7d520850c7e1938fe51ff90c7618e86ff063e3dd23ebc31d1ee10f5e18e8f6e864f0f5c3eb40eba0020c9a074c0e901d519c63388c1e915312b4611481785b2035c0db867a876b26c41da47af8606205a063c2e70f5d018e06380628f9b245c3e648a38fda1a2c321466f86ee19ba1e6c0610799207e295881e8f971f2c610425584aa306a342c685183922563f587670f3a154a26ac5db09a9039e3f380e68b33166460d4521977a1482447c0e508a122365cf851e91172f0428f48898c6a253a443c26d02e122162a6853890ff07fc0fc48799ffe0c9a075c0eb03e920e64d88c2487631a241d843b5973e1fa41da44b1896212cc0fa40e78d1620e206dc0db01ce305209ac135189604da2f9c5f30c290f3606381a30f250f2e1e583cd185d0c6e186831b08221d5472f4875806e00fc13948719fd221ae3eb8ffb07ad21a62018fca85270a4c60d486780b601bc139406b808601ac1394865982a0d4465d846e8fef1fe43fb81f8907f02ac354883e90bb37bc0a48dec90a7010c4294307860e337c2bf46ef8dde0c9a1e6cf8d079a3e3a1e5cf8f1f1a0f2c42bc4e1183d188e7c68ca51f1d)))) (q (q (ReplayFast.packedGroup 6 0x1822517c9691f8925c64b48fc2859b0b344b840cd819a25c2476cee911d925ae73f896a8baf2f242eb8c1a886f002c21b446f88de30524cac6d707b628ba0d9c1b3183d20c606d883092cb26cc4ca491192ca3052484c2271221205e2a78c228d8b033c06986c48967088440b442f885e307211ec4b304790d1e1a38c14818b2424611408b818a022a3adc91b0eb50afe0ba82be915722ac610492b80de24aa469c8d3126501ee020813f040a017403d45258a46149419f4a43840a130a4facfbf1fb23fb431089f493a3293c3da49979fda3fa44e840b5816a13b24bbc5ab1845238e4bb905a80bf306c354805e8cbb02542af43798b56146a142cfb5050900f61bc803c8bc7178c5a444fd9836120405484fd0a0e19722f2c5e5169113f624084fc8fb71a9c35e44fd98360c2c054899709f9025e06f808f812e023a269c1a111c5068e3ed84d2807b068c01e49ff93fe416251fcb1520b502760a4809c947b0f6c47f42ef9d9a178212ec25d05dd0a6614c8c148fcb306c3c187e50b590f467f683d0939f3efc43c8fd3065a273a1d8c6a507611b1e30c86c68af728542bd4a3b882213924fbcfed13e908ee11d8c1c8e77051409144dd90f227da1e0d05d09a2133439d4301905640f4828904d20c2417426883c0847708ec18044d789ae137451cc1d31886074212fc25f12d525ce7cc8972885f1b2c459842e8b4f0cfc09a43ad88be0eb2281cdef029a37b21e0c3f5099a0e9c281831707820be22adc5b508c10bce2ad85a705e5162618182d085e7118c179858891471a8c4514a3791ca26244a74a339bda275e0a789d693bf13844ef447b984a0f6c23d45e78bce134a261d05920b60fc42958529098506ce47981b3160908f60cf823c8cbf0c2c0974071984a0f6c48b865f047e01c2412c0a90616209247fc48111fd073e10181ce94630c9c8284a2f81b6120414142b380d20aca2f3c9f30bcd286682880eb1055052e0a58586903f2c7c40f47f39c9a306473087551431188e4b986230fe528b67c0869a94571c6c1684a29984605c42ad85b309dd289e499840f1d9928062408a00885b23ac30089de884b3f7c7f08425085a30ba198cc1f1eee1384198492d808e24b248fc91f1849289608f81f8836707140d94a238a1e24f2510cee711d910be3f1889b0b0108562178214943f39f44b545a58b4a168234dcf9712e50a9e18582a68b971a6c2e54a1b8ea20cfc4e44a19861e104211ac233046a07d250bc3db0edd252602480471291284e7df8fd284373f7c7f08987085a109410d4a05804e04ea500c0a5082925ee530897a93fb06044fe4291990a0a421b9c3dd06e60a724ffc9cd20b527ee240850f050527d643c89cf9fd227d2417c50f106d0f4643c89ce84e73f2c1e880031f36182c4b485f31f8618647eb882e84e309c4636827293f3104475142af810a105414482ae85270a4c042845293ef0cb44fac86b118d27ce20885dc93e33f7c7f08753042927a63c089e5963e0ff24f1c50307810856516821493c3177448647fd9f2e25cc7df46ef9fae1bbc3fe449b9302001424d49df9f963aec39c8ee711da0f5c75b8ecd0c0a3e147718f9b05de25a47b5860906633e0419849339d4624ca417c82f0c25277600284ca92673ab44248eb71265028620f841b068a02824edcee305dd023e047855e93b3029c2368085011e07ea4ebc151185d2756054850686530d2419446d5982a226c36a49d381be029409749d1862203ac4e7c61910561b1e363861286e70dcc01e499385ae08bc4c949cd8a5214ac0fd42c9983a0394164497b86ae25ea258cc25096217f24e5cc1f069a1b740fe835719d623942c843e1819617da1a5c3e1069522ae7e08fd31f6a22aa0e7c2e5039d272604f81348cb322f40fc864b049108f611e8658938b1e0458f8afc898313040fa49c381920b6428b43198cee07e2171c2e3063126f635288a2928b251461149bb816a30ba4dbc4630b1126d62318c2e935717a42f5459791be165a4d4ca150f9523be23a88ee934f258c61149a591e615924d1c1690ac1115e1ed845f08ad13de27b8c229343039449e46eb983a0394375499f8ff226524cec0ab0d79266e58e85908297052c1a8499783de04ba4cac6a70185045608a81130399264e18182f693070bac16b850090631b5c41840f581ea260a39dc3f50a061cea4c3c75303f610a67ef84291fc12616119897c930703cc0e645f19eee3db41f18f8112d21fcc7e185f080073f7c7f08753000611323c3c6890f0d06ce0d9897493033b0c1588ec492ff1e040fe45f19fae25cc7f68fbf0be125f60b2856092f71afc31a82fa92c705c44624865853a112a237c86508de18f40e6405792c607f2019c03300ad25e67ef84251fc125de58a8b1b18611d8e3b181fc92eb307c1998cc10ad1240e325868091d32c740fe473b874e0f0439d44c1866e1302312d049209a18922f8cfd310f23fa4415886b20a240f4830904d0be241741d384db0e7617be2f783c091a3108c23c45a38b46169c61748c58b6a13ba36ac6930d5a25940e64437918a10dc36a48c7886e23a23fec437118a234218dc7fd12060c6a202c43708090a1646284370509173621b85cc8663231421b83308f6f1ff448187b68c2710dc30945eb918a17aa12ec9030ffa0972304c8c50c110f9646283e48363) (q (ReplayFast.packedGroup 6 0x2dd419a866f145213bc2ac80b301621e6c7b183cb12f23b647da831b1902094c13582630cea2a0218dce991d4a2ad475d85f91b860e9c17e860709aa0f9450f860b086e3a8439c85f320b63adc51083d71f0a3e6c4b88fd71fda21e4463886b1fd23f4c7df869b1f023dac4ed8ecd0e4e26ea099c1e50265016660c856d183630945df831315521fec611854f19022a345f089b702e20b842b98c1f0ae2159c5478059102a30642b98c1f00b223f42758e4d0fc203340058c1b184a0c4c5548c230a9e32045468be1136e2acc5478e991d4a17e47568ebb09c23d8c7fa817105c240e48348f770ae2159c8498755095e0cd4514868709de156405980b10f363b647da83a71466181c1f2831b08ea15c42b38c8109ae1e3c22d80cb03ca079c37788fe863730546e186c905fa0d6426a895f143e376439c831b1442177446983d713b63e147b58f9b1f0225c434d860d0be627d44d58e611541205629a87cd055216d4462878309da14cc25688ef0a1e120460a844b0d9221fc14e46ef880604ea02cce4d0fc203340058c190ada306c6128bbf06262aa43fd8c230a9e32045468be1136e2acc5478e991d4a17e47568ebb0ae6307c2708f631fea2f5c5ee817105c240e48348f770ae2159c84987551f96016472687e1019a002c60c856d183630945548c230a9e32045468be1136e2acc5478e991d4a17e47568ebb0ae6307c2708f631fea2f5c5ee817105c240e48348f770ae2424c3aa84af066a28a42ac80b1042e25e47da879b1db20e9c30383e50c1617cc30f8a1f1cc239a202cc5350f9a16d446284ed0a6612b424e89df1db20e9c30388ef182a370c53082fd09aa287c750873914420f5c7c28f9b0c12143c240844b1f6a0a744b881ff00b23f5c30885f3102a14ac58f89cd0dde261c1098dd90c3e07f41ab86cb08f229c435b89eb0ad51bbe72687e1019a002c75285f9074e14ac58f8529130e132c4c0831b0ddd205660d8c25177e307c82487fb2126416c58183ff06fa07e43e98ec5102a0bc235cc7810d7126ee3e2881e91df12b40b882e70f321a744778505072e024423189bb04d9277e2a78171183615b45df8573183e32043fd89df05ae218c441887701d208140f281e7039a0b4438d81ff0cc6305448880950d1209b40fc83ff0f0614a415885ae8c3f41247568c1b1d421ce475b8a2107ae3e147cd89711fae3fb443c88c7105621ac8288fe90c3e3f4c3098fbf20c21a6c82d8f81162a3dac3b48788956b116c47f479b871a153c64089df05ae1c6c0f286750f360b42547cc251552306c60c8bbf0ff6308c2a78a8d17c232040b882e10ae22e7c547853505ce1e6425781d3145213bc05881e104a611d422d897d0d3a0a742284ab39832306c6128aa91846153c5468be1190226dc33784ad19020dcc4fd4ab18c6a160a557c71b11752ab66128be112510c3660a8dc506192aae0f289de9553306460e81a105912a9e7cd86089543243427c89688b9b3d8c2f489ab145e22ac7eb886b0c2218c481e85f310f220ac2e64a9f92d2177c27c890c9493307c7b184e11ed63e6c304833089bb3f2c7b184dd0bd229243074a9d8a9e277a26ecf630bd226ac51788ab1fae18c426e49df85ae2a721becf77183e3ab460d8f6313bd0ca62548442859712ec54f85ae84870df419440dd983a090c06e82ca9357307c7bb84e113551bbe60f8f7709c2181c7c28f9b0c12182c2f986ee953f057435c4a9d82e2074a22bc37708ad2a6e22d847708a12a6631f89a0952f02445404a9594c218b41d44a93853a20da1e3cc1f1ef20f1c5164a918ff614d2047c08f03e90f06415903d20a241343b083c08f2f0b9c3cb47778902032c22846b996061ddc35c81fc951f30546128b9f0a6a12bc5518aa509de1f4c13186d4921f17dc1bb80d101aa243a546cc250ff6308c5df85110a3e12bc4b149b7871612ac29c43178b6626da17cc31705f12a2e12782dc88172f84205482386b2208a544cc230952153c4a243d193fe0f422e2c3111fa618642e24687870a14e210dc98704361a1a377c9710ddd29de60f898f0ac604b44a7467594ee19d2519ca331bdd2a1e2ab83ad808e0eb2542c1af0a7126a61ab80568d231a444d44a81871620bc31f440b8dc6102a53dcc1f06ae19c4324835a94ef05940f081d285bb032416e423186ee08c253ac8ab01d50936128824d0da91d763ae84ca87e730740d683f28b7f1f5c7c2423f847e16fa4bec1a912f929ce4ed88c11db115ee347857a94db37bc1e18dec94d722ac26e49578fc61b0c4064321977a255a184c3090641299e07484d294cb1a242304a5d9ed6212642489da8b133054530862d05310b7616e81a10b112966093830e94af3e14529cf9b12e116561ed85949433028c2af4117808e117c08b4903849e0bda24cc4991205265e7ec8621132d17163098fe9143241822cac5c50b29264e0d08992949b3d8c2f44a49945e3f5a260c08b098122b631088ac89cb3a6475084e5144d291e7ec8fec948b12044cfc0a9026912e625c856a92e7143c283449f88b6127a2f4c4d90d3625cc2708f790bd125a674c85d9121a24dc0d149038e8e15aa364c6cf133d19167618ec5056e19121eac47d07a917fe48d86c912050c762ff831c91d723ac18e46018bfe18021d3c8eb0c010c5e1d3831686130e9c184460992d2) (ReplayFast.packedGroup 6 0x1a74048826f006a00c4228841d01fe29fc09a44cf9846185c173854f0f2e05c427a84ed095a14143e7869d012209bc01a844b04d20e142e743d3892206945f08c2311b2307c2a789b70f5e2e7c0b88b6116c633dc5c785b517ba2f5c6788989131a262c1ca895b12aa2bec3cc818f06ae084c1e98205004a07441738c1514c21a3c39f863d0b090f4e4e684f5165213b42568b2d099e1f3c2be8b4716860f4c3cb82e70c2e1a744a4850504d2024401a826e87a71f3c60a8a610d1e1cfc1a886cb0af60f4a4f0cdd90f2a0c8a4cbcc1514c207ca49bc8af1032001a443cc1b115e20642d7483b8a0a297a40cc83b0c751ebe250856d0a7d1c2624880ab0e12032c0a281348f433d8c4d5479996c62d84582446588ca1e82108c9710c1a265a106ce731cea3064108820c8e3f02ac38f812e8ddb0bac44346e9977e175c60d80a901091aae3fd852c8c2f0b9c3cc458b983e23f453f858a8bc315c4169c5050a7d087e169821e88eb26e4240845088233a6460d8eaf081e0a2a18bcdc5182a37643ca896886033a6460d8eaf081e278212ec2fd0bb639a450f830f0822139474c85d904ba24dc2f0424381b6035c1ce4065870201920dccb9f104505be60a8a610c721612032c16f08ea185c61181b906023094032854f0f5e121403389d30ae6090c25c853e860312ac546416f8372185c18084af0a22306c0b78c15184612b444f84750c7213cc39984ab15650c060dc80650486185c3768c1b02de308c0b08475182a227c31c84f30e662aca0b7c617037205bc25785111836308c1dc84ab097232b42b9853a82df06e430b86ed1836019412183b9060101ae0b7806a85db152c176831688eb06e4611861708ea12ac546861708ea12bc0dc8c230a22306c3658c150772141437444c182e2206223ac0db0982019c15381b9184a185c60d8511154a2a8c3e98c15104e019412184748983130446c8c2289831b2c60a80650d5613024a0cc2506b22a3a355c243077212e2260c61703721bb460d433787d626e41b441b9984623640da81bb066e308c0dc85ab045212a428d87fb1212306a0dccc230c2e15cc4a084c1182a227c36b81b909521aac2bf4ab986b2232a51fc76d12ad1306611857307f6308c2548065037606d42604a17954a154a4a0cc230c2e250450b8c15113e0f6c2428a3f0895240e1818902916f22cc3fd88b6956f1df429f4ab5845208840fb424387b2090a08bcc1505ce045a52bc9eb0b211f7645987dc914322fc0fa45479142151a3eec7f90d091f1e37985ae8c2f185c3e38c2311b212b40dd829c8f8f185c1c085730f8e14dc0da829c8c2f1f746128be10702185c242844b01be038c2828c228c2f1f7461283810ae614dc0da8be100ca090c30b47f7973e0fba3eec7dd0952308a3eec3810ae614dc0d24379846a0de23b7c77d0a8101f660d87f700bd01961c0806514ae01f43ee8ab514ae01f43ee8c2517c21dbc6114ab598462a3603384af095a143c28882a718351dbe25688d9151a185a1b1cc250fde2f841b140658ede306c0328c1514ae308c256807d14c2142c3998ab388fa019c054830b0a1e04ea032ca5718461dbc60d83b90a0a0194331476f91661f746128a5700fa12bc2b9851117c211d460a8c23037223640db89de88eb1dbc1ee8c2309722362229cc250fde2e7c28e406b88a601ac0fd409d813a11d2547cbbd090d05861118160951b06ec14e4a5f83ea11cc0b046ed984a14445528aa30dda22f43dc4a578ae6308c1434a33913e28ca51fc83101ca15fa45bc89f116d222e61287fb111528ce3e9857e841b08340fd42ff84ae0bfc4ef454794be151a446cc250fde223229ec1a50a79151e5eb8b950a8d01d603a826c93bf227c365839c9377032c09a40e78dca039a143c1a5050d087e10f8c30837306e41fd4979982a1a4c1c449418372236225cc1bb097123d63aa8a1e91df41a4268406b812601aa469c5c1185d0da611385c906d121fe0d288f48fd722643f5857e82ab03240aa416f853e05ba37ec77f0df90c062b987c7097214da075cfcb115618c443580eb0601205651f90588fbb1f742548c228fbb0e042b985370349185e2428940897306d40fa416f82de111a0aac1b70606185a0a9c7dd0106054c0aa827b09711f3655187cc8a3b147c680851c8ddf1bbc60f479b91361b5c2bf46459d9a23b2158c841119e0ac224fc5dd05fa1fca15bcec3056e2604322892b0f1e026c24f46efa0b6130c566898f12e9187e1eb8a568b130c0c4e94559982a18d439685828a673f2c52444d7982a1b4c2c44475829a07ea21bc0ab078b0f1460d43cb915e16ba02cc05915110c6e76c837c84c73e14524421785e61a7461780b388b611d42284059984630945548c1b18323ab48498059137226c47e580b30a222f5c5ee854f190226dc1ef82171832309402c854f190226dc1ef82630a6612b428782a284c732042a7817109de14e4129826b04c619d454042179d32085c29984ad0a1e0a8a10bce4d0fc203340058ea50bf23ab475d8573183e138481c8c810a9e05c417089b720d23fd47bb85710ada1d543378a290ab202c429c8f63042e25e43cd8fb51db22ad41d38dc30c0e0bf41f284d50c16287c2f9861e816740e4640854f02e20b844db90691fea0f7c2b98f770ada41242b887551c9a1f84066800b095e))) (q (ReplayFast.packedGroup 6 0xb04161801d024503ce76c80f3090204c2079c48118320694611854f136e1ebc46c87551c9a1f847308e69143e2e7c74c8ea102e216d483480f313b613943f982fd1b8a370c065879705ce0bb430b810b022601040e9826f08a2081c23980351d5a14142f08eb70e3a0adc76640f3983e13847bb8e4d0fc2033460c87551cc239a450f8ea7173e3a647508ebd096e002c2fc8f630c02181c51083d71f0a3e6c3049039184616d47fa8f6b1f021a6c517819720b2416c58f85290a5606ac0f58a6120b2308c82d852b0a522c7c40a8c1f09c23ddc7b18e4d0fc2033460c87551cc239a450f8ea7173e3a647508ebd096e28841eb8f851f3628bc00585f90c02181c304854f207233dc5c785b5034a3fd427588fd0c1a17cc7da89f5135607b40b88c19029a370c3cb82e701e6042c3a88041020209b450d892b107d07b650689eb13ce285413d834d06ae1d1431a894f0e0616141c280db0f2e044c22741eb9f96000c3058fd70be63fb443c88c710d63fa47e98fb51f7d06ae60f84e11eee3d8c72687e1019a30643aa8e611cd2287c7538e991d423af425b8a2107ae3e147cd8f810d3628bc00585f90c02181c3048171034a3fd460a8dc505ce185c3a882fd0ea61f1402587f30c1a11cc2f98ead0bba24344d58fb513e9065e60f84e11eee3d8c72687e1019a30643aa8e611cd2287c7538b9f1d323a8475e84b714420f5c7c28f9b1ed63e0434d8a2f001617e430086070c12412481c8ff50a6613ac30685f30c32184c8309051105621e47f68fd91f6a3efa0cac1a5153a0b5c2a789b70c2e035c38d84c105a202440f282d283270244260414d983e23f42708c190eaa398472682fd0fe60c0436486a91bb225a46f78ded0e920f0c0a6874b0e9a126c4c68b4b03263ddc3f080cd1cd2287c7538e991d423af425b84e511da276c3eb8f851f363d8c7b58f810d3628bc00585f9063a181c3048c1f09d60aa4190860d0f061dfc21185f31d5e0c0426582ce83271e9c2b4413198462f8433784ad0055030e60a8a6119ee1f34611854f136e2e7c0b885b511060b5c0e6863d1222265c04a89ef04de088438d8c1b03fe06ac0fc83a903b20ffa05ac4730e360c6a016c8831db100ae0d28c230a9e26dc287817106ee21fc01e8283089e159c2b881f5006a00b41d08459016a09c2003cc1907a612440d28be11846236460f8cf70a9e1ebc3e684e120923ddc4db8e4d0fc203343aa8e611cd2287c7538b9f1d323a8475e84b702e22d94849903916c22d8c5c785b51fea41a46718bdd17ae002c2fc82b5182a370c53082fd0fe61394476831d0c0e030c60c81a517c2308c46c8c1f09c23ddc72687e1019a1d547308e69143e3a9c5cf8e991d423af425b800b0bf20f4c15a8dc305fa1fcc27288ed063a181c60a8a6103d6124467b854f0f5e1f3482489b702e22d94849903916c22d8c5c785b51fea41a46718bdd17ae18f44cb8007182a07ac6718bdd17ae02542c385850726036c3e98873032e0f0c09a820f015600ac1e281f500c20fb2003c131182a18f460f84e11eee39343f080cd18321d547308e69143e3a9c74c8ea11d7a12dc00585f91b860bf43f984e511da0c743038a6103d6124482481a51fea001c16b8ed913b61f5c7c28f9b0c1215f40cb81950e5e1cfc1e188c90e8a37646f68193183e13847bb89691eda3e0434d8f851f3627ac4f78fb51fc23efc19882111f9617ac47e8a0b0822266c3cc41938b0e036c3e98135041e2522003c1d30412305453085b504de09b46428c1b115e20f41e280070b5e056c3a287830f021f4c0fe858711e62c744728a568263416427a84ed095a1f3c1d28f63092e253c1eb81f912da259c7c28afb1f361e0c3048c1b14ce29cc76c85330afa29fc1e1850f133d030e2dc81cd0402081410482d71db2276c3eb8f851f36182406181eb032e065439783c312aa12b40b0853f078a079c0f28130818723c40618a7f11621b2c003858306a2260c2ac811f0d12130c0fc8fb50a660614139819307f9030e6f78c19034a236460f84e11eee39343f080cd0eaa39847348a1f1d4e3a647508ebd096e002c2fc8dc305fa1fcc27288ed063a181c0b8854f039a0b5c76c89db0fae3e147cd860905d216e41028201182a29840f681eb0f5e1f3482489b705c23fd48348dd912d23db47c0869b145e143c061895b0516236460f84e11eee3db47c0869b1f0a3e6c834830b044a028c429812f1f6a27fc0f38fbf07f6261c1bb87a104210a2e60d8ead0ed20a2c2f58fc11fb218442f982cf06ee21fc2b88404818704d4055882d182a306c45783710f061f4c2c1898301862892167cf771f021a6c517828b0bd63f047ec8f6309ba0b3c27589f692b707d431f88e691e3305453081a51846236460f8cf70a9e1f3410784ad0fa6269c337868706a21f3c47b88f0826302ac09849558a1e04d44a4c0ab078a20b61f680a300c207d23ccc97f105915f660a863d14c2370c60f84e11eee3fd46f785830b0a036c36589eb1bb23ed47f0896912e23db43068f810be61a6c4fa89ab1ec60ddc1d5844e856b12440d28be11846236460f854f136e2e7c0b88b610b6a338c32b879705ce185c020816b03a60824267803103f6012c049847304da306c15a88af000e1c242cd4031973e0b9c2488c230a9e05c42da8099010e02b44b184ad0a0a) (q (ReplayFast.packedGroup 6 0x18407e413191c64162097c1a50a9e26dc33787650169042e72687e1019a30643aa8e611cd2287c7538dc305fa1fcc7518ebd096e05c47e581a517c2236460f84e10a9e1ebc82489b71fea41a400585f9090200b405a80f309ca24cc36a824d04c202a428380fd90760f742af40f39ec6307c2708f7711da0c7430383d71f0a14cc4ed8ed905ae145c01286d518363ab474c849b125d02d65f08481034a19bc14184ad06e500b67bb8be11fea41a428780e501be038c2568ed9107619bc51089331ec60c744ed83d70c0e098a00ece4d0fc2033460c87551cc239a450f8ea71b860bf43f98ea31d7a12dc60a8a6102e200ac0d28be111b2307c270854f0f5e41247bb89b7000e3fd4834800b0bf203f406c810d0d1e132c01680fd021a132c06c87e1019a39a450f8ea71d463af425b87af20922f8446c8f77136e41a4671800b0bf2036c36588831bb23b642628a21144e0c744ed86070fae3e147cd8609003a0c2c2408ff50152141c010883b098600441ee89fb0a65007646c8ff520d2306c7568bbf0e4e177c4868f6d09ba170c00e402d86a22444339817d0e8607340e88dd91d8a0b5c1028481098a3b3476c84c311da276c18e87d70c0e3e1429983770cde21fc256850f016900ae60c81a50a9e23640038ce313622ef4018853f005603f406c810d0216305453081be805705c40168c1917ae2f7467181a5000e153c46c87af136e26c45de80310cca0e3429f83130056032c3438a390412079c0f280c3028a12040978131140603ca098c0ab183e23f45de89b10ad228344c680a904f624dc60d410b983e26c45de88fd142a04144d880cb142a153c0d28171090228e407981e703ca04ba082ca7f0d3e2832080c0a30cbd03ce06580a90806016413487cf080d030e0f281e70196048a015cc1f13622ef4018868711fa29fc4af8975005629ec1ac898d04161a940fa8a0d02c209ec458836e816b079c09940b1820204140e6402d8a9e30640d28ce3000e26c43d78bbd006214fc18988d9183e1a1c00e8bdd17ae305453080b514fe030c60c81a511b2307c5eb8bdd19c6001c05a8a7f0922305453081710a9e26c43d78bbd006214fc1898665071a1a1c00e8f630f9a23f42759049136e41a455287d3005a305410589651076306a016c3590c5a160c016854f034a0b842b8806912ba23dc3e78a2900b202c441d80a30616054406f8138805b158c124898d131e0d5c43783f1076e00b457e85af163205841e18954818714d415483211512063c3e7835712f629dc2b188f703b20acc2f18b42816b30542a78c19034a26c43d78bbd006214fc18988d9183e1a1c3e688fd052a00ac05a864b154a0ec40fc40b582e230640d2854f13621ebc5de801d1ec6236460f88fd09d641244db9069071e01a401584af066a14fc343838d0ace15c42b4898f06ae0fc41db82e1005a2bf458f8b1909ea0e542d985b1110e30bc41d80a3061611dc06f812e806312bc2548534805b3b1460f84e11eee39343f080cd18321d547308e69143e3a9c6e182fd0fe63a8c75e84b7001617e43008607182a062c3c082ab18363abc74c84e5118229cc2ee88ed1db21f5c7b5890d07c626ac2f48fb50c123f04108402b983e23f45de853505520c84254818f0d0e0a0200ec377120e0cd429a4007983206945f08bdd17ae16d45cf8b6516c62d84611909302e2153c170801d183206945f08c2311b2307c270854f0f5e41247bb89b71c9a1f8406687551cc239a450f8ea7173e3a647508ebd096e05c41708b65212640e45b18b8f0b6a3fd48348bdd17ae002c2fc849107a6001c01581c718622d2c0168c1f169612448248e4d0fc2033460c87551cc239a450f8ea7173e3a647508ebd096e308c2a7817116ca424c81c8b630b6a06947fa800b0bf2195c3cb82e70c2e3d8c267804102d618040188b1513021d4482d8321016a012a016cc151b860bf43f984e511da0c7430380c31db2276c3eb8f851f36182440a87131bb204c47b185331ed613ac15483211f02108c0c7869b099628bc4b4860d135617cc7da89f4805730641e98491034a2f8461188d9183e13842a787af20923ddc4db8e4d0fc203343aa8e611cd2287c7538b9f1d323a8475e84b702e22d9484990390b6a3fd4834800b0bf200ac32b879705ce185c7b184cf008201240b581d30c0200c4104860713021d44109804b0f16024c239871b04da3ab476c803f1d6e288476683d713b63e144dd8c1f14fe3304299856f07e100ae6f7800718320f4c24881a517c2308c46c8c1f09c2153c3d78f771c9a1f8406687551cc239a450f8ea7173e3a647508ebd096e05c41708b65212640e42da8ff520d22f745eb800b0bf2370c47882fd0fe61394476831d0c0e00ac60a8a61183e33dc3e690491eee308c5cf817120722e3c53f86cb14e23f2c2c183510ce61564618863d0c5a27ac34483f10b7207340fc8fb51fc2080416b83e51db2182c4ed85f30fae18647c285f114920c041398b1307fd00ae6ec825d0fae3e147cd860900563d8c7b58f810d3628bc0798c1514c22d948499039173e41a45f0863d0afa00b42c140f3839a0b5c76c896913561374275860d0be63ed44fa401d81e6069461188d9183e153c4db87af173e05c45c785b517ba2f5c44182d7039a065460a80c31222298431e80950b0609bc3c883c30e36) (ReplayFast.packedGroup 6 0x10ee11385c6882302f455c44058972256a1bcc3791849100e5198c1c87fb24641c2844a87db153c61143e7977a1ba21f1c1e91031096e402825a87a7226c37643d187be11d21e1c56d0a790ede3ee8c1c86d30da461243b193be30721d0c79b18390e4e4d987da87130ddc54343878af630821b9c69118410dbe2ca8c2486bb26bc2cb435187ce30921a7c2570e3d0cde59f854682c312b40b04307860e3072158c84505610cc64df87cc86370e1c45f430193661b22176c9b313790b462328488858b148461242378036005c1064085810a1942038c35105d611ba021cc1908920e2c1c68237071a0e2c038838d071611cc021407180e2308a11bcc1d046e0b12053c30b05a1010e0218c1907160e34008883b1845010e1c68381088210f42228449070a18fc1dc80a70abe306404a82ed026a010c1858be1183e30541c48a550dae069461089b913a2308c2a7817105c20c04175813308de074c2738151040e17442de875f185d0c061a3891102a216e40e6865105d202142e885bd10cd0bb65f08c1f14f21b8c37f8c20804b13d401281d285a726b44e842d181520082167c53718fa1502161c4ab0cdd0b063558c24857b1fac60e42b78a3a309215ac2b5034a0e142b98536856b246460f42ab89521ac2154c98f0add01de49d83571272057a012c02500ed0a561c08c1e850b307c1c08284851708dc28a42858ae621d2141c48500ce1fd20e1c2d9155d01b603681c312a1072e17381710f2e31e40e542818a9a12a43324273984a2efc548427198361bcc3f183c484df1df429c426384ae0c0c1858c1d0f7a149a12eca9f0eba243212dc79d142d09367f5886a842f07dc60a4211906a07d4030812283db022c28988a08267069409941eb984226e43c641c7909e308a0e2c573050d06fe45a835c8357306c45985988347246437f419d93720cdc612419792322352036c19d038a2bfa02dc05b006e106a01dc06d0076106a0cacea1023a3af439c418b85d608a415e857e829b036c22541498a9e05c432881a5147104ce2a7866082170f7c065845f08e903f60d2854f136d001e0038c2281e7120414e83ce8187120431f843b014a04d200ec98f1111001e0038c19034a153c46c87af183e007484984a916ee2db44838b790cca14fc34387cd151203f45f081a50a9e23643d789b716ee2db44838b790952199429f8a890216305406d85710ace307c3e683db016603cc179820f02ce22f451c82030402219c06185a3067e148c27a40f387b612a42a781a502e20b8434180f281fb04cc60c801d2126153c0d28be1095214fc2b885670cca26dc0b88a3905c2078407e4133982a05c4530825b02922a243e78c1514c204cc254854f034a0534107868903f223dc341897d018a0d5c0c389e4829b24440e881e1130905261ed8683150104e645986b903f904ce60a868f13fa0d42085c0db06260e3460f87cd09521a1c530825b0d961f4c107863f069e042c27e8a930f06163c57d82891401042e53087cf183e29dc19082a9031e0d342bc40fd87b612a4341897d01e71cdc10b401d803a40e2015c15b0789007660c81a517c2236460f84e10a9e1ebc824906917ba2f5c015801d121e03cc07e905920b6205458d810b131e192414d81710a9e30640d28a39041215bc02487968217130c0b8813881fb30640d28be111b2307c2708f770eaa39343f08e611cd2287c0668ea7001617e400e854f121e3d8c4db810b0266181c1eb8f851f36153c0158c19034a2f847e587af20923fd4834860901fa1d4c30585f30c32184c8309051105621e47f68fd71f6a25c207ec01d00563f2c60c81a50a9e1ebc8248be11fea41a407e8fb512e103f660c8fd70c2217cc07e8171147103ce7b18fcb1eee3fd472687e1019a002c60c87551cc239a450f8ea70bf2376424080cb024e1fcc7da8ea31d7a12dc300860707ca02d407983d71f0a3e6c4b88fd70c2217cc07e8171147104e61028a3882670e9c18e8ed9023a1ce475d84b31d59042e60c81a51c9a1f8406687551cc239a450f8ea70c2e042c76c8a21023a1ce475d8ead025f0ee441d410b98321c6c16e40fd840208144c383d081e728844768ed9138624ca05ac13d139100b675781a2803b007472687e1019a30643aa8e611cd2287c7538dc305fa1fcc7518ebd096e30540158fcb034a2f8446c8c1f09c2153c3d790491eee3fd4834800b0bf200b406d86cb1106376476c8481025e28847b1831d07ae181c7c280b5183e13847bb87e1019a39a450f8ea71d7a12dc00585f914420c743038f6307ae3e147cd86091bb230545308dc320b2416c1f88b1d163e207c31a84cb0f8a027c2628ecd026a276c0a48f6b0b0a17343498968816b14cc4ed8a2712661314185840f015237bc6f680210e9227c4142402d9c9a1f840668c190eaa39847348a1f1d4e370c17e87f31d463af425b8c1514c200ac0d28be111b2307c270854f0f5e41247bb8ff520d22f745eb800b0bf200b407080ed0c6a156426582990b063764272825d0e8e1d1447687d7063a3e14302812f026214ca016c01d00560fc40858e4d0fc2033460c87551cc239a450f8ea71b860bf43f98ea31d7a12dc60a8a6102e23f2c0d28be111b2307c270854f0f5e41244db8ff520d2002c2fc8481005a02d407984e512661b54126850d04c20c2c05487330276))))) (q (q (q (ReplayFast.packedGroup 6 0x2e40a083db12ee16846118c190b6e170425c81088173014c1988827147a116c24083db117a0144013847701160cdc3a287390ff61c7c06d80b902ae25dc2d08c23183216dc2e08169026a12e42b08413081a0fdc0c383b30b5a095c091805d03de077c29f871509c60ac41714119983e019460c41098a82138c29f40b989020f6c45e80db183207e409a84b9023202ac61187ed1346104c20683f7030e0ecc2d68257116a0f8c09186bf03de2ada029c051004e1ce43fd80db182a1b5c36586cf0da6333c1ea893d06b20f6c2408c1f070a1a0c19887d30cf2083c37e863f1502029404a816f0ea21d243a186fa80a3298c5308a4f147a3052013c0db03aa3064013820b0dca1b3c49e8c150d0618fc51e89771036308c084854f0395009e0ea8c19038e0cc43a2873901b607b449e83db09020e2c341838d08a2009c39c87451832071c0f680db127a1a0c24083db034a022c23b82e70d02205c33a4027982a1b2c3e9820f0186023c5408095004e153c6114027815e305466781a5004e05c4611402785c2009c02882e908d211c4029804d0b72081c27e87ed184501460d2816b015e30540e682e1004e18f4026858500a2014c3a482bb08e211a405c85a904ea0ac415c41ed86621fec38f86d70dce26e441181bf1232209c6118c15172a2e3c3c181710a9e181417383cb0b65071e0d2873901b6307c24683d500ce15cc37186e50dae1b9c4dc882306fe308c0628c150b6a07b4254854f09ca0b9c0e380991435075660c80db0e721d741ea8c1f06620f6c2408451127a1a0c1c28b9f034a075439c875d01b612041ed82e708ee022c0d2893d0d021a0c33a854f1845075660a86cb199e1f4c10780c3150202bc130826704d61d8c31e865503aa14c42a48555040613f42d04763982a1a4c51b85850e921d0c3b189568ceb19d429f475f90c2001a3aec6e50dce06e23a8c13518311d163a285ab18451d163a284a918451d1611385c907b6168229ac1af0a691ce660d890918451c9e19881f88e3f2efc60d890918450d161a2808d082d068e04c84ee82ef1b8c5f081a282c7058c0bb84bf0ac119b62a781a50a7d188e60e86cb0f71167e60a863902bd115660d87e3116619b21e3c75518310d261e386230d350a9e60a84550a150a1661283db0b3d027e60f828500ce0a9c1a4850e811f0a740474023813e00ec09a401f8046007a11bc2370fbe126a38ccc2113621b6208bcc150122045a376c8010f0d1ba65e388fa8d93298400e46c58606151a313c1a509690f2e60d83e307960e52264c1a50991004e0098011105d092631382488d73141422146ab982a1b5c14c41b9937206e2352cc2506c6340455646a186b23092152c841054a306a28dcc25136222321f5c3eb1362146a34fc54f0c090da62d583688d131a245444691838a308a20cc41904bd1a263e784608c77069419a854f1845107618181c28833227c3c28c18827b12041ec844a824304f4090437f983e0d241bf43b3883a106405585d709750dfe1bf83b28aeb16d42ba4105942a0412302c4a90a290e963e783a48c07180c30289271f090c3e17e830e884f041c09143e3931a262c1f184270c751a0631f83ce883f0204046841e8cef39a450f440b9232102a339c48110950b962288a9b1369086e21282e50435198675d8ed08cbf140c24d4657983e3ddc2708a2c80df00fc037841a8c2719e445b461194a2175634987028ba7174c2ea45f18bae172429745cf9136173a1b0cc1b11661aa40c6429f853e0d821ccc639073117ae0b8892c8bc72a8c47c86c48bc316d42d582b68b9f1a341a345cd862614fa2e3c05d122914de14c8c20852f0cf414b434386560d0a025c04b0049060e0b4818281bf0e04242890501be038c2358c190ae6069429b417f830e05fc0fa820b0cf207e41ac83648b7b15cc29d4491892229e422845b3917225443be865482bb16bc0ae84ba8b630b5c32a422184420a5a2ccc5050cdd165e60a86ad114e1a4c666816e8b2b16d42d58c2113720ada21cc0bb0872149a014c029183d15f63508a151419015e60f866d0d2a102402b45258a4a1e3a2bdc77d062614fa2bcc38b07b205322afc6bb06ad00ce1c680328043029401045598d761b722a8c05d02450f361c683cc8a8f0b5c51545438a9e1eba2a0c5670ae230ba29ec4b50a7e0c4c57d42dd93260b721eac38107a90b760d68c251846153c29e8335154a2a8c1c5838d0fa6305438d82dc8a7b14f406d84d28a7b220c60d8511184114d60fa8505129905b6100816d03ad0a4660f898f0e310926323824884731e9c11c428f85220a3a299c2290a650b4e60c82d3183a06dc16445338b2614b2169c92517c21b9c1698c208a4f1e7c33b43a58c7a0e944a74523984a12a448f4521919204c228ec8e512a5145e1d581bb11cd12d62b684b50a7d14563e7894480132d3400441a394f2068a24ac9c10929144e1bb887e80132a0c004450781b6120422844fd8b6e234a272c16d040228e226ec1a50a85133e14e89fa8983246c34044b7881e1c9c60d44978d961a3c530872b091318e444f870284f316ac13c8c2488ef12a461142cd859a39cc06687e11c9a320c73a44759832069c3d144699842298c234446f984615445a141538fb2054a22cc22513b10a4e1498c1a8387035c0e1409d8e660272220c6f90b9d) (ReplayFast.packedGroup 6 0xa3431e8639037211d40e6818b0bf90d9e44d81290c5a0d9c1d0458d87be292c5f083db1849152e52886d71136152c355412d828e04b4283442784ae1fd439e8123069e194400283e7024a109c0fe41c589520712213c84d044503de07b84268817051c55841a793c641a426641a1834e06841d0436794aa1b5c12b806906ce1c0c38581450192048a1b6ca5506da102a1b4c369184913564e384d48ac307d40d7861687db0fb46124439817a02fc21c4555890e02145c641bb837630622a8cc1b1d5e103c2f3454b828a18422a4c8c907e21d1c09843d794a61ea41eb45339d6e06a62078788802313ac7e58fd2801b004400681a90d7114c63fb8c208a4b153c272451582723a640ca42cf8ae60b3a283c89b0ba913d617381710a9e13c60d2884289c712042d344218b3e108226aca5504b508960b181fa81a7153c4a240cf983e2a8c47c80cf184202140694079844a11b203ac07900e906f60de8c1881df03bc42b44c7954e12d41e544bf834a306225eca5307ae12d64938f80894730844e08a64892303040678807080504fe09f8550891f12bc34844858702132461142bb857625ac730830e85071214014cc1f18320a0c014448d921a08344f9448394761e2419f8471881e104a234ca1f0ea9110618580a9019604ea21dc30b100510e63e9889f098d105643b887b0975047617e811c88273ab44f944118aae2a1217acc1d004e1fec17a440d98363abc20783f79d6e19121f6c235056106764dc8c250b560672093c12712d6398452c43c793f20f1a0f2c00b05fa17e408e81e48363073c0d843d79f3a25c21eacf9d145d0f2e7ce860887673e6c51743a58fae180a1c9c7d71f0d0dfe1eb860286973b3c476433f9d9e276a190cebb1da50b361668ea4819b033475242fd819a3a9a005c0cd00150ba63db85dc85c71edc75142bb85fa135211cc2fd0bb5049e09384d4811f143c047420781ca081a069c0d304710ae636b85068497092c60e4163836a058a14fc29f1835088e2e78c148307088c0c142b18f763092144c0bd087109d6251843a84e31ffc208401387ba004a135c9c10dd9099e35187f90c8500ce071803284cb12bc29942618fce0e4a12dc9190f69092e36980728483120441242178f9209ca0f2ca2111d5073e09385da837f306c757840f0cc104e660d8ead09f2198206fc7e301821e743b3841081bb37643ca81b08167141461140a58b6a16ac1a840859832069406e858d039e04e41ef89b9042e03742e085b70b1a172460d8085014a2de467b8b7d0ba6009c11880510b1e069406f8c1f16e20e141c5838d01663054611854f0cda05c402c87cf03ca12040f081e7037d07960e981d105d618f41d283a900ee27a406241cf8a72153c61141bf93a614d2059c0cb01661ddc23188671846118c0d2854f017228e40a08167018503760df823301b906fe06e89b9037e143c07e8c22837f1a0c49e40dd8fda308a052cc1d01ba1bac1208a98810b30640428593034a0fb43418538810b30640d283ed010a12f41c58538810b2de45bf8257037e307460c83ed004e16041758217034a021425f8674810b26e44d881bf183a30641f68b7916fe095c013858105d6085c1ef8a23071a02140b88c22810b069424081d303ca14fc29d858d097e11ac54080a500b602120dfc303183104e60df87c91552085c5b88b7d16fe092c60c81a5027211dc29c82e70d0619d4045863e8273189c0d281cf183e009c60a8c23120e12a40ea86870366298431687d51212145460d86c90271092e2a78c22839f0e0460c84c9184506fe0e783df136226e45bc8b7f16fa2dc410b8aa9049606fc60a8c1b11661e0c0ae80bd004e30640d283ed096a10043268c23034a241c0b884a90caa1a1c53083570a2a11020e7cc1f0702096a0dfcc1b11661e0c1b880ab041e02f460c83ed08ee06940df8c1f02ba12d429c853f0d0e173429e82cb080218fc2b3805914f61204144898f01a21f3c1688491082a02cc45c8463039e13f212dcc1907da06942de424b9212308a10bc24b04b6098460a8b7f16f226e44e089bf07be085c01381f684973074072824a84c326e41ef825b041e1204045868084b7096c4c98c1884b726e44df8b7f16f2270460e86790806305406587c907be0f542e188ff183e11943178c2304b6205c3e186050751096e013857e81731cdc05c4217982a08bc44f820f004e237404a8a811341081e06580db042d080e2db85a4805b176401641ef862615b41ba4067890a019a0c7c18f064107b660d87e51016232a0efc09909e90756189866d183100b6550802c80cf019c08041c7915e09c20dfc3db0ee105ce31b859103f905ae0b38a3882b3214c241813482af05640b9859a8233139419f4027804e308205cc54109c614fa029c6f90b65009e013899508ae3052013c7450e721fec38f80db00a2009c19b8053011611dc05c893d05461b8c37286e71046308c1ac85b5171e05ac19881bf1232209c33c878304b61bf41e581750df21f3c46284f10efa152c2a281970426057412b8c19023205040a1852509fa055a08cc20f0422048c1a5805d023105ae0288027183e019460c41578ae2123c1324119939a0ffa084c57104c902e602880270232014c04580b9041e18fa05cc38500a6022c1c586830c7e0cc44138053147a118c22d84770116)) (q (ReplayFast.packedGroup 6 0x138452941c98ada128433641a7919e08320c4cf63149a13641ea418585060d3c09241758f4217d20a8c3610ab104b626d83f5034e0c22095c68b021e28444ab410f8d1626cc3e5410d871a198a036c0e1021e28fa014c0290d961b3c36980db184201a4086806d184504366128b9f06b20d9460d8273021a309403480290d96036c61086cf0da60d9460d81a106621f4c06f875e821b0a5415140b3984a2ef446d406d8052009c36b80db127a12042bc838d07d900ae0d288d88053061460d8c21113607240a88c250662308c014864b04d6062400381a0805330840a88c250902061460d87e300521dac5cf81a514c204b4349889b00d201b4086802b10660cf44ab80cb078a05d4055854f016204da036c1851836054461287e300521dac61081c9173e1a940d28a61025a226c0fe854f136e01b44728b9f14c21ab431c80df0166088451b406d80da2efc1c2812b12de1a1c19a803111c21f22036c23505f601b425780070a2101b6137806d000e2242120c1c5034108d633784ad0469088625187a682a3308c0e4815118422984660818508aa00a460d87e3034a04b446c84a9037203f40ea8385071a19c43b583ec82a3308c24083db0392061460d87e31842298409686930052241c0a884890442056c335422198361f8c53086930d5a1224065814507fa04d412086fa82a312a4014818518361f8c0d28c2114c21a4c44d80690cda0bfc07e82b309520f6c1108a8b1206093c28682d505be1cdc0a885408567160400383ec848302ac1dd42218606039409141c9983e069446c8c22830b06146108029113607244848c22839330943f783310442192c0c4800703921602110cc21184a1fbc014889b00d20d94120894b0d5a001a0e4c0e509a506263f78c2114c21a4c01484890e0a0bc41ac81f901be08820c2cc1f034a236461141298652110c257836280db0e145df848100d204a4159865308fe0c543d28475041e06240c283ff11c218fc0e4806d0b1211bc5eb85808057306c3f188330056088a1b3c7b108410d9624081f4867b306c36181fd078a1a340ad848885ff0e341e688e70c7a0e442c342cf9cd211a2146c23d050b18fc0dc418f831e14f2141cc1b178e1a5212cc66d03aa0d640c781ee846b00f4267422198362e7c3f78693113607e433c876706ca0e7417f833d030e08820fac30b0e7903de75780f7183507b63aa89f8805300a43f187ef183608a448b8c2283c30e0415540678a1e019c0fa41df87020b3a0e6c38104b1066e34d83d48333226c5eb8b970fa1053e36b814e82cf30844d88530829f2f8426a414d87021ac20a3cc1f07020a0a088c5bf07ad02de7b580b681ef27e429940e393f228ea067c235096100a63928028816f0e4c25e40b38a9a243a057cc250f92114a014cc23034a02bc0958385022201a412b848113a6153c01487f101fa19942568505080a198c31e853680530e14240825701b61b3c439886d0e7a0d3c49e8029183630943d38bbf06b207b429740af913602cc43980af184a02dc0038c20816f095c0348c210c722984356850701961cea057cc23016602dc1ed8873095202bc07e80e31842226c0038378816f02cc43980b701961ab461040b78c720444034825701ed02ce61180b700d2044406780b3034a095c24089d31136153c0a380e501c6032c2bf8505025219b46108c2511361a4c0e28b9f122206841ac85b91836078405485f1051d051e2a781a50902095c03481230e7a306c6108c25038a05c40d080b109ad02de0348111019e02cc61181a500d2095c24089d3113606e431f820f015e0394065857f025211d43d2847f0566051c31a84f3184102be088806904ae12044e981a5037218fc0b384a90cda159c2b8854f07b6226c0918451016229a42058c2104ae048c0578a69034a153c05884a907b6120444d86930a1a244436a814f03a202dc2d184fd084e0a12059c2570902274c06d873d1846306c36786d3029a0e3431f80b303320f6c013865a833330940d08c20829b306c36786d301b624f461281a11841033e611825700d212044e9814d0c7e0e041c68505019e066c088806904ae12044e9814d0c7e0e041c68505019e066406586ad1841066e0cd8c2081ef0f6c240845114d203dc14c8c2083330f6c31c848104ae01a42288a6901ee0a6461040cf841e307c3e98199041e1f4c1ed80cf0cb506666128331184105360348257039a05340cc8c2103373094356845301ee032c1e84199984a18e412b848113a6036c36986cf0e7a0e0c60d88af116a0d6406f8bbf073e1f4c29780010332066c5c88b9709721be45998c31131600a20a6c11109020f6c1e7814d0d5a30820e6cc2304ae01a401e848113a6141433741c59382114a0d0c3590a21062e58b81fc8223308408883851232307c35281c518450446610818b17c2044445987231836308c61286d714a2163425483688223308c0c581a517c230946108a510d26095c03484a90a9e06e424089d31482112431f8123069e1fd410781670a960a34088863d0c7207e454481d111be19442ad81de831730840d086d7031622cc3918c1b0dfe010c61281b91845062e610818b0d4906e6254877283171b5c6108a51025a1a4c1b382b308fe1e9424080691846095c4e981a10dae12a42a785390086112431f8c1b02460d3c10781670a96) (q (ReplayFast.packedGroup 6 0x4547da8fbf1fa612041e780cb016a3fa4214808b0d0613d41128680822b21ac193905120c204b482e904d207a40e2083c029020e149c09a899d03f103ae084806d17c2008c610802b0fde04fc8348ff51db2306c27c8ead1bb2073c00585fb1ec60e9c3ca90491c9a049c17e80eb07be0f6c81c9093022a0df4530811c822b424c6ec81cf1c9a049c17e875518422e7c8348c1b09f23ab400585fb1ec60e9c5df8031207219b41be805913f21b6418640eb9f96008c084806d17c23ed476c8c1b09f23ab46ec81cf001617ec7b183a70056307c2708f770c0e0f94726812705fa04e4510890114a63f5c30781a50a9e1d548348ff50f2a23fc0758023021201b45f088ff08c6032c24082691f963ed476c8c1b09f23ab46ec81cf001617ec7b183a7184200ac60f84e11eee181c1f28e4d024e0bf409c8a211202294c7eb860f034a14943f7813f1fea1e5482484a9010a19b42b3857100b2086c36c8fed1b8a21e4171832d109218647b586571f7e3f4c7f4886b064e4144830812d20ba413481e903881d7424c0508dc505c621247b5817f0f42398454f40a182e20452036cc211bb2073c60d80a11cc239a423482fd1ec613e4756800b0bf6008c82481090fde3b640329069183e3ddc81c84e102323fd409f848101960acc228844b0c820e140369093048210b412581cc80db1fbc5df8b9f0aaa2a8c44c8027010a1a1403982bd06b21a2c35e85cb00da204407588d482331fbc5df8b9f0aaa2a8c06f88991372293c215882706b21a1415e868b0b76172c0368811032e03ae3d5880c8143308476c8c1b09f23ab46ec81cf001617ec7b183a71c9a049c17e813914420dfc01181a50a4a153c3aa879502122efc82487ef1f962e7c2aa9069207212bc19a853f0886159c2b88059183e3ddc3e784e112022a9c05087cf02121fbc5cf854f034a008c49489b9149e120421e83db05e6032c0f58461012a046c0a08143023213f420f40a19fea04fc1598fb511fe294c32084631fae086c3078fed0be621e430c882b0d8e424c04280a1060a21246e28f6b1cc2195c54f87a101d5080660d810903cb2efc3f78929184107366e289e103d907166e289e082ff3f2c32b834f14d504fe24080cb016a306c82c905b13fe0f24294852b027e20cc14a8257086d057e7b58656828f309434b891682130424611411d9b8a0b8a084c54f184a12a407e8665071a0fb2057c34f139d028609389f91cc22962027c257116a0e540a34023984607246108023009e0bec0af8109173e308c24083770a9a19bc48382c3095e12b41c884cf07be0cf41398c1a8047013c17d8c150052008c3f786cb113616042188c1b18421fbc60a84bf0d96226c3498b9f14c2135c159859718460a642868911092a153449f89310e1e16e41ac835b040208142f8847d023a0282011cc21009e0bec26b802309ae0bec1b482408047306c18580a9015e308c0d28c150d26226c18a80a90566135c5cf84810fde153448381c506b215542f883e70836047406d82b900460eac32885b8823b3054530869311360a640a58943042a124a084cc150d96226c3568006809f308c02781090b2e3082084c04f07060bec0af8c210902305431c8a6100560a6460f857901ef306c1858c150c721fbc44d8693173e298426b82990662265c06d81f913aa1d9c0bf8473052d02be60a863914c20a640138c150c72306c3f7889b173e265c0578359112a17c4152404f85f6013c08480f71841042661087ef182a1b2c44d85810d261c441a340f7982a226c003404f85f6013c6108c151136001a027c04f1841027e2e88108809f305417d83831836073405484810a9e06943f78b9f09ae0acc4db809f01b6009c367836506b2121c2f883e7055e008c1a98651009e091c2dc409f982a057c1c18c1b013e073444d8693062a41a453084e11db2370c11c8e4d057607947b1811d14420dfc7bb8901154e1d547fa8fcb029639844f8830f0c1603dc7b58f810d360d3c43c832d1f6a3efc7e98fe910d6231c4849092839b069446c409f8a9e307c04f84ad03990e0e1c18c20872314243b286648707308c17d84d706d2090460a889b0056307c19883830fa6037c0034383982a226c356800686d30bec0428c1514c22e7c349868885f7069461282fb18460e2c1c683ec85f706e4611415f82be30943f786a51841057e0af89791841057e7308c23182a057c34f81ea82bf1d546e182391cd223d4726830f13f20bf448390950a9e0da460f8f771db206947b190690f5e06e4824854f182a1b5c610889b0d26244452a814b1f6a13840d28dc30472002c0af903905f61d4c21486510b710bee7e589230bf2288418e860707ca24045298fd70c1e0bec34d8f81008629720afcc1509860fc4102815f0c7a16e21b4c369184a1fbc3528c2086d3308c0f041a78eae1f7c0d3434f9f9618c41a78fd686c73f2c3078fd71f6a02da1a7c3b3096a0f521a4cdef0e9237b219ec0a9090225ca18ac48101520c2c05385c701b60d1a17fcb1f0a56000a17dcfcb1f7e18c42e242df9836307c82d881507e2263c148897514e22b6456f87c685ab1204447420d9eee307c2df820c85670f6c1ef8452854b061c14742958196138a127c8090b3508d64e088a284433db47c0834881df3b141528ec2803303640708466802f005c00c80ee841b) (ReplayFast.packedGroup 6 0x5ac06140df90f20f0205cc3851842308c0d288d9183e032c0118c1b178e1f8c44c8291173e2f745eb833101be0a3c24080b901c21db434a8143025621cc034831881730ddc4d88b9f06e6306c3f18bc70062037c60f8331070a0d5c14a8a6f1406282c08781f90c5e1afc599857b0de602e42b18c31043e191c0c54295983e0d5c1c288fd0ad20752148cc23184a0e341c580ce851f21f41308678842f40e461182170ec213440ed830907ea086e30e821b075e4122145c87109a240f43b04289a07a085a138cf77183e138430341039ec6040a134c2051fa617cc100824f8c3221e40f5867d04970be4830823e848f1bc4120c5f310f2186433e81eb20c20c2411fc4d103d108d67f4831e84670c9c30d4225864e414a10dc82b0c35085e4159052842b3f647f742059fae183a100cfd71fdd002e00585fa83db002c2fc41eba12617b20f4d0930bdd079684a85ec83b742542f741cd88ca28d422840b983d202e2083c679020d06860d08c24801f003c19e41c7834a150a087c10f1841034e0698c228363124460e41ab82a21312075c6d301d5065e21c8c14830b0a3c60d41638466058a0c1c4a7030505fe373828882bf03041384111822208320a8c2bb05c5051624084408287306c5e38184819f022c06741418a9e18fc26e413f8522054209ec1b1143d04b61f2860c823f3d8c0af411d85221b7208dcc1f14fe0e3a08ccc251782146a08acc1b178e0a0c2af41039ed6195c7df40f79636031205cc1c71835028660d8ead09f20fda017c5210e821522011cc23023203dc6108023036e00bc05c80a1022a306a05cc0b9095a12ac08d802301ee035c0db8103090200bc08e8c1f023202e4610802308ee12bc08f851103fe246c44185050a4e01a42c4410398360cf4339829d020500be01180f7017212ac65680d7036e00bc08c80230172308423b84af0a22218c003402f9836193c01c838d005e204c0f3853a81ef308c61080f70b2e3054610817101ee1b2c05c8cad0d26226c01189110b61047e5cf80df042d047601181b711b103de05c84ab02323084240811d00ca307c60a86ad01ee0cc406f87d2823b008c05c8cad18423054349889b05ba05c448885b0823702e408c87ef18421a942548c22823302e461284a91845045616c80d70cf504361c5813c821315142b3853e8207120422587770716040c14540b9804602e407284d281f726e436640b981723082075c79f0c5502e60118c2301ca306c07580b9060606dc07e83cd0a8d02e60328c1f0172305406f86ad06621f4a075c023036e308c2a780e50cda1dd407e838d1556151a05cc0230a46308a02bc49712f5008e0118057184602e206ed0491f9622ac2fa886b207a41343b084d107ea0c244f184cd20ba189482c905b05fe0c9205cc0fd0a9e06941dc816105ce05c4097863f007204341fd81e703ad027e065848102820c2c51e83db127a11dc04f846301f61a5c1c5823f097202e2057cf63183e3ddc270861e80af069402b8543184501b642c800680af042460d806d00ae3084050c0df046a019460f875b0e4d015e61180570212155c0d28023121e2f84483820080af30846118109183601b40d280dd1fea3b643aa87ef11661dac82480230a9e1394001802b0142306c036845502121fbc459876b004606940158bbf183e10242a7847703aa1a1c02b8a7b12ea2a243e780af010a2e7c60d88b3177e1fbc0288721000e093c23040af94e219240138c1b177e22cc3f7876b0812002411a8b9f0aaa0bd4218835915da227408f81ab0b5e1bcc35f870903b615ba050c1152126306c27c8ead1c9a1f8400585fb1ec60e9c22a87ef11661dac2338f770c0e153c83480dd1fea3f2c0658fb507ca182c07583d101423714730825f061e0bf44fc8139109228842df8f6b0cae02ba075cc1f0662153c60d8235173e22cc5df87ef006209cc0ea8687154a0d6402b88bd01d618a208ad093183e00247bb8c1b20d22e7c7b184f91d5a39343f0800b0bf611543f788b30ed6119c5df8ed9085e097c2aa82411b8a0bf481c84af0dbe246c0ea84311cc2227418782df13f210b2083c85f000d03ae42f800681bb2efc3f78be102ee24a460f8329184501b60848c1b004601b41f08be108ae0792036cc231ec6306c27c8ead1bb2073c00585fb0046042482487ef1db201b45f08ff520d204fc24080cb18422e7c0158c1f1eee138407580df01ba0f7c1ed82732072424c08e811881bb306c08480eb01be008c0368be1184200ac60f833109c23ddc24087ef027e41a47fa8f6309f23ab46ec81cf001617ec8248ed9079e0e1408a90932072041c4e087c90cf2046c6e280dd11ea0bf421681ed1cc22782083cc1b004604240368be1184203ac08a9039212612041e7838511fe037c0158c1f066213847bb80cb0fde04fc8348ff51ec613e47568dd9039e002c2fd90491db204643e98106823b0cc43f786930fa629842448145026a02ac178867906b21e9c08dc0290da104666e280dd11ea0bf421681ed1cc2278208ac023021201b45f08481079e0e1406588ff183603ac06f8fb51db213e47568dd9039e002c2fd8f63074e30840158c1f09c23ddc30383e506621fbc09f8ff520923f2c01380851cc239a423482fd027228844808a531fae183c0838dc513c207b44248f6b0cae0d3c43c832d0c32)))) (q (q (ReplayFast.packedGroup 6 0x1d241ac81f903fa047c37e8e4d0315006e5f08ff520d2006a01bcfb5183204dc610801d09020cc460a8a610f0a308c07e803f0a9e06943aa817117c23fd48348bd717ba18ec3328391095a0f7c14e850f03fe003c47380610066306c31e8bbf04e6029401b8c1b10c61bd44cb80ab03f21e0c20a40379db205ec00d802f13fe13cc175803682f730547f08753085227c44f586510432052a00ecc1514c2308c2a781a509522ddc5bc8b6516da1a7c062890903aa1a1c24e801d02f6306c4f481fc852f0394362422f8c7a18e431a8a4303a1006e09b84e11eee370c11c8e9904f63d8c1d3860707ca30647568147144202bc60d8dd9209240e460a80b91f7e047c73080a11d423adc00d419f870a1a1c3b2850882470c0c07281b70f0a24f4254822f07b61fb439b810905ee2a042e082db041e275c0fc812300d203aa0a3cdd91b8608e474c80cd182a0654330814700da03bc4ee4183833e060a067c111019d09a66e182391cc202820b5c229182a29840b588cc800740e410285f318463f4c134821510f2000a039c24b0f1101be81c82050be64124039405b80de016a14ac3a304490a4635b81fc851f0e6460a428b81ca134a039cfbf00e5005e7e980170ff9051e11c8e99019a0654330814700d9054604c804a824f3a646ec81271d423ab475b8c1b1b8608e40668195182a19141a5815105d1062e74c8dd9024e3a8475b8dc303161e2419f80051302140c174423f9d3228ec11f418b824e3a846e18c151d6e1e2419f80ef031504de60c8c1f184600fe1c084c8806f1e2c09b803f006e09b213dc0cd03d9016e02d83d2849f3054530868f0e5601c210cc2eb113e074a0b5c62d12620d741d140c3a072308c523862110f221c433e903d0c3a1d8406140038cfa416482d861d0a562c7c0f5800302d60be2067cf6b0de23e0443c869b1426033a04fc0c10ffe0e7a039cfd3013e291c039404b984605c402541ad984612a406980c50132153c0b885ab045e06b416b804a805b3d8c7e590491f6a308481c8c231b86305418784831ed602dc1b1839304322934016885d0692140c1274261835a0b5c163409fa0923f7c3a984eb0e0e027a067c60d10e217cc067413182620fc2125c24b1841097674c87530852092c24641439d32370c18789f302863052127c9ff13e2091a125c0ef0ef2000a10cd0491f9640e410c8c22848330941588683037108fe3228471069508d67e58fbf1fa6412481c8c2314ea17d433e861d03d60be40f484d120c21d8482c905b207a14ac58f8003046908661a78fbf1fa60862119cfcb069e08141204131902a00bc098827b14b62664537856a844b175c2e48486819f40f406742198be621e433e861d048207ac82c905b061214ac58f81e900060a2a10bc4eb017105461a4865e8037120c0a887890646006c1a4849a83570d5c28e81fc828709740768142819f089411980ce8317132c174416b851607a20a8c4830f120c8c0a3c5031301050e74c890d0cbe00b209ecc25178204f209fcc251782236a09ec9b10a3d04ae7da80ae823b307c53f811c82533ddc7b18901023e04a205ac481016903ee52c830f1bb203ec6e241299ed60d8c1a78240818707ac061407390f219f430688710be640f430e904d20c601ca08cc4250432137a08ac29b03f9043e370870081cf13841d9405f80be308461180e7183e069409440e780be008c61089ad021e039c4848c22821f30945f0845281cf008c02f8c211836039c61184a9034a06e41c5838d088a0de2073c0e7135a2e7c169882281bf18345238311049d033e0f5824a818708fc17c40b98c1a291c12040a18eaa19da04fd03918463f4c10a8879042e19f481e861d10e207947f08309143a076c1e487ac80e7079403940199fa600643fe406d8eaa04f202fcc23004601b461082ed0392153c02f87ef177a26c45cf8031005619943368c1f070a0c4c47e895f0236041412c896080bf0694611805f184a051c0dc407381420c22036c0cb00e601b402f8c2307ba04344ea883a80e7008c1fc806d80e601b40118c25177a308428d80cb09021422039c05f18460e341c5812e80db0f6c61180cb00be2a6c240809f133d017e611802b0046306c3f18c23034a153c039802318362f1c3f1806d1846307c53f805f11660e1409f8ae703aa12a40598c2080e706e433284af01663082036cc1b0046032c0368c21023201cc49e40a189a2076a039cc2300da306c0118c210232241c254802b178e1f8c1c2807303aa19b402c87cf014226c45cf805114ee0fbc2038a07024902866118c2100da306c011811907160e340674073871a0e2c0368c1b0046308408c87e301420ed4013826106b2107403940a180463084611806d183604641c6838b019d01b60118c1b178e1f8c6118c2100da02844d88b9f006219942a740a180da032c49e8c2480db008c61084eb1846069446c8c1f11fa3ddc7568c1b09f237640e7800b0f2a2f1c3f190691fea40e41c283771ec6138405c8e4d0eaa0724093904905fa04e43008607018626c45cf8bdd17ae01b4018811503aa15a42b18a6f00523ed46e28e61000e0f940a885df0356218c44980a105de3b6409880af1ed62a7c30686570f4217cc7df86210c32291c43880de8187308c05c854f034a309425482f3021219b42b88a3d07b6116c4ac878f10ce) (q (ReplayFast.packedGroup 6 0x154473080fa805b370c11c8e9904f63d8c00f802511823b641d380cd1c9a0aec0ca8a2106fe3064611803b1f6a0f947e580371d421d5461080050f0a41240168511015e3984834830f0906047c7df80031fea010c31d403b806e04dc6108331000a30643c28c1500761b4c367802e8077305460c8785026e053c7fa8c2109d600dc6e182391d3209ec7b1801f004a230476c83a7019a393415d819514420dfc7508c23000a1d540b08331209240e401d8c190f0a30845de8037003e308c00281610416201c31f863b090d00ee730830f09063dac1c984c7007615442f481890c1a17cc02783a303fe3ed47df8c2320d2012c3d080c2809f13ac5de8c23090e12bc834866d0ae61e847e08fb50185012e2b9838100ce12ac143403b93622ef447e8c230a9e05c43fd85110342222c13c8851095e246c5ca8b8f03aa1c7427789c50f9e23dc1ab839514fa15f201bc01f1212308a012cc191846007c0b0830b026e308419880050f0a3d8c6e182391d32033460a8639113e01944cb8f7711823b6402580251d5e06fc5108901007604dc2708c190f0a01947bb8dc304723a6413d8f6311823b641d38607154e308c0258c150c72227c4cb840f06622984824814f09d63fd473080a11d423adc3c4811f01ce00dc46087850cf241a460a889f2072167c0fb843f07461e9c12483f101723ed47df403b890202a4007829d007601360b0800f053a12043c28c150c72227c4cb830b11ba2ad427981f7087e025433f83a30f4e2a0400980eb107614140348343013a10ea025c1a5182a1e1444f8161004e089c07e828d11ba143c05183e90cb900ee06d86d3133e0e8c1ac8225007606140bc84e6806f1b4c017c3a31281009660a8639113e265c19887fb0342081c48d80eb00d20d9200fcc21006e30643c28c1b0ff600145df801f090e308c834813709c23d8c6e182391d3209ec75681470c0200b47bb86071c9a049c4808aa7034a1d540178dd9207218ec07e838d052e3b640c58f6b023e0d8c1a783111cc2050c3d08fb50469007e60c8037034a308c2a78171005e12043c28c150b5612a406283db09de026400f82eb009600942c7805a803f30640028c21026e306c01780371846153c3c280270902069425480c51f6a40e42708f631b8608e474c827b1d5a051c300802d1eee181c726812712022a9c0d68ed903160d8c7b5811f069e0c448248fcb0eaa37643fd8e6102861e8453a867d0c3a05c42d584ef0132160483480fd0372095c06e8339071a1a0c7fa8341089201540ac865103a2007c026403798321e1460d87fb026e30841988c1514c200146118639113e07cc33c820704c6069401b8027132607da01bc1a1017a07fc20180fd0a8d00be6118c190f0a00146108c1b005a1fec5df8c1514c204dc47e8279060200dc60d813718321e146108005005e04dc60c878518420cc460a8c1b06021fec0028207113e18e40a78c23004e237427981f7012a12041ed83fd024500de0b8854f034a00dc0d08487027a246c369862d095e269c51b81d50e3a1f3c04c8a77138a23dc54a81fd00ee084c1758024806f0694611854f0f0a26c447e802d177e2984254869f018a173434389c514ee0e1c47489ca805f0cc460a83010ff6081c33c8337113e18e453081a1027a246c3698197171e27bc4a781a5112222bc027402d8ff62efc1c082ab091e121a002c13718420cc46118c190f0a00fc7bb80fd17c23fd4834904909c23d8c81c8dc304723a6413d80cd182a00747da800501b60b743e98ed9041e0e9c30383e5005e305460c8785026e308419880050fa6083c43e8ccf01b6120461180fd0a9e06945eb83ff02be064400d802d001e20ec4cf829d00f2067c04a897b0e8605bc3af402d98321e145eb8c15026e308419880050fa60ffc43e815f003606443c18bbf10e6338c0ae802d183212043c2800501b6305409b8c2106621f4c3c1887306e202ac09a8ce3177e05741ff887d02be064436786d306b2333c00e8a611846153c0d283fb0d320a8c0f782cb04e615dc31a87490d5e161421989ef057e1f041d4402f98363abc0df840f0616003c23980a71442023c33f80af13fe261c05c8fbf023e1e2475b8e6101423a82016c38512f5006e0c881d90f820afc2f2846e800b3ed460c8137184200742408331182a29846118785007e3ddc07e854f034a05c45f08ff520d2338c82484e11ec640e46e182391d3209ec0668037071a0a5c76c83a70c0e0f940028c19034a1e1461180fd006e0e3414b8ed9070a04dc610801d09020cc460a8a610a9e05c45eb8bdd003602a40b0883b0a1e0a741058079020204d4083809500d201c426087430e921d2c3a681f907fe057c211819103f9006e7da813709c2308c60c803f1eee370c11c8e9904f63d8c1d3860707ca3054530875502e22f847fa906917ae2f746ec8ead028e288400d905920b62054017822f163629b4038858300da1a3c44f88971d4204c47268e610059006e60c8ead028e288409b84e11eee370c11c8e9904f63d8c1d3860707ca30545308be11fea41a45eb8bdd1bb2412481c801b09d6092c24581290f12062c75b8e4d1d4218e41cd8a6d00d9001660d8eaf037e0c2c0548161107611cc510850f053a082c03c81010042023c33f80af026a041c04a806913fe261c0fd80b900e213040028fbf0e86) (ReplayFast.packedGroup 6 0xb460c8023003e307c01988fd004a009c60a802918362f040d2889b184612a42a781d50d0e0e3c2b18a7d14de26341ab84a500ee088c0c0873f03320e5407b821e806730640e48c22805f30845308166800b18d4002402d8dd63062015c5b5123900961588c228043305400d8c2114c21a4c60d87e3178e04942ce8a09140e15d200fc0210036007c61187ef182a226c3598329070206f422e88310afd007e611801f0b9211ea010c23b003f3054610801b003e008426b8c1b0fd22e7c042802506020872012c0231831008660e86b31845007e1588c228037006c61280031832241c611401b826e308c60c80030036008461081770aba0ddc33282c3095a007a010c231095a069428982c3183a008416b80e903e20dea010c377183a0984074877b0e35006e60c800318460ddc1e18c151832000c01e8c2114c206940128c230aba05c400d813706620084022802b095e12a425584ad0a0a1444287820b183611cc051802d1832000c01e802b095e308400d8025184612a42888c1b1f6a3a646e180211c9a0aec7508239019a0654206827b063a12b4255806704e20f9475788c11db2062c7bb81110a0a082c0d2855d02e2011409b833120921d5481c8c15029e26c42758bbd005e3fd405284870da639840b5830f054215444ff82211f7e41a406f402d89020a740fa846d052601a404a8225100a0e8c3e987a70c5a1b4442d85868057000c1188c18804304dc60c8003007a308419880250036308c60a8639113e265c483867904c600cc25784ab095a1414288850f1836230423980a3053e00842888c15066218e444f8997005e1b4c015402189020a74016802108b21b4c14a40339832000c118402d860e00ae0268c1a804b30640018c2300362f8433782c3095a007e1bb850f099e145c1cb401b8f0a3062001cc191846000c0e4400f8942060c13a83e902810016396801c8007006c60a800318321e1436580051836308c0b08f631b8608e474c827b019a06fc300830b081e3abc0078c25209204dc270903909020f641ee848501520a746108fb50972143c2028f7700c200cc53081770c7a181c09d8ff50faa0f94399850b09e60bac20c81710a9e230409981d31d423b644c38209081a3adc0578789023e3efc00e83f120d202e200ec6490551006e2408c15000630643c286cb000a306c61181611ec6370c11c8e9904f603340df8601081e3abc0078c25209204dc270903920d2308401581771eee3fd43038fb507ca05c40d2854f01fa0a2c127850f1db209a42258a211d420e3431f8901015e3adc2398789012e3dac08f83c91f7e085c1194005801e309400283df18321e1483487fb182a000c3658137001213847b190391846370c11c8e9904f603341ec83dd090a30847da84b91eee05dc198826b1fea05c43aa854f049e007472682e105763a840ca86010c0e0f9400d84af06b218ec2e6853f0d0e07fc32585ff086a18fc2b8858b1cc20a5c0838fcb061e3b6421888510bc208fc24188a5048a203c08c86ef019d006e09b8003184a00746118bbf182a09ac0b8833114c21fec45986cb18320d4416081e3020e17fc4c181f90caa0ffc3c185530c7a064400d83a9077e27bc148401d982a09ac1988a610ff6002431c875b0cf20ef419b835903f21cc439783ff0dfa2342002c481001e309460c87850ff6000c4598c150d9604dc611801f095e32b425584ad0a1e00b40b881a511b2001400e8c2102ee2984198826b0a22093c225810717ae18fc2ff898300f207e432a809507fe1e0c2a9863d0d6e064400d81aa803b30640d28c2302e204dc240801f095612b4287802d195a12bc0078c250f0a1fec00188b3182a1b2c610833104d61444127810717ae17fc20081f912f60ffc3c1801b0aa500162878785116630543ad800505160ec4610879d066209ac0fc40058f0a1d6c0d28481005a1fec4598401000a1a641c68297182a227c31c88b30d96188c1d881cd06cd00165df8c150d9622cc3fd889f0eb6100400e8481005a06cc0128479000a142c0e68622805b0e1448c844a803f12048348c15000630643c286cb001e412409b84e11ec640e46118dc304723a6413d80cd02e207540ef80fd0cda06942a78f770cca1a1c1c682971db209a41d38ea1032a181c5108901154e00b418580a902c219a423980430a1e30847da8837012e3fd4530824f015e02541e4828f0d6e01c400f870d13e2162c3068fcb048d00b676c81a51846153c34381d502e230943fd88b3182a1b2c5df904920723ab475b802d184205dc12780591fea1f3c36483f1006e04a43c480ef135100de1b0811c805b30543ad83b108021ec402b8c20804b25d460a838519e20a9c3868713134a11e200ecc1513120d5c23c8157068d001660a88f311f211e4002850b14d20b52007cc231832003c00e401f80ba281200ec4a905621a0c332854e801f308c0078c150006306409b87850d96308c2d584a9184206942a789930372007406280d30d06188c3268150801f242460d40058eb62f841b680c10c25000e6118c19000606941204003805a306400f802511823b647268eaf0316370c11c8e99019a0aec0ca8a211ec63dac1c98c2302c200ec0078fb5016e09ec1d3837f07ca0d8c7e580370eaa30840029049026e40e4834804b023e0d3c7df8311000608d47fa87a11232))) (q (ReplayFast.packedGroup 6 0x32c60d878f05ca0ab42d685af015622cc09a4035800228f2012c87109d601c2010c9091845004e0428210801f016c2a683350a5900060008785183100060008c18800700d40c94001800206941208c228003006c02682e7034a2f8401c8021183630844dc80130b6a010c6118003004a05c42a7859504ee0524328800109e2075c40383a300ca244c07880f90cf2307c0078a4480273084026801b0042306c17381a51846000c00981710a9e321413684f1012607ec0a4816d00ca03c407c8c1f02ee2912021c229044e0ada010cc2117c226e40218c2300ba12bc010866d02ee2072010c4810036032c4dc8be10086017425787fb177e147c2da8c230a9e01340b884ef0f9e069417388430e3a026405a81fb0ca205240b68075018e01940258aa3012a03e460f8827026a293c48c86ff015600844ae851902fe0682021c03900360b9c021847702ee077c60f404388ae022c2358051056a308c02f817103c21a7c0108c1f132201ec06580b5184606940fd8163050900e61e6801a804b006c02682e71846000c0b8854f107613c404889128027006c02682e71846000c0b8854f09e201aa001cc230006006c04781bb071a12ac256869d0f26153c0b882e70072075c29d81e71831000e00d8c230a9e05c4044800300360fcc02f8c25184602645f08595100a30840ce854f066201b41d18481015207fc021801309ee021c05684171216175c27f80248007307c03180130712307c00183b918460e0404081af09fe0d0a040cc230a9e0e0429c4025804a0292009c01b07e6017c6128c2301322f842ca8805045230840ce8453149e16d417387cf01020cac04687b309f6004c00d82e707e6017c6128be118460264610819d08a616541148a4f0b6a1f3c3d984fb0656153c04b81af0a6a09f413f809d0702009204ec2c508fa0d12009cc1f0bc601b424080130152105c13f85348133308c2a7817103461c7204bc3b90035023e00d8c2307721412031c3810376018a009c091002500b660f84e11eee3d8c7e58901025600b2011c9b10046035c151408581fe101203ecc1b178e0d7c03e407f80de055460c405d984a2efc160404d80ba0132005c00b03da13e474c80cc80f3032c09040739ec63ddc7e58fb5015e00a42f98619005e0c240f480370cfa21e43788073002d01de2a7879680e33f2c438824d04ba05d200dc04d0035017e062809901a5017602e805f183901be00d804d809a1e1460c404d804601346128c21184626c40018bbd0fde2e7c018866f1831013660c800306ee0a04611403b806e013401d40178eb23f2c00b406d949e271c413825a80bb017460c40198e6a045200bc01901c2005a034c6a917821bda00bcfcb1f6a30843788201002e27c200ccfb5016e1d647da8c210de2080400c844c80cf2964029405d836e017c1644011948e004410a405b89522212011cc190036008c3c2405994621874017830903d200ec81c874e80af1e2411b805280ab21e433e803680a7038c027c1a908260cfa015ceaf1836103c0054027804e235c015404d875e41243a7404b984a02f404f40458472028460c403d9832073c167403ba0c623ba01bd06111dd00ce83481e4805f41a40f5402d954e0812015c3cb040900a61f28204804f0f2c3064025895e14e2010c0530005003e490810e800f283c5378a5b0931000e0018027044e30940128bbd0042003c60f801b000608a460a8c2101660cc40038aa50fa5009e001802718463064254854f0d061992013cc1b004a305400d8003045230946108a61027e308c38c84af0a9e094c12884ee804b008400d8023183100863c28c18801f306424240039832008401280030046003c60a86cf184a1b4c1ac87ef177a236c61040259832000c0108023001e30945de8c21000f30944d88007111900863c28c18803f11f4432400f9846009400d801f001e3064011802703be307c015802116ee2db447e854f034a07540c740218042245c6114021982a006c60c801f004e00ac014800f004a308c0ef8c1f0046306c3f18bc7024a0a0c353886f10e6130412c8c19004e006c012801f0042008a003cc1511361ab4003402b98460722013c4a91845009660a801b003e226c0158025005a007c0138024805b3054610802f0d2629840a540259846245c60d801f0036308c61084d7182a2984349802b0952226c60c814d183e00cc6118fb51ec63ab46e182390036306c27c800b1832398405082fd02721804007801f095230840a68c1f09c23ddc30383e50fc6305453086930056226c06d86d710e6220c3658ff51db2376451080af004a308c254836e804b2f1c35d8025069218d419183c70b0a21243a4811f20d201bc23d8481005900ce14c814b068e00942a781a502fa056c3438033038e308a019c029178e23f40ea87e506660cec49a8386805b01fc09a402b80463062012cc21069a298434986b503fa00ac1f5401f8dd63062007cc15003600b444d8025003e307c60c8023034a00cc0078029004e23f401d8c2301fa0a3411e84a904160fa40ea8259071e18b428780368077305400d802d004a30640078023003e307c01481a5184612a42a781d50d0e158c4c7802e806f28641688828801f00cc60c800f184500ce00d802d1832008c012801f183e306c5e0803311fa00dc61184a903aa271406240378036) (q (ReplayFast.packedGroup 6 0x19c3ac819b004e17cc610801b009a00047fa8ed91f6a040c008887900b200943bb808f1fa500266118c19007d000e730801b0196006c00380031846153c01a8c188007308c000800307020034048801e8007006c000800318423b640038e4d0fc2371415d82fd0a2a2884756800b063a0c3c02a8009074a3ed422f8f63016e00a474c8ff5183e3ddc27087590ffa004443c832d2072004c01d84a1115a41243d0867d0436008401b849f13fe1f1448640038056308400d800700aa0f6401183df0006307460d808300f616d40188fb50032004c1bb81170821000e00188a9001a3ed4009400380061582015c01b00021dda011c01b005a045c2b0401980020e0423e844e802740e460e80011fea3b640038e4d0fc2371415d82fd0a2a2884756800b063a0c3c02a8009074a3d8c05b80290be6306c03d8c1f1eee13843ac87fd002221e401d81d5115a00943d08fd31f9623f40098033183e20e4082811b0c9201ba009c3170eaa3062004ce99000e393415d8ed918321d540294007983a30840038c1f00ca3062003c0091bb23ab460c804d1d32001c3608e610079001e60c804d1d3200640048ed90f121f1425b81a7009e00bc00c8c19009a3a6476c8789096e1f1460d8ec51d86211c75680091bb2073c00580cd0642288418e8c1d1842019413884e901de00ac009802300023fd4041807b184640e446180690392126c8248633007201cc5308301000e30c45a5839b0f4e246c3c18040805f398403a402b803230840048c1b1db23ab4024802b1d321b043c48057183201ec60e80830116010c04584af005d010e7308c1d00ea227c03883070da60212017c79d0f3e010c04085b500d202644c040199846307400c8c1f1842019460c401980aa306400d8009019602d400d9039183601ec60e808300020024610803909c23ed40328f771ec61d643fe8ead1bb2073c0058ed9074e181c0e4904902e2153c17384f11d3203347fa89ff00321454510820d005200ba01cc01b034a153c0b882e708be0ddc02e8047018e01e4328832f075a026c04484ed0b6a00c2015cdd91cc200f200ccdd91cc200f2004c00918361e0c60e8c1b003222cc041807b0e2e12ea00ccc1b183a00243ce88b30106140402f87be80133074004875b012e307a004c09d0036308c00080090bee034406a85991831002675680511b8a08e40058ed91ec60e9c2708c1d1842016c0219039183622cc0008ff5010601ec0048c1d184200640328c1880333074610805b0086306c459808300f6025436d80390b960edc351825504ce004c0c683e30032306c60e8c2100b6004c1f18c23094201ec31b8c1915ea2be4578856d12ea02341c289ef13da1dbc4a3401983fa23cc4728ae315e216444f5808c801341240438c190012012c031806503f222f474c8f770072172c12a80cd0c0e0f8c7308045032a1b04510802b0c6e024c53f801911fa0774374409380e6416c56a8092813b307c04bcc1d1842019460c40959842012c0fc4093983e192482c905b102a2c6c56f86150ac900ae60f9039184200047fa8ed907e200ac0394051983a306c60c8c2100ca01440258c1e81230c6c00d408f90d2215409a401d80660072007c033001d012e019804a80a300cc028407b806601ea039c03300e500ae019802a80b300cc02c4071806601c2035c03300d500260198008811b00cc1a8405f8066017a02ec03300b9016e019805a808700cc021408b8066121a043c03308023092020c0330081021601986a0810700cc1b540238066008a009c03300250206019851e804f009c6104075838a3052017c02f0023004461040679cc200f47268c191cc21d54033403ba072308c144821b00760082037cc1b00f60dac1b0802a805300a446b812c80db07246114069803613d46114063809a306202ac04d183101260268c18805b0b9c0b28820802f3ddc7b1802d002e00be2f9802e806701bc00083db09020f3c1c6838b00da308a017c61900aa0082015c83914fe01a2003c0e101b2001a010c021006600ba005c00b0055007600e804d1831007660c80bd017602fc32581ff14fe23f4611801b10720d543ad891b071e0b9c0b881d50a9e19542578505009202940c9865900ea018a00ccc1f14fe23f407686490c6e02041c7801d16960062040c15314de020a028cc1d116601ac33c805080430084184407f9cc230640268e99059900860f4802103b5003e0078c2480f72efc612406980d23092019c021006501d60838c2480e306c4612406d80420fb2035c26b1849018e1328c2480130024612405f82be309202ec10b1849016e19b8c2480a30ec4612404b86623092021c7c9184901061ba8c2480472f5c612401397ba3092007c0010086308c01180e50082008400d8051056e30640db80650966307c60d8bbf0a22012c00783fb095e2a8c2b6826f072e119400988b30eb622f40fc840104aa199c1338357159e2bb44f789eb02e60ea2009c2d9060622ec116822b0c7e004a028c01b0ff6306c2598c188087006c1c5838d083a3062020c01b18322f84440887710c6090c181810d03860f32009c397021a004a01ccc1b11661a8c2cd40358082072a010c06f07b6308c01a84810002306402685ab0952022c0108c1b00fe30743fd8bbf079e1a042318683036a05a44d182030e52111c0c385c10212) (ReplayFast.packedGroup 3 0x306461180010006006c065810d07720584097863f080a01841cb80ff0289000e00d80050006306420e80150002006c0648481021a0a7400386810e362a5a003c0f300350016610801b000607046118617001e1e1460c40038036000c75680071c9a1f840058c1d00023fd476c8c1b184640e460c807f04be013403681a50a2a3a642a7904914420c7417381710bd601dc03486c101ea02c451c8f63022608241bf8009183e3ddc2708901001a001461084c30936012c03587890eb2066c00b801d00f9003600d8c19009a0b9c0d285eb1ec63ddc4808c1f09c23a647308e4d00023fd476c8dd914b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49000002000000040000000000004000800089000000020200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49000002000000040000000000004000800089000000020200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49000002000000040000000000004000800089000000020200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 84, 87, 91, 107, 122, 174, 205, 228, 231, 234] 0x49000002000000040000000000004000800089000000020200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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

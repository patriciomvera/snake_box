import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14267d284)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1da374688cd)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x15687c)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x107145) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16e2644b893) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15b6af292)) (leaf 0x15e29c4782f)) (.fork (leaf 0xc217c2d81f) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ba35462855)) (.fork (leaf 0x19224444809) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21b42682d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14ce92522)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d21e434867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1b627c4d893) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1696cb594)) (leaf 0x1762d459833)) (.fork (leaf 0xe619431823) (leaf 0xda19426845))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1151c7)) (.fork (leaf 0x1021c437851) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844f899) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 41 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 48 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x147e88288)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xb215c2a849) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1a233c6384f)) (.fork (leaf 0xee19c2b837) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x63e)) (leaf 0x1722dc54839)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1722844c889) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x161ebc296)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1021842f85d) (leaf 0xda19416825))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2744888d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x120810))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x153ea028e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xba16c2a81d) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1528f4)) (leaf 0x1ea2d452895)) (.fork (leaf 0xea1a432825) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be36c698cb)) (.fork (leaf 0x16625c49883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b6334658c3)) (.fork (leaf 0xe618c29833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1da3345686d)) (.fork (leaf 0x1c629c51883) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 43 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(finish h)⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 46 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x145683286)) (leaf 0x1d22a452889)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x112a23))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1dc39857) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xde1a433827) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15e6b5568)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe16c2781f) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c634c61883)) (.fork (leaf 0x10c16d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1d239454869)) (.fork (leaf 0x1be2844f897) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14fe9828c)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x5b036))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1a233c48851)) (.fork (leaf 0x102a03) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21a432829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1422744d895) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x150870)) (leaf 0x17a2d459895)) (.fork (leaf 0xe61ac31823) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23646a899)) (.fork (leaf 0x16224446889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b234464889)) (.fork (leaf 0xf61d439863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 42 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 49 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 45 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x149e8c516)) (leaf 0x1d62bc558a3)) (.fork (leaf 0x1b21642b849) (leaf 0x110a1f))) (.fork (.fork (leaf 0x107131) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd219c32849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2744d81b) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1656c3298)) (leaf 0x1622b454831)) (.fork (leaf 0xd619c32863) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x13e2444788b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10f1c5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x121892))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x157ea8290)) (leaf 0x1de2fc588af)) (.fork (leaf 0xba1542681d) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1b635c69853)) (.fork (leaf 0x12622c41803) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda1ac3284d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1548f8)) (leaf 0x1722dc59897)) (.fork (leaf 0x1ca1d432845) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f636c6985b)) (.fork (leaf 0x1aa2744a893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21d439865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 43 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 47 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1438d6)) (leaf 0x1722a453889)) (.fork (leaf 0x1ae15c29847) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba3346284d)) (.fork (leaf 0xf21dc39857) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x15787e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd219c31847) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e27c4b893) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x15d6b3564)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x11e23445883) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x18e31461883)) (.fork (leaf 0x1da1b43284d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1468dc)) (leaf 0x17a2c45682d)) (.fork (leaf 0x1b61742d81b) (leaf 0x87))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c234467891)) (.fork (leaf 0x1f61ec3983b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf21a432849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023846f8d1)) (.fork (leaf 0x17627c4d81b) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16ced229c)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xe619c31843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x14224447889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d232463889)) (.fork (leaf 0x1021c434831) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844e899) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 49 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 53 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x148e8a512)) (leaf 0x1762b45588b)) (.fork (leaf 0xc21642b849) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e43a869) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1722d44c839)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13e2744d893) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x14c868)) (leaf 0x1822c457831)) (.fork (leaf 0x1021842e851) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19a2744680d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa33462845)) (.fork (leaf 0xde1ac2782f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x155ea4290)) (leaf 0x1622bc5582f)) (.fork (leaf 0xc21742a84d) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1b635469893)) (.fork (leaf 0x2022043f861) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1ca1a432825) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a62cc49883) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d63346588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 43 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 47 3 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x146685286)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc2b837) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2b9)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xde19c31827) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b22644b889) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x14b8e6)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1be17c2b81f) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f63b47586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1478de)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21742d84d) (leaf 0x73066))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1c234466891)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1d2394718c5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1518f2)) (leaf 0x17a2e45a895)) (.fork (leaf 0xea1b434865) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a22c448889) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19e334658c3)) (.fork (leaf 0xea1cc29833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1da394668ad)) (.fork (leaf 0x15629451883) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 42 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14be9051e)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xc21642a849) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe21a433829) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b62744d88b) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x14d86a)) (leaf 0x16e2d459893)) (.fork (leaf 0xe61ac32863) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e27c4888f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae33c638c3)) (.fork (leaf 0x108a0f) (leaf 0xced96242))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4e891) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x159eac292)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x18624c41803) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1ac2682d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2744681d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1558fa)) (leaf 0x1722dc4b837)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d636c6584b)) (.fork (leaf 0xea1cc32855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 44 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 48 4 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x142e7e284)) (leaf 0x15229c52889)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1ea3945a875))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da3446684d)) (.fork (leaf 0x108175) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1887092ac)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xde1a433863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x14a8e4)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xc217c2b81f) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ba3544a855)) (.fork (leaf 0x19226444809) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x202304588a1)) (.fork (leaf 0xfa1b43282d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14d693524)) (leaf 0x1622b45282d)) (.fork (leaf 0x1b61742d84b) (leaf 0x85))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d21a433829) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14e8ec)) (leaf 0x1762dc598a3)) (.fork (leaf 0xd619c31843) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x10413f) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4780f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a232463889)) (.fork (leaf 0x1021c436869) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844f891) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 41 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 44 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x148689510)) (leaf 0x1762b4558a3)) (.fork (leaf 0xb215c2a819) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be3446784f)) (.fork (leaf 0x1021e43b869) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1822e45a839)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1626bd296)) (leaf 0x1622bc54831)) (.fork (leaf 0x1021842f821) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee3646b857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f63ac718cb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x148860)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xba16c2681d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ae35469853)) (.fork (leaf 0x2022043f87d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ba2844e895) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17aeee2a4)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd219422825) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1be36c6989b)) (.fork (leaf 0x16626c49883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d636c668cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1e23bc758af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 43 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 57 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x145e84286)) (leaf 0x1d22c454889)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023e47b8f5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc33837) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x2b5)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xee1bc33863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1422644b889) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x15eeb656a)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xbe15c2781f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15a2444688b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x150e9a28c)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x6a054))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021f43a85d) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x17a2d45683d)) (.fork (leaf 0x104169) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1d6394718a3)) (.fork (leaf 0x17a2844e89b) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1736df2a0)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1ca19431845) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1b23544c859)) (.fork (leaf 0x16228448889) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d236464889)) (.fork (leaf 0xf61d439833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 42 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 49 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 45 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14b68f28a)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x1b21e42c857) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d21a433865) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b62744d893) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x165ec4298)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xce19431843) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee35c63857)) (.fork (leaf 0x19e2444788b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae324638c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1498e2)) (leaf 0x1622bc4782f)) (.fork (leaf 0xfa1742a81d) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1b235469895)) (.fork (leaf 0x18622c41803) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1b43584d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2744a81d) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x181efc2a8)) (leaf 0x1722dc53897)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f636c6589b)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1d439865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 44 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x144e82286)) (leaf 0x1622a452889)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3346284d)) (.fork (leaf 0xf21dc33857) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x18bf102ae)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xee1bc34867) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x15deb4566)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xbe16c2b81f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15623445883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a631c61883)) (.fork (leaf 0x1da1b42682d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14f69728c)) (leaf 0x1da2b45288d)) (.fork (leaf 0x1b616c2984b) (leaf 0x5602c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e234467891)) (.fork (leaf 0x1f61ec3583b) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21e434865) (leaf 0x11a804))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x16fed829e)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1c61cc33863) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1c23646a859)) (.fork (leaf 0x1a224447889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b232462889)) (.fork (leaf 0xf61dc3a873) (leaf 0x123816))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422744c821) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 42 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 49 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 45 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 54 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14968b514)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1b21842c857) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021e43a839) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe21a433865) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x164ec2298)) (leaf 0x1622bc48831)) (.fork (leaf 0x1021842c851) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ca35462845)) (.fork (leaf 0xfe1bc3382f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1d638c5586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x156ea6290)) (leaf 0x1622bc5382f)) (.fork (leaf 0xc21742681d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b635c698c3)) (.fork (leaf 0x2022043e861) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21b43582d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2f45089d) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17e6f52a6)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1ca1d436865) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1b634c6585b)) (.fork (leaf 0x16a2644a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12589a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 43 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 47 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 58 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x144858)) (leaf 0x1762bc568ab)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc33837) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x2bd)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xde19c23827) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1722644a889) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1616bb296)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x10915f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1be3646b857)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1be27c4d897) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x152e9e28e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xba16c2a84d) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1a233448851)) (.fork (leaf 0x1021fc3b86f) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d61bc35863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1d239471865)) (.fork (leaf 0x17a2744d88d) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1776e72a2)) (leaf 0x1722d452895)) (.fork (leaf 0x1ca1b434865) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63746d89b)) (.fork (leaf 0x13625449883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d633c668cb)) (.fork (leaf 0xee1cc29833) (leaf 0x124818))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1da3945686d)) (.fork (leaf 0x1c629451883) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 50 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 46 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14c691520)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xf21642a849) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf21a433849) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b62744d81b) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x168eca592)) (leaf 0x1762d4598a3)) (.fork (leaf 0xd619431823) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1021c43786d) (leaf 0x122814))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844f89d) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15a6ad292)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xc217c2d857) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x13224444809) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe21b43284d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1857032aa)) (leaf 0x16e2cc53897)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16a2744a815) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1a23346288d)) (.fork (leaf 0x1ea1d439855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 44 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 48 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14267d4f8)) (leaf 0x16e2bc53827)) (.fork (leaf 0xbe15c29847) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3446688d)) (.fork (leaf 0x102175) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1568fc)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x109145) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16e27c4c897) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14a864)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xc217c2b84f) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3746a855)) (.fork (leaf 0x15226444809) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1b43284d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14d69328a)) (leaf 0x1622b45288d)) (.fork (leaf 0x1b61742d853) (leaf 0x5))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d21a433849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be35c6789f)) (.fork (leaf 0x17627c4d88b) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14e86c)) (leaf 0x16a2cc51833)) (.fork (leaf 0xe61ac33863) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437831) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844f899) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 41 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 44 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x148689288)) (leaf 0x15e2b45582b)) (.fork (leaf 0xf21642b855) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be3446788f)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f22e45b899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b22844c889) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x161ebc576)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1021842f851) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b235c63857)) (.fork (leaf 0x19a2b44888d) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ca334648c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1546a128e)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xfa1742d84d) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ae35469893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17a2744d81d) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17a6ed2a4)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1ca1d434865) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a625c49883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d6334658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c62cc51883) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 43 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 46 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 57 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x145683504)) (leaf 0x1722c454889)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1161f7))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1cc33857) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2b3)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xee1a433847) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13225c4a889) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x15eeb6294)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xfe17c2b84f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x13a2444688b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc35867) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15069928c)) (leaf 0x1da2f45688d)) (.fork (leaf 0x1b616c2581b) (leaf 0x6604c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c2344668c9)) (.fork (leaf 0x104a07) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xb5563234))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422744d88d) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1508f0)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1ca1b432863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23646a859)) (.fork (leaf 0x1a224446889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d234464889)) (.fork (leaf 0xf61d439853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844e821) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 42 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(bitC h 58 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 49 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 45 6 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14585a)) (leaf 0x1762bc5588b)) (.fork (leaf 0xf21642b819) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1762cc5583b)) (.fork (leaf 0xd219c32829) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1c237c6789f)) (.fork (leaf 0x1762744d893) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1656c3584)) (leaf 0x1622b448831)) (.fork (leaf 0xe619c32863) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1be35c4b857)) (.fork (leaf 0x15e2444788b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1d632c5586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x149862)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1b2354698c5)) (.fork (leaf 0x14622c41803) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x17e2dc5789f)) (.fork (leaf 0xda1ac3282d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ca31452865)) (.fork (leaf 0x13a2544681d) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1816fb2a8)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ca1d432825) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21d439855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x144681286)) (leaf 0x1d22a453889)) (.fork (leaf 0x1ae15c29817) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3346288d)) (.fork (leaf 0xf21dc39837) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd219c31827) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15deb4294)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xfe17c2d857) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c631461883)) (.fork (leaf 0xfa1b42682d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14ee9628c)) (leaf 0x1da2c45688d)) (.fork (leaf 0x1b617c2d84b) (leaf 0x4f01e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c234467851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf21a432829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14f8ee)) (leaf 0x1111b3)) (.fork (leaf 0xe619c31823) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1c23646a899)) (.fork (leaf 0x16224447889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1a232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 42 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 49 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 45 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14968b288)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xc21642b819) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e43a859) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f22e45a839)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13e2744d88b) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x14c8e8)) (leaf 0x1e22c457891)) (.fork (leaf 0x1021842e821) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee35c69857)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ca33462845)) (.fork (leaf 0xfe1bc3384f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1d638c6586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1566a5290)) (leaf 0x1622bc5388f)) (.fork (leaf 0xc21742a81d) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1b635469853)) (.fork (leaf 0x2022043f841) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21b435865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1d2394628a5)) (.fork (leaf 0x1422744681d) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x17def42a6)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xea1b432845) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 43 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 47 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(inc h 58 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x146685508)) (leaf 0x15e2b4558a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2bb)) (leaf 0x1722dc5a899)) (.fork (leaf 0xce18c23827) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1422644a889) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x160eba296)) (leaf 0x1622bc56891)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be3646b897)) (.fork (leaf 0x19a2744688b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15269d28e)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21742d81d) (leaf 0x79072))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e234466891)) (.fork (leaf 0x1021fc3d86f) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d61b43582b) (leaf 0x11b806))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ba2744d895) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x176ee62a2)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xda1a432845) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ba36c6985b)) (.fork (leaf 0x340580a012223846010) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1cc31833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1da3946686d)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 42 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 50 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 46 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14c69128a)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xc21642a819) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d21c434867) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x168eca29a)) (leaf 0x16e2d459833)) (.fork (leaf 0xd619431843) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x19e31c61847)) (.fork (leaf 0x10a16f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844f89d) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x159eac556)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x10815d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1aa34c62855)) (.fork (leaf 0x18628c41803) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1da1b43584d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744681d) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x184f022aa)) (leaf 0x17e2dc59837)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 44 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 48 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x142e7e4fa)) (leaf 0x1622a453889)) (.fork (leaf 0xae14c23817) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1a23344684d)) (.fork (leaf 0xf21dc39867) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x188f0a2ac)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xee1a433863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15d6b3294)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xc217c2781f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1922a444809) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1942682d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1e23a472869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14685c)) (leaf 0x17a2c45688d)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1a233c64851)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d21c434865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x116a2b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x16c6d129c)) (leaf 0x1762dc59893)) (.fork (leaf 0xd619c31823) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x10813f) (leaf 0x1b235c4c859)) (.fork (leaf 0x12223c46889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b232463889)) (.fork (leaf 0x1021c434851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 41 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 49 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x148e8a288)) (leaf 0x1d62b4558a3)) (.fork (leaf 0x1b21642b855) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e43b839) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1722d454839)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1626bd578)) (leaf 0x1822c457891)) (.fork (leaf 0x1021842e859) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1b235c4b857)) (.fork (leaf 0x15a2744680d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca354668c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1488e0)) (leaf 0x1622bc5588f)) (.fork (leaf 0xfa1742d81d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f879) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x153876)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1ca1a432845) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be36c6985b)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 43 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x145e84506)) (leaf 0x1d22e454889)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2b7)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xde19c31847) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1722644b889) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14b866)) (leaf 0x1622bc568a9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19a2444688b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63b4758ab)) (.fork (leaf 0x14227c4781f) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14785e)) (leaf 0x1da2b44682d)) (.fork (leaf 0xc21742d855) (leaf 0x72064))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1a233464851)) (.fork (leaf 0x1021f43a83d) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x107169) (leaf 0xb6565234))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1d639471863)) (.fork (leaf 0x1422744d81d) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x173ee02a0)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ca19431825) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1a228448889) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1cc31833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14e29451883) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 42 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14be9028a)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1b21642b819) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe21a433849) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1762744d88b) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x165ec4586)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xce19431823) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15e27c4888f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae33c648c7)) (.fork (leaf 0x10716f) (leaf 0xce595242))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4e899) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1596ab292)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xfa1742681d) (leaf 0x19222424809))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba354698c5)) (.fork (leaf 0x14624c41803) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x17e2dc5783f)) (.fork (leaf 0xfa1b43582d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x15587a)) (leaf 0x1722dc53837)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1d439855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2b452825) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 44 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 48 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x144e82502)) (leaf 0x1722a452889)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x3ec3f87c0f71e43986b076))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1dc39867) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xde1a433847) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15e6b5294)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xfe17c2d84f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623c45883) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c631c61883)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4b88f) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x14f69752c)) (leaf 0x15a2944682d)) (.fork (leaf 0x1b616c2981b) (leaf 0x5a034))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e234467851)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1822f45689d)) (.fork (leaf 0x1d21a432849) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x202384688a1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1706d929e)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xe61ac31843) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1b235464859)) (.fork (leaf 0x14224446889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439833) (leaf 0x123896))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 42 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 49 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 45 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 54 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x149e8c288)) (leaf 0x1762bc558a3)) (.fork (leaf 0xf21642b849) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x104131) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021e434859) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xf21a433865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x164ec2582)) (leaf 0x1e22c457831)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be35c63857)) (.fork (leaf 0x11218d) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xde19c2782f) (leaf 0x121812))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1576a7290)) (leaf 0x17e2c45788f)) (.fork (leaf 0xfa1742a84d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043c861) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1b435865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da394628a5)) (.fork (leaf 0x17a2844e81d) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x154878)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xea19422825) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f636c6989b)) (.fork (leaf 0x16a2744a893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de33c5786f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 43 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 47 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1448d8)) (leaf 0x15e2b45588b)) (.fork (leaf 0xc21642b855) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2bf)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1616bb574)) (leaf 0x1622bc56831)) (.fork (leaf 0x10aa13) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15a2744888d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e26c4781f) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15369f28e)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xfa1742d855) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1da39471865)) (.fork (leaf 0x13a26c4681d) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x152874)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xea1a432845) (leaf 0x20238440861))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a625449883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19e3346588b)) (.fork (leaf 0xf61cc31833) (leaf 0x124898))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16629c51883) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 50 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 46 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14ce9228a)) (leaf 0x15a2ac5282d)) (.fork (leaf 0xf21642a819) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1822f45d89d)) (.fork (leaf 0xf21a433829) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x17627c4d893) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1696cb29a)) (leaf 0x1762d459893)) (.fork (leaf 0xe619431843) (leaf 0xba15426845))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1101c7)) (.fork (leaf 0x1021c437869) (leaf 0x122894))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227c4e821) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15aeae292)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xc217c2d84f) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ba35462895)) (.fork (leaf 0x15224444809) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe21b43282d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x185703604)) (leaf 0x16e2cc53837)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x13e2644b893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1a23346284d)) (.fork (leaf 0x1ea1d432855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 44 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 48 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x178a1afca6114c6086a1aec5e306b70f0c1e0821884a731441298ca7049d074662a8a8b03a22a3a1aac5fd11c90d4e1dc83b704310b7652f82dc86930e341c9821e8663444489042d185a23d92197c2d11ec50cb61688f6086570b447af432985a23d72132c2651cf10c9e1328e76864b099473a432384ca39ca190c2651ce109c61388e6a863f09c4734431d84e2399a186c2711cc90c261388e6284eb09d4726430784ea392a182c2751c910c0e13a8e4685ff09d472242fb801638f217cc2891bcd0bde1448de485eb0a246f142f385123782178c26d1b8909de13b8db485d709dc6d9427b84f6369a157c27b1b4909a66cb82af04d23622174c2af1b09059e62181668153311c0544069988e01a2172caff1a662c0a16fcc4b0146125409142dd966a2bf216dc89519fa224a16cc3bf04310b5e44b87ef10c10b563e287c718cd01c6038821885a7091c3798a690dd5049e0938c4a85a33d640008f5a859f245c48c891b123a08c452c8a5b18cd00ae6258123005604a2166c08d010d0b26626886119e6217a151cdbd1b7e0a0637e8c4e814f1c440538c5084eb39041248e4284e3397c7308183900631440c18c5884d7393c6518e5084cf39ec73e81b38366208c62642659cda0944737425f9c5a38ac64e8e00820738540818e168017002c7138e151c2e098c00582870512389c12f8dd71bce37e4005828904da389c12f8e291c1a383c7008df51bca0b246ea42639bd632646f6425f9c2e38546e68c8d1b9d002e1668265051237a41438ddb0502372c13b8dbb04ea098c133826b04e2097c005911f223a352a005c00b1ab1097e12f8d6684e309c46b8426b84d635fa133c2671b1d098e1318d9e84eb09d46d6426585120a1c136827704f637f46ff8deb1bda379c6eb8dd91b9a373c6e38db51b4e0a8c13482651b0e36246c18d77021635d2151cd971b22364c08682a2859b0a24143826d1c22384c70082c71bf2379c6ec82c99b8a36f46438dbe858f38046f58c951bd90abe1578d73048a35d2157c2651aed0a8e3cd8c4a851337741268dde850f09b41408dc884db0a1c144826d04d209946cc8d9b1b26361c6c48d831aee04246ba428984f636a2143c2771b6d0a06140827b04ea36aa140c2771b7109ee6d080031b4509de6d782471b6109d6131826d1b39098e13382631b19099e13582671af909ae138826b1add09c61388275223a446c6a442758016355a138c25f1ac909b613182691b15098e13382631af5099e13582671ad909ae135826d223644646a3426d80163552135c25f1ac509a613182651af1098e13382631ad5099e13382692232445c6a242698016354a133c25f1ac109961318d6904ca099c88a91131a81099e0058d4e84cb097c6ae426384c6099488b91151a8509960058d5084c7357c12fcc471ab5002e6218d4c80130024678800a84bb0024677800a84b70024676800a84b30024675800a84af002466f800a800f002465e800a800b001463b800684a3001463a8006849b00146398006800700146388006800300046378002849300046368002848f00046358002848b00046348002846331246228c62843f311c6218c60843731146248c5e8433310c6238c5c841330f400542079876002a100cc33001507ee60f800a83ef306c00541f3982e002a0f8cc15001507a65f8800a83cf2d2400541e393aa001a0eec9d3000d07564e8800683a7273c00341d1939a001a0e7c9cb000d07364e480068397271400341c99386001a0e3c98f000506e64c680028347262c00141a19312000a0cfc9810015067640b80068337205400341999026001a0cbc811000d065640780068327203400341919016001a0c7c809000d063640380068317201400341898fb6000a0c3c7d700050616392800682f71c8c00341738e42001a0b8c71f000d05ae38e800682cb1c6c00341638e32001a0b0c717000d057e38a800682b31c4c00341578dd2000a0aac6e70005054e372800282a31b8c001414f8dbe000a0a6c6d9000d052e36b800682931b5400341478da6001a09cc6d1000d04be3678006824b1b34003411f8d92001a08ec6c7000d046e346800282171a2c00141098d12000a07cc0070d0e001207bc0070d0a0012079c0070d060012078c0070d020012077c0070cfe0012076c0070cfa0012075c0030cf60002074c0030cf20002073c0030cee000206cc0030cea000206bc0030ce60002067c0030ce2000205fc0090cd6002a05ec0090cd2002a05dc0090cce002a05cc0090cca002a05bc655001102d63158008816718a400440b18b920022057c5c7001102b62e28008812f12940044095865e0012049c32700090246190800481170c74002408985be0002042c2db0001020e16c800080ff0b3c004407d833a001203dc199000901e60ca800480ef064c002407583220012039c159000101c60ab800080df0554000406d829e0002032c14d000101860a5800080b702f4002404f81720012026c0b3000900c60588004805f0214000402d80e20012015c06f000900a60368004804f00c40004025805a0002011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x37422eccc5101460b0412545d5989e1be42d5cc4f123623a22ccc5ab0b3231921cacfcb072a3f322e9cf03123e3c122e8d01d1586407a2e6c6a91435172645682290462171e002821e8b8b3cfc15b8f3c8b873c447898f031e0a3bdc65c8eee8b833f2c5208fcc8b7f2b3463345bd921231422ddc3190a51156e1be855b046116de06f8647053116d655f8abb18cd0dde1bb8c5a8b671a7450a42bf904e20b410d42b7856e0afc628897b189516c614f828e8b530a7c1478523848208fc10c42fb8e1e1ea217bc83b107a086a178c52318b10b1e2d784fe851309143484287906e20c410d427593ba2f2c50e4271989e23b468b88e884db29a4533821a825b312c0938c8b025909ae5e58b570a190996211841f18c9040e5808d3b15f9002e13585a904ca09c413b8e5d04ea0bdc178800b04da0a1c1448e3d1c5638fc6f582c7020637b471687511b7d040e6e28dd9020637b46f58e2d1c5637346e780fd0f1a312a081cde71baa37946fd8e0d0206388a178c2f11bea0bec12f8e0885ef0bec12f82f71c1a38940058e3e8b53099c743426b9d363a642d48e8904d63a2a2d4c2771cb20c7c193830784ce3a1213bc3070b520bd4712827705ee383a2d4ce3b05ea387c70a8e171c7238b464f8e2a85eb09dc7058e09058e09ee1348df084ef09a41788df684d30bd42d485b104ee09ec2d382688b630a8c6e145a98afa374a2d3cd910d8a364a2d2cf4b000e3d322d1cf85000a3e1a2cbcf9313f23e522cac5951896416424c90568b2b415c5a290588b13315c8628bdb2185161e870850321bd1616880825d22050be6884800922150bde1788dfb05f215f41438dd685e30bdc2c282a305e116162be8dd48b073de462c831b1eed092e1258c508aff1fd4472457d9b9a02946e7457b9c5638b43e887cd046115d67e28fd91fb63f2c7e68fbf19a23eda2b9c9e716361a6c50a45718d4a2c6c220456f8462093410f456b86220d1c17041cd8d3e218a0e4cc57039a07245ba455b934228722abc5030bd9155648d891906f9154e0ee82308aa32f8c5e38bba8a9f2ef469a8bb68a9b1bd4477454b91d6313a2a4c7f511d5151e5e68bba8a6b1ca4395821a8a6727745e58bba8a63314462587030f5605cc487452fa15214ec855452d911e06340a682308a57315c5bd8d2916f9146e625816302f61eaa28cca8918a914564718c4e8a2708ac632418d91160634447451192e62004445450f989625cc44584290ffe1c0c11843bba03a407c01b8ad318a90b661dd82d88a1b2edc68f8bbe8a0713e462b45018bd2316a048c4110122105a27fc3190a3d13f65a98b55043513ee42e8c4c8327062c0c9888c89f3301462744f798961eb427384f58f7208c2022c367043e011407d44f382fe092a278c9ed13e6086a277c0cb019a0862276c4d1099e0862275c56d0aee3192274cc55151e34a454844e798961eb40af87a889cb2a2c62a44e396ee315a270cacf15aa08c226fcb051a222c1a26ecbb516ae315a26dcbcb13c62eda26cc2b909af06941c244d58a52329429144d3965a2cec63344c7861e10c420944c193c2086a25fc89319f2224225ec37d143112ee1e283bd0e5e00e225cc9e3142912de75a8eca896b2cf458444b38e06243a258ccfb0f6504ae0958c4a830f061c62844ad95263152255c3ed142d12a63c7879b0f05129e0ac81650f5d1296868825921a50f46659828e879b058c1e8403b8562103a01cc9db160900de80e8427203d00d601b8c4d17a600d401b8c4d007200ec001824508060f3462744a38462268454943d9875e17a21e6cb1b0dea0f6201ac037189a2f4c01b8c4d006a25446274035806a00ec01c8037163609141e640a790422eea052c0a5014e312a250cfef200912760d1821a879b31341ea87810e6a0f3462b449ba0ca095c833448f97da2f0223cd0eb08f1121e26185e288ff33542f5447b9226314212dc25b21e911e612d90f288ef1cbc582447393ca2852236c97312de25fc2078c5088bf117c3d743d98dde0f62227c75b0eca113c22fccf90f61090e6288243189e2464489445b9356315a22ccc4d10ba064c42d444f8eb61d943d74449968a1b0c21444478e521baa222c899113a319a221ca3519fa28ca220ca151a5a284a12dd0ef04b643c2214c429189510be58d872f168210ba21acb1b08090e965e98821074910be4f28b00885b312c3b0876d0f5d10a63d48d0b0f55062639a8780830f06240c38912881f08dc146440990422f02202c72f167a2c02201c951189d0fe60b9819504610fde4458d1b11190fb651d8a3d18cd0f963c08d0b0efd0f760bd823087b331341ea87e90fde086c11889e1132a28521eacc4d10b6346c42c43d3937228aa1e8c1e304610f3e5168d2d14550e264a3838886e70dcc62a43cd8fd6086c4ec899d14290e9e2928cc90a4d0e965f689dd185e2ee21cecbd310422fb44ee8bb8873730bc4f28bb887330ae414b43978bce316a1c9c9d9071b266c50a438996361cec3c0438786720ccc10c436d86860db21c2c297196e0a421c1c4250842087a1c0c213045622321bfc94b12a6319a1beca3f147208c21bcc4c306ef18542f14371957a0dc21bac3c7079208621b9c1d1151e0dc6560823086db0cf410c436b98a2185404e824a86d3185430b890e86cf04c4099821e86cb301c2f543638c32) (ReplayFast.packedGroup 6 0x3b7477c432186423b2a133c2671d4d16267478ea68b07099c75043299d1e3a82186c2eb0d5e40e2175c2eb0d5a4092175c2eb0d56403a175c2eb0d4e3fea175c2eb0d223fa2175c2eb0b8a3f4a175c2eb0b463ef2175c58305d60c341948f6e8b07160c7d442eb8b120bac3478f348b13161c3468f1e8b0f15bc3458f0a8adf127c3448ef4893f127c3438ede893f0c842d38ecc86430c241908eb68613099c1848ea2859b091c00983530599099e17f82671d2100ce007800d048a017c1c38032810f091c065808d046a021a1cfc3a9148e29441cf856e8597229411085c882df0b2c0b7406b893e01aa180c5b906010b1632982c4845f194c11745858ca2180a134c2690d950abe1348e1b055e162471942ff84d20bfc2c28e1c894b12942c346c78d8e161a38dd0a7216d1c6685290b68e2f429c85a4715a14a42d2389d08121291c4684090928dfb410c19746eba03640c2374d01920611b9e80d902e8dcb406481746e39fde401a370cff120091b7e7e38fdc8dbb3f247ee46db9f923f7a36cc3251f650b4679482d08daf3cac16846d59e023c52369ceff1e291b467808f168d9f3b4c774400b80163b0a366c00b1d811b2e70d82fe84d31b2c1348df28d9737bc70342f9a1f20be2193d0f705f10c7e87c90fc860f43dc87e40c981923aaa174c0c91d51002e064800b1d5909de1748e9281931b2c1838327063e032413b8e5a8d970ba474b46c985d23a5217cd0fb05f1096e876825a8b0f43742c345e9a1b617a2252d0c109491b1e85f84a48afb42f42be4595a17615f2197d055065d0cb6829832c8937414424d859520bd126e24d906c8d5f4084356d00b0d573fdc353cfe50d233f3c2e2cfb90b47160c7d243259eea0c92191cf7306450c767b8831c8b2f3db418645838652165c2d18f6b0b063dea2d1c5a31f11165e2cb8f9685a33cec16843039e720c0a179cf3705e5169679982ea86531a3c19485a51e6217147a045a58b4a3d3a347cf1b0d1b3c1c345cef10d133b6c343cec90b4f3acc190ce9f0613099c74642ff9c620aba133c58904ce0c841848e531c5e0bfa133c2671cfd162670c85859bde380a151cd8305450cc66c082a285f30cc417c8585220d0be617c910e86630cc42c485852209162617c910c894b129486785892191129625290d68afb15f48668589218d15f625290d4865f0cbc2ca9062865f126c838432d865a1654830432d893641ba195c32b0b2a4172195c49b20d50c96192832b0b063e0a195c5a31f210c962cb8f9e86470c8c19285831f010c962d18f8e8647165c7ce431d863a0c8c2c18f7e8647168c7c6431d8b2e3e6a186c30d063a160c7be431d8b463e2a186c5971f310b46168830d0b8a3d22186c5a51ead0c0e19783030b8a3d1a181c5a51ea90bce19682f30b8a3d12179c5a51ea50bae19582eb0b8a3d0a175c5a51ea10ba617483250192395c18e42e984ce3a0a157c2af06460c341818e54855f099c74042a385e615f415182eb055e0ba42d346858ff6313a24ccb450932312a1aecc5b0c260d72341cc5b0c320d722dfd01d203e0eec2df4681836216c22ddcc590c2616ea2b5c0010ad50736626889b0399027612380c1013a021a33fc2470142021a33ec247011a0ec4043415b849206dc0be815a888f091c22344498892312a227c44f1895090e11b824285af0b5c62642c3856e0b0a1e2cc5b078a0d8a1bcc37918b519ee71687bf1c5519e620b8cc9083119de3a688bf05a519d620d8c8b082919ce57f8d0f160d19c61478cad052517b662788ed1a0623aa2f3cc5b0bda32dc2f344a7894e312a2f5c5eb18b5178e2f18c5a8cdf17b462d451f8a3e3162336c91118a119ae4868c508cd323a4627466791ce313a332c90f18a1198e4858c508cc3001c4c3465f8002264a32ccb7918ad097612e86588cbb0934393465b9522315232bca8d18a902a605280a885c300041704655951e3152327c24902b50fbe1f78c5487e30fc462a43f587ea3152257c257095d0fce1f98c548c9b094440c4641848e021a2e5c245006514862908c588a5314a462c45278a4e3162292c52518b1096612c85ca83c3078462641db83b63132040c0030101075e0eb8c4c83bf077c626463f84921f92127c24f18a118ee5bd8c568c6f2df462b463390be3132318c861189918be42d8c4c8c5b2dfc62b462b84ba30e2004c009187d18a64728c4e8c4f2dd462b41238246312a2f2c5e518b518963d78c4a8c3b091c375461b8f66312a30bc7a91895183e3d88c4a8c1b1eac62545dd8f5a312a29ec0090cc514de29b853d18c90c16626882117a6217a17ac249118608dc3f2880118a109ee62b8bd909f2138a025c04b0d563132064c305019238d412f8e2b1c5a38dc3df8c4b1c2e386c702827b1bd603846f642639bd61d2c6f640c98bba0bd470b8e1504c60bd470a85dd019209ec7038def05e615f415182eb055e169c1748d8118fa360a131ce011c0a098c13d40c99bd603246f641d983b23132305cb150e760b921a3c347069a0862303cc590c4231640c082c68bff250c37d87848bfb2bf46978b028bf7312c160805d024517e6757889f1d6117d6004863f0cc504a60948c4a8be309144ef86c10d2117be5658ad118cd169e2d38d9485eb0bd470f45878b0e43922f4c58721c5177617a8e2085470a8c6e0457d8afa))) (q (q (ReplayFast.packedGroup 6 0x55656a851880ab05540a88616806b015401a85ca858f0b1c62c498f97222e3c118498d88d611d4632498b837a06fc5db498988fa115240ec0c51039261e518818d06f92616052870f0829260610d82871301260e24c8b3908351e463c88c5693031d1435e828892ff0c3c210867492fb315c4d18a1d03ba189a17ac21b0fda0a1c627821b09fa0bd24bdc46108a925de62b87f3133a138a069c0d301a22bfa4b8c3190912106a4b6c7410e8a086a182cc4d1136208418249678d820c5a3fbc7f718a1258602f895a92bf3034337431785c2242c18b8bed1455256e01e85ca8217042c08486169293189408f8616928b315c11887271346077450e47cf8f721a843e78cff0f051ff662887030ff924fe3dd87bd18cd24f662587b70e06186a49cc6fb09c924d668084ac922b245467f87229263312c11886b909ed24be5f686c3050e1d7a495cc4b0f6e1c0c3124053806a014c2e5492598ae313c07780f30fe61c9c0ce854a924716842b44921840607f429344478e12111a48bc9510d4a0f92391cc4f12321c8a48acc4f12321fcc2a5491397b6315a3f2cc4d17b21fd41ea479b929a255c1f6478f97da1b0c51541cf942e073c50a44a98f1e1e6c3f284a892231aa435285cb121f06bc626490d92b2254414881a51899065631481950cd1242e18982e092132f2c62b490798ae0bb42718bca920b01042e541478296051c3bf490398961c3c21447c3831e22323e0c7c30f82319a454c8f71151240614f81b1052123fe28f8527061e01f410f42db912e1ffc16d483f9fd6400c80a883e91f70df411889a31439058647b8161055d2146158885082c305840b9860c91f3225c11843fd814a092a1fdc3fd07f6135247bc16502b2183247acc4f12361be415745ed989e252c48b85ec91e73ff4259d011204d0abe62786671a2619a2134cc5106fa1554259425f84d2097c15748ef979623ba478c08f0d5923be50c8cf504e921ee14f887b189d23b67d58fbe91d742a45c890aa842b3abc10a8eb091d3407421b901e901328fc40448e7a1164272472c8410c65238e183832691c33abc4568eb091bf3b6477048dd8c26106a095c12b01220d9a46dc2b9052113866648524830b4074270901e82d706140b5865482e312b40b884e491b30c5428f48d7854a0a7c6268bd305ad234e1a5834504312346119823504312336156829091972d8c31448c9945e34ac51848c78d7228ba462c29f034a0a42436cc4f123221b2461ceaf114a3ac2459cf6708b63da241fc6eb0d1a1bf481f8711065a20fa42bc91710ad218e4318c58916312642468a2f115f1b0c62548a98a36195244fc9a704e921ee3fa8c4c90eb0a7c62682a50a92313a436cc4f054a0a7c2a587ef1899218e18a84d490c3065c2a5485f857621762d6853c90b713f42994859848a148a42bc91d18cd215680a902a8a5b03c407681250a59214e15c8851837a0a32427c2b3081d21361be8231136e28d2425c91b0ccd211631781390c61210e15f8bb6860b0c14420cd1309f520fe38a907f104620ce8478825a14242c2411c6c70b2a096c2f4830708f20c9a40ec29f09b1206e11b8c510fb634243d64819937226745a9865e902f246c118481592361972409c2bb18c920461598c4a901f0d2c1a28522901b206c40f821a90173b8477b4809900a34ac35d8bed1461201e50b8d251431201635d8bed145d200e379861c8ffb246c33247fb86fa08c44d182748ff31be454a47f792361c1c33247e798962d0c3f347eb8002148a3f3cc4b0e1e1b0c30b47a18d42285c3d0814b0fcb33fc3c347e38dde18723f0c4e3032e18b23efc28d19560a4a3eec6a3142e053427d46978d2e0a223edcc510ffe246433647d9833a064433647d78c36341c2ee47d597961f4e4d387d1942a051c50e44a398aa0dcc1b886f909451f3e35087b90f0d1f1e62587b70e0a18923d6c2370f5a31423e2cc55134e300c27247b38d4a2f6450a47b18e1618723d7c821107216c4626429d853a0aac1c247ad8ffe090a3d5cc510c4206042ec47a99896037c15981228f4f315437c868a8f43052c0a387828f3f18a40b5854a8f3b1edc3ccc6f50f091e5e62b8579189a1fd45ee86368f27178c30c8c508f231fcc5c886268d4f08dc353478d814a027c30b477d83e6319a3bdc7030f6e1ed23bac69b051106b60d682188edf029405186168ec726644d9865e8ec3123406384548ebf28ac51781cb0a591d6e414882504351d6634e8288899b316c2668c588eaf20d45f68bb48ea309441c1474398aa1bcc601868a8e7f05840b986248e53315c60189a70cb11a2e62a89a70d151c9e62b862d0c6e268c3f9823083a718dc0e984e28e4b15541be87238fe6199a390c99d0cbd1a9e06886a68e3f0b9c170471d862a0b82032c06d00ca178a365cc5b0c32178c11e823b04310836106821107051abe26584c90431075e0eb8ca903b11ab61068211043d1aae06f848d08a91a9e158829f034a0a6226ac4d518b113e627c8c56838300fc0e085ca8d230d3c1a882188d1f26e432f468da05640b401b90111fe63ff2345cc5516221392344cc590c4205fc28f4687a10e427a329d08721350cae83c904d0655194681190368c073fe480645c99fa23f9a2e2cfa71f7516967d38fc08b2f16942cb45b99e123c7224fc49f1de5169e76e8ef28b47) (ReplayFast.packedGroup 6 0xadc15985bd8b7a31422c8c9f713ea086a0b7c16f0b2130565e981ce9827269c5e58a1485eb0bd46274c118df6303a50dc6a11435303e4d38c0315291cf62618c5889bf2c1426f873d0521303681f832c98131b0c445406380c6172a603c21b050e200445b8bf492171abc4854c0597a61a9450a4c01856e0ae45f6828717fb1b043af4bfb81ca08625fbc1cf04611a66626869913992fd63f6863e94931af45244a4b8d7a292a5f8cbf10f1d2fce62d86470a012fc64dc892e97cf226c44842538566094a5f0cc010c5522560a4811f11292d9e3248647160d26566278b670c51255662789550fea2d9c4ca476d8eda315a5efc49108a92f7606a80db04312f6e27e850c8dfb1bf4388432186120c8425b82151d392f5e8138bd594ba40ec24d4bc7970e42aa541c78519e61e1a47cc89b11f12a065408a8309c528360cd8230827738b4715813b1442312a4e3d0832116428c38d86c704b6271c23c85e9141a16525d5c9ef167a2bf25cec9ef160d2e5e27e899f0cbd2e4e7e58cd11f991946328832a970329ac1d78c548983279c2604b7f98b6179466b85ea96fb2cf45bdc6c3145d2de66258b3d0c2d2dde59e8b15161119ae62681e118fe077a332c6651a3219aa5bacb49043627d457e4b7391721c343f14b718e7a37b412f8e171c2a28840628e0105fd04a662582b302512db610d8b478e6a1bbc45c8b4696d306ac0d782188edb1fd45e684e28ecb313c27c876d0eca0d545b3cd230a292d961d78c5514d6182a4aecc4d0d4a25743174b5f98a23bb42e98ef71e19281e62686a5140d2d7662c85a10a4a33242934b578b2a20ce52c883296a342c42ca4b4f967a312a549c73d15252c1e5838d0d15f910ce2198c54969b225c3ff88929697313c48c82ae969329b4537821a968f29bc386861c8a6f0edc1b3c2e70666242a09bc1c5001a0d0c01f8b2c826b04d409b853706cd170e78985c31dda3bda5a2c29519260a3222fc45f18952d0606d85ca8a0f141c28484109667131438e4b2d843213bc2e54b298d82207c34c8288964f126459e802a9647150463245f1903e17c2590cb1515fd2c76628862109e52c5e06a8640924f3c0c4938f04844f313414f81da8447088c1138c648c83027c32040c18182030c10c4b0fa07e42841968aeb94b2423a572c3190ce92b860518ac695af31642d0851e8a4f31642d085268e9f150c62c474d8e9e1d3410d4ad5928218a2342cc570d0a189a564c31b0ce926ee4f5865f137226ec33a4ac7882e331420a43ef98aa0fd464283ee958b095c6334ac38146312a55fc9430df61e0255ccc4d0af22ae255ec98f0006087a55dc0030862087a55cc04903b12ace0be851e952f2b3c118412780b2049a549cb1b15fd27864f087209523088c1138264951f2f2c4a24a8d93c2197a1c4c6a507112a2e3428c56950b2a140158091043d2a267ea85c083ab28743e881d49177269c5e58a1d0faa07560ea82308f631d043d84239917608e46284a85989604c404c812894fb316c11b836284530eac068848912f508867578eb1044208a410f4a79892a028c20844f58f6e13d253bc1d900f2076a2eecc4b0bba34143074a7593b629ce58d8b0085e3060c1784a718d861772532c135026e319238fc3ad062a1c7a04ac095043d273662687f5179a18ba4e4c6bf0eb124d662b899d04f5208e62a89350cad0cc619890a30e362834411483f866227244e68fdb1fda3f5441f4a618662208a37ec9c90df90cae4e689c90655126e4e4849a8d93272c36445979166165a18ec8b306390c8e45983228db322cc36c42e993960ba213bc9cb04ed099e15189cb04cd03264e580c8893f272c151849e8adf272c151856e8b070a8c4e585828b0f0a8c4e585871e390c864e582a306410c264e582a306110bfe4e582a305fd097e4e582a304bd1b3e00586ce8d8f0cc436344a5866212922bec3310af9165619885948e2727343894711939a1c42196c9c906590cbe4e49045065d29764e6907c94b3273483f47338e661cdc10d4a5782fe193a527c3150821289e4a18a26949b06dc0dd821894971cac41b828894931cac41b8774948f070c0e282189477170c76b8ee09273312c07886b709ed073662681cd0d3e226c49c49279252249c1184a37989e22d4516c91b04e128a6626829f03620762513c96f106a24ea18dc31b18b124e668a84fa873f3f2c1cf8fcc88672c5449c442b885610cc6324a2586760d0410c4a23835616c2510ce2d0f7e38aa479cc551fea00dc4794a13837a28461588294941b42cc84c909c9417313434c8a0792a218ba501d0a9131e42aa500c2b3018a0a4a4f6c2a313960c242fc84b687232c5439c8afe871f0e3c1c88c6493b32cd458449d78d621a5414449d5872a3efc7d08faa93a7096c2f48479138d16f63318d230b7922ee45d8c4e93a3151462c49c589120eac20846cd933e138a005c9cb0d9a274474e89cf138a002a4e8c2e90015273e10a8e88939b41cc26690749397393c62b86851ca10cc65f690ca85470a8c3548330939341245959046938f43fc17c49c584ee03224e1c7410e1218724e0c0c5057223124dfc0c5035e25824dec1b11363167c2b449af967a24ba4d6c7450d7a1d624d5c5f91d1526a662c83191337167c28f49978ffe22944494995854a21ec3144993835e256a4c8cc550df2)) (q (ReplayFast.packedGroup 6 0x332e58a8c2d0e762bfa664c0410065037602080dc8c1730b430549d9962a30b439d89d8998f30b439d893a93a732cc25289d2998b2f9c126898e8d0b060c4d446599516196469f868499871de450a4cc19226076a65fc0cd019632fc3578c5a997f0314068828305161d246168cbe95af188456b4cbf9896316c30985e307662eaa65ec6c309ce1d7a65dcb3d197327bc5804cb58d862fb444746b18d621a5a637cc91189d124e6258b3d14e101f6249853c80f701f403d81e08c9f139c6374175934e32320aec17502ba193a5c9cb931f6d32ce62c90e70c4643a22e1cefd0b8532c66278a39147e0df437a83f90f131e1467a878890c306744304261923e098462843f98c520fe4334465598aa297c58a8654995b3b1411c8ec6947731447778efb1475192e325868093e32bac85049eb93d627c410d40a797a6029a0d6c1b5035932ae4108ab299532c5454a45b98b72165a043c0a10762021a647c2b317ba1f7a594c73913e22ca2328c6030ca1106620c8c8f0835329e07085f9189a088409d8320994b0acc06f87de85330acc0d8829f018a191414c4ca384362d2432f4ca181c2043c07e8e171c560c2217fc0e118963854510830884c70bfc070cdeb1bda098c0708c4a98c33b8c77b8c6087b318641ec4c9f84da19ca620c0a3188132764558fc2951b315459286fb0a3127a65368a8c93c7278c4f4821a993302842084c9598ae2f2c3164c9387ae106a648c8bd117e086a32bcc550a3234ec32b42ff85fe097c5108e16991b315458884ac921f279c4874c8b914e12246364ab3977a34dc5dd492d92b224b442143a198b21abc18c8ab282b71abc0ad413f827e0e842574c898d821ce43ba4a798632188453c4c87884a026433c4c85814631f2641c2f31e1a3c82640c3af14b131fe4b68baa98fb10446698412980f23cc5ea4a59870625fc20b8099043d272e3338a8b03b10bae58a82ea916716ac603449b8d8a017c51842eb8df62a52151ca590936272c45982a305d640f2179ca5905e50c3652c830c8b2f29642cb430394b20c0a36bca590dad0b4652c82d098f70c642214b778e5e2dda63ccc55043e0e0c17783f298ef1cbc58d8b0884672c741198c5097832fb41438bc098eb105c20a8499063628d2639c2b10519037606e805d0b9523c606f87310fcd0fd61fa83f105de23c2638c5f30bee083a03bcc59063216ec03b851e98df2cf43af425d8bee0972428c64510a104a662580a302510ece1d98a6b18a9013620d804d082131b622e83ab08a920ce59286a50f011b867d58fc50aea1b6c7f686e120021b9480a86fd20561c54606883314c131ae3968943127531a607580e70d862fea631cb5517e9237e78885c30ba6237a403c37d0ab61a8c4034be78e9e274410f4a138d762f9a428ca13192621425fec9f117f929467e58a511f9931867878ed70b4d317e841908a957b274455e4a0d908a283431847e78fce25cc6254c5d93e21b045154c5392da086c4f38b0498932c4461f4c478d76226c4474c458502199a55ec74f157901d662882b3049e01d4125499b98b2266c2cf852980ee14a2621c2a510853106159824a9337266c62c4ad798b2060456b4c3f966a00e261ec1bf00752f165e28be517810b764f782dc98770a7c6268c0312a9296679789591e59032652c80c918723a92064c0c91d7930e67578eb119623a7261bcfe31fc20ecc5358c54986b1cd41694c2792e6309a581cd37160530ce6268941139921ee0da887a98630304166421398ae19646938636841f084c1078c6498571bc430e4c2781be312a612cbbf1a3a2ed2610ce8b0b12313475c8ebb042a3a741944c1f81a20a7c1e8c3d105212c861368b20983b0ebc5c08b2118a930462ea8c07832a08c25fdc2871115174681390290ba240243014bf7989a225c3f88630972f26743d94b6582ca2fda591c0df1326312a481cc4b1686240a421c28f192e0a5236acbcd10851b4636a86d11e063c1477d8eef19723bb2500c64509da178a0b2c78302ca1e023bec2371401081e103877c83ef138c0fb863a8e4b300c627471398963854131825e8297052c092860e8e231c94627432f865e1c4a18ec32f0e210bce179831c85d30ba475e4a5981923afa389ca590e250cae52c9090864b126c811903c861b0cac45982a313960c32191c32311660c947da4a5d86463ec2455c3231f5d126e24d8a5c865b410419648a781c62fea2dfc03718aa061445588a70b7d1cc6070873118951d2e070874b189525664ac8c4e8e9303843a48c4a91ff23fc62c4a4989fa301a485c0151215289e0748b96935b1cb4513481b8472206a4b0c4890932125460d8c4a92732c946084915877a2d92487c81f13592436077893890f7030c4b042a5853e0a9443d862e89c3245462741fd98b207f410184e1124124264a1890c9183250c4ac8951121e0a42176c2e705da242450e48b1891222c240cc9e310311ebe41a87ae8d4f191c353479398b6230445a879283830d0c0e042cd801a0b32300c4f90c01264e4f48a488a6f132429b44c5867a131438f47b194de1ec22f8c69d0be11c0685490ab0a5e2c8a33fc0cd13250efe45c86ed0e02187211ac23501c60efc33f45038c92140c28042fd88b6310c17e45898d9216224b5c2b712d60e1260dcb150e5e2c0a60cc3ab12e1094e1298c50982f) (ReplayFast.packedGroup 6 0x325e026834898831c545758825904a298260ec6a1142d30462668bf78a66315a5d7d0a9198a42aa5d5c7f50c6d17467ff90110ba232cc81341c180ba030c0e04b998cd2199c4ac8cf291c7238c10c4033807e00ca5bbc3bd08ca034422a49f39622279458449cd98ae269c5e58c0309c517262e285c893970344062874b1756312a4b3c9530c5524b645b88b9043515fe6278c030afd098678182611e0923be68c888e91bb312c5a1870f0c4922c66208c508c170ef423287608ac7200431f416d8e2a12840b64459989a1a945e984588ac331344108bcd17ed0d8e1de83628abb269c28c4559985a25a449d44038806313a296c3bd1839100e601835f8fea2652011c02318ad0a5606f884e83c7313444d869f09f5008e0118c4d1042313c4a889cd0d49008e0118a6714d229ac14a8c570aba15842af8c4f149209146158c5882db1b9437e4023852a316c62b8c4f180627bc011872f0e6a1ce462584fd025e267c5138d1108660bac62c83af19b6184c564412f9492313a011c02313de315c6278c0318b62c541728b0519ba2e645d4849903c604bc06c899f144e10cc1758c5906360ebc66d88dc825f157c2b1855918ae008c0b68295189e100c4f78b1505ca2ec408a8c4b18b20d7c2d08c030df62fbc097895912a20a4415b852d0faa2ddc35d8049111e22b4113452d89c2313c11883bf1492329a097cc57189e300c37d8b150ac62654608852d025d078e62b8c03134a078c17545cb877e2922296ca8b0fea0a7c55c87d486bf08e42d8835e88071cec66588b5128625a45d742958aba157c628829514d629f214ac55f0ac6008c62d816d18a20f9c58a860b022a0a521f3c73b0e5e0a564278c4a82db0a545338a6914d605b462b855d0ac2157c6278c5918560914524429582da1cc462d8023162a315c2ae85610ac6157c30581151896036c64b80c5189e1bec6018c5918560ebc1e0843303a2148c4cf835f052a2564097cc4f0df61e243c0812f18210d7e62786fb162a08e449688b71172086c678416d8aba157c628816d14d629f20b6cc5118b615742af816d01b608dc64b80a30d062c7462c41d99d3a343a0b6c73100462c54625811593de02de59e8b0480d704bc3c2402398b60ef462c8c570abe316c011855d0ac2184c2f185e715e61cbc62586ab07ce338a034c52d1009008e62d83bd18b234846568d151a3634746288c570abe316c6278c030df633e42ae85590ac2158c2c9859d11622564201828f052208fc1af86131856179c4f78023008224140ec8a7703b61b145458167005a01fc0b6806b00d2123435580b70229008e5928bcb113e172c2aa8023139522c62af855d0ac230ac656855f189e315c37d8cf9180618a43f68d1d18a216ac2b08bef048a27bc4d38711116223bc636826d0d150d7e6318b3506be09144f989670a45318e418880118c530ae62d86130e3a13c629185e286bf0d7c61584f11a2534862af855d0ab215842b1892318b134762ae855f14f9346e2b0855d0ab2157c2b189b118b1345662d83bd1a2930ae3868c2a9a2b33e46278943106a346c68a823718b5346e6288969198d345667c8d1518a2313c4a1883512d2331a68ac55d0abe178c30c8c5a9a1f160c6874d139a26292267ccc5918b60ef411c855d0abe33e2689c4fd1a211a3e4cf8b530d1d34464cf868e8f8b1bec3e245cb920a172c3548b25134e2852656ccad077a316a656cc5b1a2208fc6564d118aba157c67c8c5883c7078c316443191d2087c80e8431203d343e25b89ab01c134363e3823093b3297c4ec4d0b964a0df444f4931925624c2683c0f1126117a67db8fad0aea3efc5d98a89200217a2682c4d3161134060b8837c9577407480f88e915760612223c6f1088d055637b815499ff267c27248a5914a22b41184cfb81ee03cc27a861b19f624aa67ec4f5121a1adc683861a8bd3405466c902b1ffa17a267ccc5b0c26178a5bbcb770f0e047409c888e96ef047c0a4888e8f8727bc5bb4193832614540cc87c299ef255c4a68c6682d707440b5823085530a6c154829489772cf425d442b93ca20dc644411580a2008c08a8a770cf20244215821e99e72a2c0ef4cf18e721a6c3c04b738e6a2dca518ca3119f628d2677cc0309c132b665688a699db0a6c155829499d71afc3ba4ce59172111a671c7390e6a313c60182f519c3267c2194cdf85360aac1484cdd94be2cd4582491f923e199a466c29b119932ce01b8ff2948b246c48c8857148a08c2656c5610aba1c7462c4ca78d821dd2471c35b0ad517a68088c0d204e2bac5ea90a1211642c484e84a5215a096c2be88e308f317a423c4c37986e34dc58a8a5f18bf1cbc59c8b04986f297c59c8c1a8dc332b46534331986e32cc370432199660cac1988c5e81c332b40708320854730dc65680e105450c3661b80e1195a0c324e3ccb3138d20fe61b8cb3107d27b665680e113d929866598a608b9330dc2e446e3986e1b8a250cc370941099e0708266893f0384656849e8adf0384656856e8b0703842c1458781c232b42c3430981c20c2212fc0e104bd12de65684b68d9f32b4367400b995a002c7698eea84b732cc12d4479996611e266ccc371fd5334e6568ed099a332b47674bb3986e3fb23e2cb250f8927664f789d8975f2ecc5d7893a999b1afc51543f983a20fe240bc919102d)))) (q (q (ReplayFast.packedGroup 6 0x1b5e4ef872b19d504de008800f026d0c8e36b832285a30b4419146d98dae1b6218fc2d10db1096e12d831e860f096c18346e397661b8a645cbb3200532265d9900085d30ba466940c98192334a181cf27060531d675d8cd08c47188c62c44b18962312a631c335191512ee58d84ba97332b1c63a4a019402316a4c0c59113010f9e3a583e6853308dc14c4ad795ae3162513c9e719110f661ec8c5a938f036451349c394d2270a401c8b718c5030e3778ce48067030c01947c58f8a315232cc65918ad0e9e1d38c5882cf2a2c0b345d18ba223ca33fc1af0cfd165e5cc85968d2f139c1be42f39e4a3c8418182f286831acc34b40dd86820372386c70d10050b7661682dc8b0f161c2cb41a7a05640444e340dd834e0372659c6fd205632ca630cc2d13de2ed249dc969116a24ea28bc51718c133f662580f119f916de11b82b30b6d350e62b8bcb134e138a66dcb1119b32ce44e04bcf8e6a1ce410d4b9d966a2e724f9cb3913e5209638a882496ef2c945e78b76994f12dc2d14c5d966a317264bcb690b510bae60182ea98570acc11b87de96e72dcc5244c21966a27bc5b34b999dae161a5bbc95717c12c76323823719492c0e1998cac9463164410d8739160927065818b04896712cc196405180a2087a389cc2119a11aa67eb8cd8816702cc62b45ad8c8e2dda059c0b317de20d46b34559835e1a0a28ec8350ab1145e6bb8f0c895320e455940b38166316a224ca2512090e4e18c8c9684071c4c13189c11c0102ce62c8c4f189a147405983930c8e08dc65283bd0c26145c26484cb18ae229c3ef82b704050e4e32383bd14f9080e58e841b1a9e10520c3cb3d0f1d05261be8b7c816702cc62c851d077a191c2248c4b091a052411c8c4f18a227740c3831b062a148c1228c57163a289c5248679014a30d20c3c3bd0c26313c33a8b1d18ad052630985e28167316428e8ca70892313c37d8c51077a184c5f78ce519b608e411f8241029202cc18d8315114e08641228c51189e2fbc4ee8a310aaa28e451f8c4d034a2c9437d8647077a184c2f384f91166199c4ac8909151625ac10181ed18562e640f08913007a1aa41c98b3d04360f3c2548186816731345f78c4f18b2184c28e83bd18a2112466d8149034a16b42cd864709aa02cc11f83bd114e114c17040b399be0ef42f380b318ae0ef458e87c5083617dc23e41498df6339459289dd18d21b0c4c9821b02920c6c5138c568293052462b4c6992e631a2224cc4f18a20ef4309851718ae2c7433a841b082a029462589730891052637d8ce51806052266dc6470c260ef42f1414992e60bd44c2899f02921392664c48d023210424c2c6750836261424c8428994f0ef43098c4f12e2315c58ec7c519b624e228ecd43046e31643098c4f189a14746af8c4b01460acc3ef80d501b61abc1b2835d0df606ac52b8cc9163914763248d43046e31646278b1513de357c1728b6718961cd424c80a30566315c3098bef194e34fc12582870a3a35d26a1cd4318ad050671681411c55350e5f78c5118b2313c60189e50c261bec2158d5f0f8a24e46a18c4b075e336c5648a270dc229241df88b9186a1c440528c749a870c6458886131a861f1449c8c4b075e336c3978983160922a64548add09cd329e58a8b0707222bfc24c87351492329c6ba4d79892a10da6bacb150df6300c4cf8433152a0ebc6ba4d4793ee27d4524447d88fa3192615c647077a184c2f1823f0482351c5128905185534ae0738d2a9a871bec30987c5181e0ebc66d8ae49993210c5458d428cff036c66441458d8a19fa0a1ce2b028605120a4ccdb1529047e0a4811f111935de2e98eee9aeb336c20d4d739ae2300c62b4d7183c22a2c2714d6f968a0e1406685229adb029423d4d6b96d20a3a6b4ce011d1631346258e15144203826b3cc2d1acb27bc69f4d63865642825bbc489066a2dda6b0c23707b1350e4ac89948dc31cd439c812e800b38047458d43096e00143704d5f962a343a3c0c0010b51046e08d878080d701ac3c04d5d8e26098c40e8e009ab713bc2d84a8999b22a226acc0d10b61355e7df8d309aab2c444f28afe98d32004634483f9f6e170441f4d538756099420d49bf869626fa6a8c2ad052d353e05284489a9b40ac7fe8c0d20220cbc5eb8320858b3c9418142c3858a0b0a6a5d0a917ce42aa258c93109ea12c2527c61304320d6c5274d499d72334269fcbb91a7e2ed25dec4fd050e2ef26a3c0e3114e3516512871c8a8b15141cf4d439c023a2c62684b701c2230c2bd4d41870e242a694cabb17ad10de1e18d288827026421b8412938f30348138aeb17aa271a69ac2cb1d6132661e18c989a6729244e1c6f31385242e1ad890b043134c67ea8cd89a5f01241134d259e1a3492198c329096d0bce45582f3066134b60258049142934ae39a8b20938722e44e142d391720b4a694c09f082134967df8f2105e63eaa650c17b15290bfe7008ca105fd348e25b8ee29a4312dc2d34cfb8e0633ea68ecfad1f7d346e2d385b89a2b3f5466c8ffc9a27269c64a4d119d5e3ac4110824d1149343e3978114907f3efc41f49d395d643644e94cf99e420bca679c4b71dc63bda04ac41b009a0252671c311082101d605180749967303438a8aeb13a74284858859513a505160a28c648bf7028c2fd4cad86220b82653c31b144d) (q (ReplayFast.packedGroup 6 0x32ca105c217041516ce4f385b285e71b6417947f994be1fe26a2cb3d13d6040a69dc4c103a9196e25183710cb534e60cd863a80ef316430980769a6705dc1054bc7978e42a23d9c4c10f651cfe4a4873f131d275e4eb821a9353316430989a89a5f34ec534826d098216ca308c61100f9342662886150302092a1d0cc590c260e8267ec48908a9145e76b8ee10a2e313a2f5c5eb189d0c0e786830299872c946614cdd9a8a086241fc4cd17691cde4558d6a89bb3f0c39b42f794ce29a461682f709b91e0e35087b90f051cde804883e828f1cdc0a34c01964a3002546cd3915192bde1a88af699ab3f643714cc78b72174c627449f989e127c2e985b8918b0344462483f9f4217047d58fd90dc620fa64ccd2f1899046e69d811b04d928564d38a149843269c50f4c178d7a09b2608c0c51201302e12080d50fbd3006678826c8b933edc2e085c8948b351c69f4a43948629125fbc4cd17ed2f7e3b38514974b30442f1485990b20bd20d3d0831912405437486fd034d008e62b802318a2313c4018b7296ff0adc61387de96e710ac1364b4f9dc22d7a59bc969106a2c22004cb37181625d4004402398b6008c62b48af9dda30846284805915e2de2370c0c50dc11aee04f867885f31c0c23d425b84b60be20a6c8050d760532116c003115a08b2584c943198d2bde1a78aa087cf2c541f38cdc957f2c5405b4aa18a4635620a1c1431c592a6e18d8aa30835087610e821e953305c40ea84ac94ef08e42704a5b81de33f225ac747096928c642b854a865b409c19645d1914e00ea059c5d10659008e01180b28c9f312c4b78b3d0c9d238e0638bde847b29747e1409d847a0272153c2a704b912a662887ff123212a2320c35b0c81232627688e28ff32b043fc484d86fa213435d88c89177342423d48a38dee2b0454a48a18336084a0a6c14d11211b863a586e090871fb427140b78e5e02da404c4f916fd1b865a78b048d1f19fc10c45eb8df6250c4ca45178b46145a193ca77043d0c1e18383268bcb1384498455f8c323262059cb09185a02ca254c47b1a121f6a1e4cb5f19f1052e45088a318cd051e592869b157d02ce5e58bef18b202cc2af8c4d028e31440a584a901a20a7c4f283c8895331340a38c510abe02cc62c8b0902962c7462582370c2a2f2c5f78c4f0f8a24e41da85e518062c945d28d4315f61fcc25445e58bca25641e480e501c61abc2f145e58df6300c59289a707ca1a841b887f30a2a067431343c987920f42254c7cf06e10f2611b883903562eec1e484cd06ed052e0a582370c2a30ac06d80d50d5e178c2f58cd50f8a313a0a5cc371895051e58480b318b2051c254814b189a2b7c57b823910122a620a5c23917962bec5748adf15ee312c3878c4f1806269c49c84e106e21a840a58a1e895312a40a38c590abe31346ac883917962fbc4f28bbb099a32a2254c147161202cc2af84a9189916d667385e489532c945e58afb15ee308c6148a310952312c59289a71796313c60189390df61f3c1b887f3132a25342da8b850c4d12a657b8b25134e2f2c06f87df0dc2037c3ef82b9056e2bdc5748bef189e1f1449c8b47076a117456084a90d1e300427e46e18ae6313c49c8b4716e62b0445d84fd13c21ffc5508a9f182d12a619a8bde828f269c5e58b0917de3164059855f189a34dc5888147053e313c25480b31086157c0598c59161234dc0a38c4d17de202414f877d018a0a4c3d782b70dc1210e61b8c4a89531f542548d37028e2c446268bef108608e454c4843853e03145e5884314461ebc0d78ab3099a0d72254cc4b19b612a44e1874b0e8a08e427e8a5b15661be441c896b100634cc40d8ca3136a08c252dcc4f18062a543918a5a9533313c601893909c2296e56088ba901308e46278c030f8a24e42708371101216f633f85370a4512a65e58cdb0e961d143a085b109fa12a20a3cb11028e1cc461f41479796308c6148d37162228c46268c37189630ac5888d37134e2f2c5f787df056e313c49c86fb168e200c3708ba7107220dc651884315422a7c4ac85bd0ffe0dc43508147143d28c64d38239189e300c49c86fb09c20dc43508a1f14b6051c4a685b48dc3313c4018b4712722f2c5598b5309fa1b84518834115322a6c6bb4d7d84be0ca26b5cfc31a9b3f6464443c9878e0f244538d6a99530ef46a6437586ea0dda347cc4f0df6300c57d8ae915ee2d1c347828716e62acc5fe86c112362b04383865d051232a43b38d7b96de26526bbc3710ffe16f2508c1a5142128c658a8b47146135d64b687e69a373f0c7ec86e30dca346a6afc8170ccd2c2658487c31895353630985e294a334c43548a510b8a249c2dc490398961b0c4b9890296132c244ec80b2961331340598d4d163a314458a89ef166a1a3c3708b089a9b2e740594d1b9f7e322469890151a9930866278ed70ba6346a2afc55f1841353e84186529a6b3e846754d2b875e099420b4d03a02e40aa67dc31b09a9089675782251d6133ae2d285c11a610ff615b83fc858308f41604c8d9622323432dcd030cb50dae1d48bae85833144160836a984330840594ce59a6a3aba669cb69070933468548abd2155069e7fe81a698631fcc32643f598aa11c41fa4c0181b2033c60043a18026003c1d04bb399f6312a0adc23f0026056a4efc013002a30c2395c0cf1a55) (ReplayFast.packedGroup 6 0x2192532c7ed16911f5e3eb8c4a936327bc081464f8d86193a1c6cb25071920f64f28a928daf20f436b462f8d4a18ba494c69b182515fe61689ef1b510a264fb82888a7f2f6431342cb898626c20c7cc4f128215fa09ac1350a7214fc532418b8316063a130ceb11d5e3c0c782826112520b2a547ca8f18ad32a662a808f1b49325610f86ad0086089a646cd27142d063e0c7854a946733ec51948d99afe3142106c20d03b5203646c8c588ac720342b14c7b972634c210bcc551fea00dc10b48f797ce325228dc51b11ee14625fbcc590b3e130c2dd44878c26121a0dac1b5068624123f8c47b0fe2198a5f1c69d1b052de662686a50fc91d6606784c10eb12d3e44d86b31121184606482e904ee1b2474e8d5d1d1102fe410871280c7033401f8062817b02fc05e85990c212cde11b8c4f1dae2d3a55bc23906ed2a0e62681a519312396626882111f22392531c2b712d20a42530c61318b105b67db8fc30db605b42f449b18af226c252bc62308fd232e5b088ca946f205c62749b1866e26c24bfc613075e25fa506cbe317d2215a02bc0570259281627c866e93f3316c29185b4869f0d3c62d45f5892e17d243dc57906da21ea463cc4f0dea28da1a8c4f904250d3e2618645069e0d442918664897b28fc463404b98aa2f2c025824d011e36bc1f987f3097927ce5888a1493db30b43ab49a1863631ea4a3cc570fea2f340e9448f93de123a35acb690b611a5634a86b50511248e7fe90170dd61bf438a8d9f14c1238e1d5897a90531c3c085475990521d622dacc5b0b6a140220ec319092a1072468c9a1143d17fe1da88e280d7315439d8b1512861bec03585fe917733d450e487b8352248a0ecc26303b11f764f680e118991ca6625872f1672117a0cecc57189e300c3f98515033a1ca23ecc95912860a3a3d4c48d18d90ba61748eaf019209dc7458e89195e3ac22c7c9130b1d156e3e8855a80a3014462547219a5e3152386ca0d1899196e32d8c5485b30b6466e40638022018a370c7dd18991b2e52f89f281d703ac6d8468b97da32aa341c1910fb111d62618bf6854f11d4153466d94c61c32332cca918b517ee45a8b368ad70344370417582ea31522b2c4cb0476295a23fcc5b08fe178a1dcc66518a102761dc809c88fb314445d866c88db0f042b54123856e048a0adc34d10f5003e007815a88a308dc154444d88fa354a11ac6ef06a9007600e801904410086010801f044102865028fa0811320842a340718bf6312a013cc8d18a90096012835108a211341a785650d950096228844d13f2009453e826b18ad009601282350142112c228844d08a627e457d8ae918b629f430c8027109e11b462c86af0696061c3618b7906361dbc55b8410804f02240138070804b08d4050844b08a211342298c4b01461ea40128c5b14fa213c0448070846b11442268a8314f9028600a8013001a11444688683099a028418d8247002a0034228844d13f2251c62b8af117961c841438bed1565028611a8281002a003446880a1089611442268c5b128e186462b8af10a0610745f983df0d152a0e61689f9099a1d5a4a3c9f90d960fe61358c5680d701ac1fc41d783ae31322abc6230aad1fc611c86230bc50cc63db8a8285931fc416441d983b20cc2307cc4b0f6e056430748d592b2251c14948cf908a21823c4c8d5119e1e226d8cc4d057e2f4c6d84dab9b56313a6d8c7e9140d12f622d84bc9b5f0fc41f984f918ae116c5e584e29b5b0df44ee8c1d0ff533d667a8a189b571bd42d543cf8d822fb41e74da98e8e369e59e81029b4b10941f84b17811a2c5a6d1cc4d0af2326204ec08d013936865378b9c9b3f42c48508aeb181a00dc815457f8afe313a6cec499091a2c026cdcbcb0a1936666a485f90e2505264ed814886633a746268e890bf20cc2294c5290a3d065e0cd8197059104ae58d87ce80a30244028812a87a7126459a841681832cd41e9405d9896030410c805d02590c2e210830b1305083610683f4825704ac62549df813e277a0efca8b0fea077a430c79f10c208c252ac9a708e72f2c2394a5398b6184c35785e6859f295452982ce8ad7133c2b54d9789de1f7c1208cd2993f164464f44d7853e135a1c3c219070e018e526806291bf3b8451d8efd11bd29ce4f28a7299a70a7c6694cd9803e006404c8383082d0d7e627895106bd1e1637d8b150f09324e3978cd887970f2c64943ad875a0c5433a4d95989625cc3978b798d862de26c9c4891b230c640264d139a26315a6c7c6a517b22192471c46111c536365e68bb691472c944514d8b842223fa650cc4d0422010c6b8455b89c618b40cb855a89bb3edc52e84dc943728fc50d46f78dee32843c245879dde161a2e4cfa10b911e962668d428e8731545348742844308842fc8c4c824702943d281229b130e0c1f74d878af226f26c2c9e3138e086a6a7cd4f215d06b60d685790ad1295642b8a55059d360e5ec8a1490671bc441944fb8d4a13ea255c9dd095536063c6867c9aff02846844d7789421b926b5c6f115051f660ce88bb0fb115fe379857e90270aac4094d2f9a5e2a622d9c5b30435283662b8c4f08061fd460186f90a56074c5064633913618ca659c6fb0afd187e506863680fb187c03e4441964a1a9422045418a82279e29d8c64842f3eac2ba8fc519121b6c80a86e30dd6))) (q (q (ReplayFast.packedGroup 6 0xb1400586d1064602fc06280371b362d548048b1b16e240cc85c826f0b8232ec5b983a51c2e3fd474587131dc22d7c67c8a5d0dba1284030832905fe3a740be8a4e80c300144578fad0aea069c6988fbf1f6e0d9c5728bdd07be0f5c0ae806118f22a4433540bf818a380468b803718ae27946cd8b550e6229cc24c900904d62f2c58d8b71206642e413c82851dae313c62c8f1917da0e6c05f8821106e3b847458b2116be3fd467c8a5d01fa3edc2e08cbb1f861b7c70b8fd90942069c6988fbf1f5a22bc25b80e1065238ac0a081431d3a03fc52c859b0415043608684051895043606d80d5064103f662c8c8706ce2b9418c8bdd083e0f7c1eb810d0822147c0ae80fd0b3231e41c9821d1a0d085e62d86470c92279458d84051895054662d85cb05da27940a882850c8a192413c8cb707f2345c62c8c5b0c261cc45398499201242e45b88b8116362794308800b1dae3b943688f191f420c7c627909921b20e5c27c8c5721062f2c6cd8255018a036c06a87a10642174c0bf8eed1df63c4416288ab0bd22d545a990331dae313c05f8837050e3b845908157029e2d7c67c82172156280c5ad884a8bd32fb469f4255963627942028c4a82ff27946cd8b531796184c62780a3149e2fb4215817f0aca2ef412a8a8b02ae053c48f432198a222c4051817f149d05461768b710d92172c62d8b8116362794819861100163b5c77286d11e323e8418f8c4f0e62426462c90d918ae420c5e5832118ae2f2c17689e516e240cc2e58c4f0e62316462d88030e3a031406d80d50d5e2d94443891b02a2402466e8aad155608e41dc415182a23fd4136869b13e505466278c5918ae200c84c815108562d220a8cc4f12361bd407b85d318b6184476b8ee50d5e2d947768efb1e22315c5e589e516361e847008b8100161b4478c8613006e31ec66e8a05047208fc29188b306be199c00083ad1d161c4c21383db166e05448418fa1063e0b144558cf91f563f1436d84a10aea322480a86eb0dfa40ac6068aeb21421c6c07980f70af6315c58d90d918b61edc3b38e1708e603845b588af215617a453b82f282a319743c381510d362922443c73118ae2f2c17689e51636313c2e590330e3a03143d087fb18b2316c2e582ed20661c7406d80d50d5e315c5c0892a86433144777823716ca16d41bc84cd0996132427c90b904d613bc6478ae31c021e846258e151442264c13388871b32145c2d388df19f20b1452e8fab0aea3f1436d86e316463fd4644832118ae2f2c4188bed15650c865a49009006e405417986e5205642a485586fd181a2e3c190892717aa16e44794b238f4a1fb41364a77919242e23f5c7eb08fd24ae62d86130fd6337238ecc57189e200c5e5908316e21b2462d8b81163627947d0861100163b5c77286d10e62426462c90d91e32312c70a86131442264c4b98b4904da40247fa80371256033470087a104ce366446f8bb3140629dc38e8d690a2e0bcc85c84c30fd6121a53bc7fb18ad24ae6278c5718b224ac6278c4b1326000452481511b2924ae62b8c4b132625cc5e58c5b17022c6c4f2873113f2148c27c8cdd090e133426586af04d613bc1238ae30f4229244958977151d1fae5028a768e3b1fcc4108951112e363a229cefb1e210bb62e58c4f0e62316462d8c9b01ca038c06f83b516461abc5b28c51184e315c30987eb13ca2c6c573845308fe28140ab892b0a46138438e837d05d9172e6278c5918b6172c64d80e501c6037c59186af18962d9462880c31a4d172e58d89e5189e1cc462c8c5b107a192421581150ad6312c1d780db01aa315c52986af179613e45b28cdd0f42314411c852309c200042e587fa8fd72d946288c5b0c2629243f5847e9a4f2d946288c5b0cca148c62b800114912e2e62d8613075e179a5c2cb851716319a27dcbd309f51da63b487b49a2f1cc441e8d3d14e534264f28d9a911329b4143488798a2315c26184cd1c2a38046b481d910422f341588d091566029444488870c2d31ee62d83af14a53126537828682e742a48558abd16b605cc3334b63989e268c5b18d5e98133edc2e08d5694a331ec5284b6598b608dc65542fb989625cc17d46ff967225cc38784f50d6e1ed2370c74b14be312222ccb1b0d4a11643708b6480b7316402d80db01aa1abc62d405b98962cf437f40318062016c20b46ff85160a0c3a486ff18b20ecc26689ec8dff316c37f84c318b11bfe37f8c588907120c10d46ff85060a2c3a483b28907312c11884f50dfd10865f68c08843b1084548821c8833120c20f84189a0f011c040413f81da04fa65ccc2d19711e2e37d878a99f730b467d43b398b6199466e861318aa178c58a83b3138104fe0778d068223121409f410d821a044463e4cfb82062c544fb826d138122c66288619116133d60118c5498370ecc1d78c1a9757315c1ec8c4f09f22eaa60dcc1b18a91bfe37f845e997f121c62d480985060a2c4048c4f197e184c03583b30bc5337662d861308fd23ce67588f299af316c53e8cd708fd0b6607180e5114e0b9c16c444794d2111a657c0470422076a61fcb1b187d18be3178c4c918f250c4634cab98b6185423f437586ea316a5f2c4f50e51040608981011c2e38ac3ee4b3197ca2f0c55949ed93de27b231dcc4b0f7a2cc4312462d8c5a345c31d4aff960234f457f4a938fea) (ReplayFast.packedGroup 6 0x9b43e2425998b2130c26689ec84ab32342e6422b943628fc3508c8c843b2d2461f42178a46132462c420b823231f20e5cf19166e33e2049c18717da072c5be408b8116024c20d41df9d4a35220e6c62d18ad069e2668bb709863162039c5df00e6313478c8cf9166e1c4c12f82631c2e385470081211b2d05fe62a826507dd05f658a87351ad501d603a8c5082db097c3978e1682a3190c1b14143846e2842086c41b082a043433a89851895043624c876f18a1040662a8a5f095902c63528c14814331642d783a0800b0014626882118ae2f3405080b1099a123a058c0a118b2313c0028c4d12a2315c62d87f510422f3434c8b8b020213f437783550472337432280b08203315c5e68821091d02c65f689ef177102866278005189a316462b87f512a2208434c81cd18b6184c32480a118b2001462d8c4d18ae2f3426684c30d1502865c5847f16ca13e411c8c5106aa152c377881709fa251a03ecd4717b501864f28c4d17a61162002cc5b075e0012017cbed165213f4044400596e21b2403081510e62316462d810d09f217cc2fb800500fa00140308c5b18b200bc2648cdc805f001408684f900c2316c627873118b202846278c57168e200c0028c5b00c231640178245021e03543578cdc8143314430a8b6506f213342658c8f114e13bc62580a117da2e940808c49187d02864c98c4b099a02840a18c56814313d43948705046204aa03ec61319ba121c26584c9114e2f742778c4b1c2a380451082671b3201f47fa8b1517da27bc05b8a6714d20a1c5d2407d98b618440058ed71dca1b4446f8f19058a0c8c6258a21206631642438cdd099a00dc309900918ae02841ca807d1896313c095407d8162316418c8ed71dc2380470a8cdd099a316c3098c57189e2d7c28b84191ad207645e681a5030216bc1588ced1756148403e89e6816333e452e86dd17964364804803718b631642438cdd099a312c0be8e8b18ae02c46b48bcd0d1502c684184a10dca1bf45108e152172184c84c8b1b17da2cf43618ba5107205b462c83191c02184c62b8c4f1e3222bc20c84510b3202c415a80bc816331941c7858102fe14ec05882130e4e077c4ac879c82ff31642908259030606041c0822b1d3a25cc758817e82db3eb42ba8c89202a40ac6068aeb104a42a485588eb0a162e3c27a84f70bba069a050cc4b18ae313c7db8bed13de02245be81871ad2145c09590d9217240cc625842b03962cf45f6816d01422c6c5d289ff138220c43f081b90905069e1fe845e82ff3bbc2cb417d98ae2f34345416d99f23eac162832311563f0c36d908318ae426468d82f306d63f2a0a1cb1b1796324c53281d282271694528410f81b2312c4b98981167220a2017cc4f18b6315c5a38d4710060014086806118b22d2408787f3005e036c06a86af19b9043e62b8c4f10062d1c6a38a4909fa03f4002810f18ae313c4018b471a8e292427e80fd000a018462d873118b21bfc62580db01aa1abc66e410f84621c1c0878c5b00c2316406d80d50d5e3372087cbe51895040662b80ff979625da017c73118b6312c3098b390e1e11fc39484cb0eca229c5824005821a13e462b8151189e1cc462c8c5b046e08fc6288005168e00bc627823718a22d1c6a3823909c21cc4000853705ea0a1c360828917da23c459a869318ba26dc40b82310e0e36ac1dc877715522c12017c52317ba21641228b5301fd001662b8239021a13e462d823718a213842e785d7005e08fc8418b7102a2313c62c8f1905b240cc0a18011062a14dc26290b902261bbc1af8713166e33e40be8f19189e31442e98c5b0c223b5c7728eed1df63c441628a5d1d1600dc804800b0da20c8c030815118b2436406286751c020f847fa810f1c2e05b4457800502020bfc208416d9f6e3f0c36d909918b23eb40b68d1b21521514855417d98961c246ca41138286316c0008c5705ea10aa087c10f0226293a0a1c15118b604342eb8c59047e0b6401b861100163b5c77286d1189e08dc6288f1918ae08e427c84e104e609f48418b710d92018439885231b2e2f741228e0118963854510897304ce2ecc6cc8b370286312c62887091b29050e6a3885909fa050c1658b3d0f1e26cc49841439896091484c90d9167a050a086c06118b631642da8237047e31445c584c917ba312c08687091b29043662d8731189e315c0308c590b6a05445c584cd099208fc5ee802f0d5e091407f8037046e31446258973176640245b886c91c2a09cc6cb8e011442099c6cc8b371dae229c81984c30c22002c77286d10ba63bb477d8f111e32420c84c90d91a8e216459e890d14062c6c4ce8b05037204320a1d00918a2312c4b99033189e174c7768efb1e2224345018231133226cc086c2c519f2297462590b90646313c6288803030e197c1ca826d0dba3fd425086e50dfa2f2c4128aeb181a40ac80a8c890aea3eb4457868b1ad103fe11b8c51189625cc4018b471672206c52d8d4710b21f1c11880fd936a266465140e198462c7c57f406198b619243238061107902fe5f68d6480c3316c3238cb70c921cc462c8d1714e6279458d8499021a43640a88c5b0c8a191c3248cb70c7218f45c08c591a2e279462b826b1716184c2f98217050a09e43988a73093213e406a80db02fe25fc64382211e32313c2e986111dae3b947768efb1e22)) (q (ReplayFast.packedGroup 6 0xa3a38ec2b712de0a321c6c4c1071a086a01ac1c500690e2e58d8c5e80b301641c5471b9a4626ac2c4471387fa32fa317c7f518ad04ce6268bd90c5d015e625813300ad098e1318d4918ea30e403745cd9dae313c64185cd0ba63bbc69045478bc6315c26685468e0b13e428046ff9896385451085828dd735244e7825e80f3368c03c8ab886cf184c18c8d78847708ec1b346e3819e27ac66646dd8cde313c27c87f515a91b6e62d864516c91b5e4a88b788d9f126459a816c8d93290c40b44af934e2c4450e43a3874612ba354cb3514de2bf2341c499149d0bb662d83af05da17dc337443d966a10f2336cc4f0df6300c1af465f8d4a2c6c50b454598961d1c2a2425f84be352463a8c391af9193e2858ea518ea0c847458d7c8c5b31544d38c03151a1f12189c6cf062514762e285c70da213fc28e40838b8a171c3688a3b0a390046008845b0106139427c8a52842f246c10b42678a16099a308cfdb191117fe7ed8c8a8beb3f6c37145e99fb2322a142ca5d0509178652e8fc48bbf22ac14245db91563f122e6cf0f19f10ba61748ee48b970ba4773400b85d2002a064c0c91dc9171e0648ee68b8b032400545a38fba168a2d3c7dd0b4d16263ee8ee284c7098c2c4459b84c61b2212fc25f0b1114ce079853281fb03f410d458b96c22d8a039c72f00e50fe60d28c94878f22f41e3438f925a0fe205ec647071d02e605c80bc80d701ac6274587999e2bda2baccb3189d120e2418c5488d711ac62c43298e5e0ca2129cc510146094a0a8c15118b515be1de8c1a8ac70af42fa40638672018a237c0d70eb10976237825c81d7039c075455d8d0631422a4c8b90cd915163278c4a8a6b278c5ed453391f21fbc43244f397da2df2189c6d106250cee14f833a8407080c78c84f31dce0b441628ed711bd147616282d086270c4c168451797da14ca247c495091d144641a80be8a17097c36444ff98a23bb42e98452826304c404780fa89e7002c77386d089e32fbc2d0888a897329e462c44ad8ade12b225bcb1b0e762bfa25ac6a3142d12b66638586892304ec0a085c70af5123e6288c4b01460acc03a8a84890f0fb42698a348907300c2ae432798aa0ebc6c442ef989a0bbc2bc832686d30da462d446b8c2613fa22cc4f118b510f64ed884c88773abc758801d115a2eba21cc7e11531108662d83bd0c8619ba1fecb8118b50fe610d87e90ac5063e648818e87af34c43548b930b890f1e4178c6a874b312c3a087091009010610c8041070d0e864ce821a873710f421c820e80732cf401c420381920ba413b86c91d3a080c744433f867e190c2b443998dea0e221cbc1830e7a26a21c9cc471a32284a1c7c49101be0ed422a4381a03a2b3480f436b989e25442a44369898632aa1b3cc510c2a13ca1b1c1a507310ca64b98328867706c41e843298d862cf43bd418793de061a049c9ef01250c8674e85f903bd0c4e46f82c485ff2f2c4ce84b885e7066c0c88890849f2934639402d8b2616746324029805200b40ed405b80b631620ecc1d90b4d00c6628809b0062093a150ccaf1899016e616805a8507005c0088c5b09920d7202dc28b0506016c62d86130bc61d2429689f713ea31bc145828319ba202462d425d854218e42c5825c85b30ebc10c8523162d0a1636d86dd17263f0a13cc8d30bfd05b63098c8081bb29c4625404d809a385412f87130396312c4b78278809b013462c40c784320d6c671404d809a08dc628406f84c60ca2026c0c7189a06bc02680c7189a148c4f7827f03961c4c12f8e17000220e45f686c3034a144429a8b3d0d8625cc03740738d8625cc59e89ef00df1dec3af404d818e01bc0398e8b04ee313411b824116d206bc13f81a5189e072c74e871310723a9412f82631a92385c700816d050a01341a9808319e901365f78021003a0c4c0268c5100022ce45a3870f01ba1af45248c56809b184c24a8a59009a3154110808b00450a1611b8c5104be385c4b9828503061082142c3130c26147a06ec9730a221ed43b58980818f313c063823718a1031e16c8cb704c6380412f8e1717da3a2c13b8c4d05e6031c06e8959128613644b58e9d1d4a2cf417f40dd85b2097c70b897305b2098c70082f304be385c5f68e8b04ee313419082d905e603744ee8c4d1aba01cc11c823704be385c36b8b09185a2c6c41d84b504da2e0462a82850c26315c5e587eb1b590c8674e8ea5167a0bfc39682390a390bfe0e58d49018e0a7c1c281190242307c11c82ff018e0a7c1c281190242090411f89bf1542293c634899300022db217fc9dd11861b0c5bd8a2b06fa28e42aa82690e061edc37a865d1a220da454f84c681bb31341318e0108ca037429183c706761aaa179c2d904be385c5f68e8b04ee31342fd81cb1aba27bc74e8ea51a92264c58d8c691a1e2e045a4826d18aa008400e897f0c260e0c6888a590cea28e424c89a085db184c1328674842f24642aa821685b31c4c0e5823718a225a413c42cb93ba2132142cc4f1b56155c3fe427d98aa023c21d846b07e509e641a82391612313a139cb8b18a909661be8217983a23ea039cc4f18ae08dc6288803042e09141378c4d042e316412c801100e6177c2f081cb0e26097c70a8e8b04ee080c74e8ea51a92008400e8c4f18ae08dc6288803048a176c52c8b471692206410d426f98aa) (ReplayFast.packedGroup 6 0x1bf442a86e98e2a30344e946e38dca215437e88aa8dbb176485886d18da20c1a363c5d9181a1b1c18346d396a211e2368c59508f11b1e5ab84788c6b422c31a467b9f6e1b7c2e042a3a04e0a8a192d027064919de7528c748ca7194c857432b8656428a320caeb0e2d18d657590a28c3f405c8164611a02a1ba22e2c5c50da5002e00586d28c13171436845eb80161b422ecd0d90d8d129686c84a488f3436423c45a385021872008c015002114ce3938c56801f003c62d400d801a190207cc0f90a650fe61fc8c4c8b43279444242f985f231421e3c3af0c11043e4a8882e81af035c37140cf92de0f1a05dc0cf01ae043a05cc0bb01710a9e31a82a68b0719ec625434d8b06312a01ac34d006908ee11d8c508b1313ec2d14063801a018a296c611117113ee131858889a713ec626426784ce3522047c08f18a90e6e3f08944811f023c638839a880f3e842694399a1b2316c62a909918b2213466e883b1811096658d825887132f1c3b78ac50e010b065a48819043506066288181058106a62dc843b1a4101ae463806b18b2130c62d41998d3e2182073c9db16362c044128b27070501ae29688c718b63164309819918b2315c139806b0fea039c2f58c54833331441588a7d03022b5c11b84070495039e62d8c590c26039c62b827300d61fd44a0852d118e0ebc66e8995001e09040cc887b10561dcc619419993ca315c0358bd918b209cc33b40e780d614b462b8c5b01ce315437d8c590c2630b448a87930db9039e0738c5b18ae01ac3fa89410a5a231c1d7879318b209cc262861319ba003c314852304821bbc122887b09fa187a073c52d0352316c2ec873b00d6315c1c48bd90d4a0e644f28b1b01ce22f40e787a10eb608c40cc8c5904e60daa0d4c52d18b60ef43c98c5700d61fd44a081a918b209cc4158bcd0c52187c505833d8dde13f20d4c8c7067a316c0d48c58867b315c0358bd90d4a14b462d83bd14fa31443c987e918b209cc270837d13ca2c6c50b406b918e31642d08c4d0a5a06f462d861300d615e42b48c2d067a0d0c48a845880d714b44f7806b18b61ecc62884bb14f91ece62c8c57179609cc33b406b98b6315c62c8273189a14b44638c4b13de1ecc53e86db05320ff403547b398b227bc62b8bcb04e6314433bc8b516361fa433b452d918e191462d406b80d61cec49b852c8e6f2f4c47a88068aef2f1c3b782d5116513767d08fb70b821cda269cfab181110e662b874318aa269c6018b11179613f441e843888df2f1c3b784d2854f15dc15343a18b823edc7d08e8b04ee17142e386d1063e1b7c86c8c5b0bc63b5c02688df058a13721c4c73b07122c6c23786ef07421eca479c3fd0f890eee80483ba8e931264244810289b72d4c26d468d89120cd463643bb8d1a0eec80a45bfa0121ba43729015006e3fcc0ea43bb8bd21d242ff438187760e042df48c798b6231c324851118ad231e61688c718b608dc30c89150bc613344f648f1978e1dbc633415d8996057246dc83517da34fa2dfc14b0b7d231e6168c5112861cec32848b99f6e08f41fa409b813610945634651906a24ea2d2ccc11ae110fe7d68fbf15110eae1d5848d14b1083662a8c4d009208321facd4d0b810e6e1cd83f487e33e8469a85a50bfd083e62a8ff5006e1942047cc55041e31c4356808f087e0fc2253c4a70ccd22ce85490ab178e280c457cb8d0f8122b61d78383158d0be648d82f89157303486c8c409123130c43d473d8a6e1cf2442cbcb162230820d4c5a1098606a242ccb4910b104965c28230823b049408e4727931e1c9a23fc4cd08fd187e62689410fea1e7c30f47f18e061fc23abcb850e4d0cfe10981d310c106a60d4833e88931124357461f98ae31344158bcd0fea251c30f467789c209622ecc5fb18b222146288615030208dc3ab86770bb2312a3abcc51046e31646168c5513de24544488ab706d213343ab4891910a21f458441138b72044a032c5370081003e032800e907701347d54677907619da42cc3bf04351e8e65385cc8f2b0f5c7fe46eb9d4a1baa3adc943172e1d6c41744b7985a12da2a6c8170a991e2e42c85b88317062c3cf82308cef1cec67d8b15185a1e543d1878b0cee042464f483b917a20ec584454d8a9a08c2443cd310bfd21965e584fd176d12de4f284b68c2308f430841d59f5607523accd23194d07562f0875882f705ec0ea48599dae3482426cc551fea248a421c499091a2c1a099cc4d0fea04ca41ecc57180629a413684fd108520be3fa8d8e9053316c30984c30cdd20961e98a7486db0db42b4480996362f2c6d647ef899a20e42b38bb48cf7193c2c1ce9d1c2a380451085830cf518466a689d50c210c1635183048947297c251409189322cf459a8ac30121182630485f30bcd1fae27f8ed911bd176e7d585da8f17250c3c547e9918e313a29fc53f18ad09ce27c8c0304e5057e3bf815f07711f761208a468f8f3eb42d2411d823a2862292ca6b0bc5148662c852119ce14923c3cbd918462ffc58c89668ef7031446d47778b4e348409d8ce48e3713e42da467b9896385433d871a8edf42a45c690aa867f15e419f47658c263642190c26306423a2a310c3190c421254642464f9d3a193a3accd4d0c221d265c98fbe8e8f363462b473d80c60862015cc4b014600aa16fcc4b00be0b7a396c9591282))))) (q (q (q (ReplayFast.packedGroup 6 0xc04a837b195a13bc12141bd8f0e2cf44f78bcd0fea08dc6288239037a053c333858b0aaa1a8c25e85a3142d06f64f78b5316aa25b408a89fb09e5064600a8237018631420c0cb3d13de2d4c5aa896d14121b1c4e08b0109fa2e6c0a784bd0b1502be62c8c55196e0f1c1d786130cde06044108c570fea24d43c38015167a27bc62c82730eda116c5e68637128e08dc628823f0472184c05786c703221d2c06284ef10c62e1c5c683fb037a1fd411b8c510472200431f41bd84361c240a78667146e1cfc35c82d4832300544f786c70f0e2cf462a85f718b209cc5e687f5046e314411c81bd03062fd44b6821b0186053c0c883550cce262c4a5891d146e30a456c82e0837b316403582730fea31541d7823718a208e430983a7037a149c14e83850a760aec409898d04ca09f41f98abd0502212a1fdc9ef139615ac6148b0d06fe28c21d3c9ef18b201ac1398bcd046e31441208cb70472184c5dd8bef17d220341d383fb149a35bc29d825710250fee5e687f5177615445f78a0d074e152c5c6837e85ab17744bc82d48303208462c8c5704e61fd45e68637128e060462b8bcd0d15060611c823718a2090411f8cb7112206020dfc95110c102b6122869508b2263c431404b92b20a7c467403f98b2315c5e6803f099a130c345403f802a32dc62a8b3d01a200fc4f28c5918ae2f343fa83af0c2619bc13980ad15e22bcc56d897d00962d4c1fd8787179a1fd411b8c51047200540de81bf0eb62ee40a78be906aa199c4a5891d05c228da1fdc1910e8d012e62a8c59196e315c3fa8bcd04e600fc06889e5015a2b6c4be8af315e20ebc309866f002a2cf413d89351316116c0c882bf0daa012c1a78b3285c31a8c25542438482148c526824509fa06463fa806b046e314465b8239002a1c240a789550cce25ac3bd8949146d05de4698228815b279400a8b3d015a05dc5d38c7682ef005462b89e5046e314436380c309f902b61ff806b01a202b414e8c55075e32dc62c86130cde17dc62b8273078e2f343fa827b0c6e116c0bb831510c60b8429d844b10be11320bbc0ad1042012e0358523048a315462c8cb718ae1fd45e682730c6e251c01f83af0c2619bc49a80d1053a17dc4f28461046e3144120823f04720054057896b070a1dec15d81910a9e0d3c22a898900a6150426a8b5d12420fec1878177165a012c10f4191967a2f343fa823718a208e457d8adf081a090c0c8837d096a08c2121c23718a208e45fa821b0e122524121440d9236129a1ffc015167a315c4f283ff081a2e9c63b440d802a08dc62889e50d8e2d1c27e43ff98b231541d78613196e103422c8315015a315c139866f0fea241c170834f07fe20b42ae440d80d60344056829d18aa0ebc65b8c590c2619bc2fb8c5704e611845e687f5048a10341228c57046e31445a384fc881b18dc1ff834f08aa2624245840d0a8213522d1cb0d14190ffe62b8819046e314400a870f18b209cc62a8461179a1fd41d782390c2609ec31b845b0aba209c15f896d10b2168c1f9842507fe2af426a455d98ae1fd45e68637128e01ac11b8c51002a2cf465b80d113ca08e46c68afb015e25ac3bd855d126102be4ac829f108a0cfa056cc57179a1fd40df81a5140d00fe62c8c57179a00fc26684c30d1500fe03585ad13de08fc65b824101a231541d781f5091611845128989002a2cf462c8c57179a1fd411b8c510472184c38f866f078e11641398a4d0bee00fc14e8b2d18ca1b1442e80ad0a8202bc426862690bb2484519838510ea1552426c45b06dd1aa665f86a9107742e42ca43ef8b2207e21dbc6471ab10d4662a83b705ce0d441f7482f8e5e29ca415c96512f2319a366cc5716a61b32412c57d0d511fa611b8c5101760bd23d8c72f163618943b584728f1f420c473475b93ba1b543a3c2bf0d8e13f2121c23904860be43fd46c78e8a2722354c4a50eb517a627c8c448aeb2d0c3c789b905e914e607d872f0f7e237228fc6ef0f6111963a086a8881f13343a341f992da275a0fac465144a11520e0c1b7047e2d120cbcb1312a62f820c0cc4d12a2065c422854c802b315c0358c4b002a1914324881d026a3132096c23d1f5616fc7df86fd1a621c541dd86c6802b005462b40f58bd2170202bccd50b8100560358c4b103a031415c8057002a2d1411c8c4d070a25642ba405d848a116202bc06b1896005462c80c5057206dc02b824103020a4c61d82810019015e03581bb036e312c40e8c4d002a3164357835b14fa19b4628401598ae01ac625881d189a2f3400a8c59098606f432280c510a60ae42078c5118aa08e41c2895913de09cc43687e903821314291403b8b221b5200acc4b18aa015c035881d189a315c0628015007630bc09a405780d6312c40e8c57189a015c617813480af01ac625881d05720314096838518aa316430983af00ae0a746288c57168a003c403824101ea0174264831510c607d433a82ed0a720e0a0facc4d179a1fd40758b4712ba20b41604135904202fa096cc55002b06ec0db8c5918960ae4062861305b20054264831518f6218c2fb81f5025a04d424b863d10bd07d60fa81f90a3d201e24b885c8fd3197c6d5837c8f672f4c47247938d5a34cc10f477388f2096a368c5d90da11d6e23c83068dd3184480886fd0c3e1ba2393c25f139e099a38bc6e51a9a) (q (ReplayFast.packedGroup 6 0x1b843a5856b206632ec8048c23185213e400a806b007631340d28b3d1e3202b4745881d1c2a097c2e3829f028613fc162851d0cf612840248c51001e316484c86130a4a11640268863117201ec62b9083134e2f2c3c8883d15761afc37185770bb905be01d8c4d00d606942d885cf048208fc11c829f002a050c628896b09ae13e400789c302de315c4d38bcb02ee13f412285a910c61e441be869b0b4105de62b8bcb001e269c01d8c4d00920a7c0d28d731a8607b40f581e5151620340eb83591659053e337861318b103c65c58c5881df31346388c650b02076a047c9f100a742e436e404383aa1b8a007c00f002a191c3248b3d105d003e4f7800e803313bc2d4400f80860064007806b0076313414f814318a2207400a80f301ee0602007c06b0076313414f814318aa316430983af001e32fc12088910472315c261827318a21384404404380d600ec626829f028631444b980148033010c07880ef007631340358c55075e3164309800f003213246cb82b7053e050c628881d03020052021cff500d63c64056803b1d16313440e8e1504be171c14f814309fe0b1428e8c5518b2184c76b8ee107920a142508037075e003c00c84c91b2e0aec15581a51ab6175c0218fa103aa090411c82b72172420c62b8c512132005402981772066023c5e584cd05f221e44418ab2811f280c371900916721c3c3d88b47133a1fa2029cff500d63c64056803b1d16313440e8e1504be171c14f814309fe0b1428e8c5518b2184c76b8ee107920a142508037075e003c00c84c91b2e0aec15581a51ab6175c0218fa103aa1b9c27785a9048a08e415b90b92106315c84c8015080e3ff4681831d00a60054035803b189a207414f814318a203cc07b818080a7280c38a85d9060e11e42ca90b113e2023c196404398aa0ebc626829f034a097410683610b0205fa00cc06b18b2315401d8c4d0c260064163800503fe135a00cc015167a00645f684bc80333fd40358f19015a00ec7458c4d103a385412f85c7053e050c27f82c50a3a315462c8ed71dc20f2414284a11172014c00a8cdd0472315c1398c5100320adc0218bcb029e31420c0cb3d0e5e24c20b7cc51189a093448d82f90dea060c3338a8b0cd607b46c5414f89c20962047d0112012147c2ba40438e0603dc079872f096100667d08c5518b22e2c2fb90b92106315c30983af001e313414f81a51ade23144319033073242ac2978baf0e9e274400c821100860fe40f0858f02de059a029c015167a014c5f684bc80a7316462a8cdd047201ac5c585f718ae09cc1e38613075e003c01d8c4d053e050c62881a500a631542388c4d0092315c62c8613075e218c173871f00f60d6415081d7198a0e0c545865906a20fcc140858a80a7148c6cb84ef05760aac047895b00a607f40f58cc5150619ac32c85811516053a047c2bb18aa11c462c8613075e313414f81a506b20d5c1508c9903ca07b4047827d11fd053e22d89a3102e05fc2f48180824b308c0cb40d792ca1982025c6ed055d00fe2c48c828077035c00a8b3d0ade27bc00a8b3d007e316406b814f0c2600ec26685e30c8e1cbc081403b93de01ac01f803b10a2035c5f68c24807700ec0a78a6b002a035c3e1403b807e316400a814f01ae00ec30984cd0bc6191c59e89ef0e5e040a01dcc5118ae053c00a89c301ae00fc62c86130fea300c5e6803b0c8a1b3415f854e80772f3460187f500d60a0c0078cbf09de1b342958947007619c415f88b70095035e01f8c590c2601ac324828301ae0ac40e08b45037629341ad845911b213340df40d7832201ac62c8649002a053c62881250c2600fc26683650bc619942928283078629345a282b70572315c5ca8ba7173613344e18d371852308c62c86130fea2d545a984fd03f225b4122835b01422cf408a86bf01ae22a41448617145e0c6c0e482310d9213543c88b9114fe1c8c20188fd108e30c2092cc5118ae2f340a78c030fea01ac324803f18b20a0c0df83c3149a2d1415c82b7077a29ac00a89c31a6e30a46118191167a1b3429589470eda0afc121824912da07e410d8115102e1afc5858a7f0a2a22a44a58124848713bc6ad872d0e1906fe0a78015138600fc62c86490506184c0358503001e1db42778c57133e19c45e682bf12b20a7c3864191829e00fc62c8613002a0ebc62b87f518062f3436681910c92191c0df8b5512da2cf44d841bf98ae2f340a78c030fea0054540876d14f627bc339419180d6315c6018283001e11fc277876d0ce22a1c61d819118a106f631c85f70a010646043824e8303060462a414f98b2053c62b84c3179a1334345418184ca26341f9414f98ae00fc62a83af18b2184c2f186450c9204d2061ca5f19b500fe01f8c56815f297c32d403f807e08dc3368c50807f2f3401f8c59099a130c34540ad84ee142c744881d1c2900fe410803f18aa315c05780c3002a27bc62c8cb718ae2d4c5aa896d04e61fd41d782390c2613f41f780ad01ee06fa061c23718a2316413980c3029e0d7a061c015046e030c628403f802a2cf44f78c5518b2315c0578b5316aa25b41d7861304e600fc5e687f5046e314411f82390c4e116c0c88015046e314411c8c5518b2315c13980af0fea2f34313823f04821cf401f818083231b1c4d184fd037a16bc18c85bb00ee06445a4814f0b16) (ReplayFast.packedGroup 6 0x1e0038c4d189e25445bc8c5681373134352895102660bfc15f40678dde0622003cc5705c6279458d903318aa0b1c1d7900905123c6485c8ff5189e3e84700859b179609ac62c9099000a3b5c309831919ba03240ff81bd210618f418f80670136181c31084191d3a01ac1a68c4b1c2a079446f8a21132620bc39782c517b62cbc59f830b0bbe1bbc11084a1122e1e8c7458fab03aa12b469a8ffd0dd21c046688007027a1e72033cfa11c02166c76b81ff063e279462a8c592106032413582730632184c84c9033006e0ebc80490b91fea13fc16285df09421b9437e80672066315401b90091fea3e84700859b1dae07fc18f80c909fe0b142ef84a10dca1bf46288d0918b20c64309909916a627945e58b1b075e42e44c9842f105e1cbc4c18bdb125a1d9409584270dde1c2448b8e8b04c63b841e481d510aa30344f8814f0bb2096c23c85952162280c0b9881480cf312c70b84950cea25fc643841f0442049c38a85d904b611e42ca90b113e2303442a81d507923b840358267034a019a09ec95711e1019e03382b90b5e05043c9412798961c046a582ad027a049a171cc570c8e2794170c26b0cca3162163c2c718ad0b7e11886f507c90b1e5e582c705c20b7c62c864718aa32ac4f2826a85c32c6c4f28aff176e1ce439a84fc85bf0b1c6278c5105c20b7c62c42e1963627945a38aff0e72219216fc64718aa27941358cdc858f2f2c62a883705c20b7c16342e1906e2f2c6278c5113ca2d1c5ed42c7963627941638afe85bf31643238cab13ca09aa16ac6af19550a2662a8c4f05aa0ebc62b80cf906a0a240678c510972312a16acc55096e313c16a8c5118ae31643238cab13ca09aa16ac83518ae0a264a1893b10060a22067cbcb135a033c4c988bf0a690b1e39a8bda857700dc68142af964a269c5e587d50aa622ea0aac15518a90aae5928b5316aa086c4f1892885432ecc685429d9896288470a8e011dc21c9c2c1428989b61cca140cbdd109d09f617f821a84bf121469541f9890207e2127ce170b4d09264f28bd30cbd090e39786ca842331547fa80370e2d083606d82de83ff032430441fd8e7635520fcc45708a907be39a883283db08e42da41eb9042253c44c84d282df3a747008c4d1d1601bc0b741e59c021bfa0f0ca5f1739076e845832b213201ea0ebd0b31049070652f8b15186e2704625874b185506fe4ee88da82df34844d5816e832f10fc7fe419197da20841c9417f86fa23441184177934e2f64220416f9c02348446185a70eee03dc2bd411184ca11a40884157979a10220a9ccbd1895053e84c871882870c9447340c398961b0c3978b3d018503c60a9815705c903be0398e168187312c307833080db0ca40a4406b8b360c82007c00f18b5018e17484fe80af08f402b403b989a2544269401597a6278c286400f93de003c035803b189a018c00a8c5717962c443e984cd1806269c14f81a51942344c66289cd151634b40f0839b049a1ab462c84cb09920c3c27784d703da07942904015801e01ac01d8c4d053e069400a806d05621a9c0a183850c921d2c59e81028033133c268801880db01ac01d8c4d001e01b432480c3002a069459e8103053e1d2c26b806303de315c6018c511386313402484cd03b616942c6899f178101b601d8c4d00da01ac0d28063053e316426481ef1add01b601d8c4d034a003c62b8c0318a2012403184cd053e07842d2806d133e0054035803b189a069400789c300c6316426480191ab6091417a40c3801e01ac01d8c4d034a012403184cd053e207400a864701a223141db8239047e090406181eb08923162061cc5112d6315c60185a5134a025a031c9ef00c6191c324800f002a2cf43978102815b2f2c41e406393de003c00a8063015a29ac1de83af162210e43a28038815b018c05680c3001e315c5888bcb13e6269c2b5869b1079030e62b8bcb001e269c601806b0076313414f814318a2069400a84d70b6225ac11c8b110faa34b462b8c590c260c6416384d50306079417c81e1131e1962056c06300d600ec626829f028631440078e8b103a385412f8015015a034406686e120662c4459e874b0ad632ec6118c2918ae300c4d38bcb107a1afc2ee8c570faa22cc44f8a3d1796269c8418f1918b2426430983a108b242e44318ba90ab622bc68940ad802a01ac01d8c4d103a0a7c0a18c51034a25ac2d8823918ae003c6018b1100c6227c51c8097967a1cbc2f2407b8dce2f5c37e908b0e32427485986d080c7003c035803b189a0a7c0d280151622018c03d8b3d2172368c04b8a6b077a0f042b584df0b5207ac09b40978076313414f81a500c601ec85c8ab91516003c5888015029e13e40b780d10e9632ec5d48d4280c7018c04b80a106b5025e035800f0076313414f814318a200544e18097002a00ec62681a50b5a003c3a580c30196018c024829f18b202843098a53063235042d784ef09f214a426a845b06c20b8c62b83f90542075c3b28a8b0cb21d244e68cc509fa2e9c358409780d6018c01d8c4d034a135c2d48b0306c232640f681e508d501ee00a84bb002a01ec035803b001e00541d783c701e200141f583e1189a069459e847104ba012414f814318a2207414e84d70b6225ac07d85390e5e1efc15d85cf0c4a03bc0528097082d01ee7f9800f1622053c0b780d1019a))) (q (q (ReplayFast.packedGroup 6 0x16e484c81d90dc600e4501427595562ac44e041db98aa07bc7fa8ffd028e40248088037180e076c841416598ae2f2c6278007047224940b2425598b609542618c5884ab316c0038237047e09041a3825518ae0a246278c51168e31545e580db9636200c13a824500be036c488827c84eb0d4c10c8001195a09d45244289989e31445a380070472312c38789730e5212a44f28993100613d407ec4fd01f909d622d857284ab2c6c6278c5704aa3134352895100ce026a021c04d0085095662a8c5b000e08dc62883970362315c65b823f04820d1c627823918b2130c309859f063226f41398bcb0bf615b4270800504aa279462b8c51189e001c11c897305f2096212acc4b0ac62334176420f922209520f7d009006e21520dece011896385451085a6833b40241074007800e316a030c061189900fe700803e8277051c4f840b38e5e04ac58d89e5016500fe01f813b0f4506261d886ba82df264c524416598ae2f2c3ce8783151e08c44f187ed03a504b637a87b7102900e66258c5105f2220449e4007800e30b401c4113839e05943d08230813f184c04f841c81bb1f441cd40d581e208c201ccc57189e001c324803918b2130c65f8cdd11e500e66278039189a03ac4a886a517a62c6c2b880670856127434540b38d4a254405882de807302cc01c80070c92313c62b862d01aa315c01c80cf189d03566288c2b01b6035416a8c588167316462789dd02f6315c625872f0072001c3248bed0856033c6288cab0996132423a88391062087416088a70e161c74402407b8d5e337201cc0070c9231641418613213230a46118b1b007240244ee85c121723c646278fa11c02166c62b908302f611fc1158037075e33740de85b509963b5c6478bdd031203240ff8c511dda1f7c74e806b09fe0c7c2e982ad057a2fb428b80891dc20b1441c8e8b0792177c3ec806f1f56178466a85bf00f6001c3248c590c263b5c66e84cb075e16d40de897f21322c6c8048f19189e123457d8cd9033a088469085b91a6a0eec18e87150d5242c44f880b30b920c6405e407ba06603740038649189e27740bd83af0b6a00dc3098c5708fe3e84577872f0e6a385c143816f133a1d8c2dc89bb02260fc41f0807a81bb067409686e31f6e07540f78ff48073312c3978c4f16361f3c25d8b3d13ba001c3248c590b6a0ecc27c84cd18ae05ec5e580dd00721b0c00285170fbe0adc02a84e7050e26741cd426f98ae2f2c58d8c13134e1a6c41e40dd800e192462789dd189612ec62b8bcb0e5e2cf41d984cb099a16d427c828316361f3c6148c23114e1f7c15b86c301ba139c3dd87bd0eae0962130c5b904c2165a121c8f9021d082662580bb1692324a0feca5f041101ee42a8c0d21063fd47fe8c072022422c195909900f507be18c8c5717962c6c60989a707c21a6c41e81e995ca106c625849908ed00fe3d185f904c23a2c01f41e7927e035a0cec38914061f243cc40bd87960d9c46980bc832b25dc52441779c023ff47ff8ff50b9205dc2dc8e8b0b4d03c6628870712360ee2003cc4f000e03c40ca81bf18ad065641a89db18ae05ec5e58c59034e1b6a078c73b1286194462840ad9dae237a003cc4f18ae2c6c0f380ad13b62c6c2028c4b000e0acc62b819d0c8a3164627817b1b3609ac00280bf16a609cc41c8287070a1bbc078873512b2232c0ca8cb104e9079e62689510d4a019c04d4007989e315c62880cf000e3edc2e08f191f42313c62885d31c02166c77685c5063e1b7c0568b1b18ae06743228bcb13b6085c84c90b92066420c80481e918ae06743228c4f015a276c0bd8b1b080a312c15c81a518a22c6c5e589db042e31646cd826b000a02fc2158b5304e60e14143892d12b2079a0f4c06b1b3602fc21585c70fd62d4c14382c5125a1bbc3958735193a09c453a8cd5042225344ab846e83cf1bbc334419d989e276c62b817b075e067465f8c58833b31641358cdc83132f7415c87de82f72c6c62b8c5508721a6c52a4147a01200dc25940cf90062d1c21582c0815b31641de8c5713ba191c65f82e0800f001c627817b028e02b462c8c57189e001c0c4817b019e18b432389a71806250c59286fb0c2a11fc39d8a5f1a2627940ce86f7055d02b662b89a7015a07f2067c647077a033c1bc8c5882f7001c5928c4f0df605ec626895103de33c40f3417b989e001c0bd81e914be27943958209964a315c60189a717961f5415588a3073507a60bd8189000e2c741218c4a82f7001c0bd86450c8e279439589e518ae2f2c155850c82f7062430c8007164a313c37d89e518ae300c4d38bcb0faa15cc21c883d08fe0ebc1ec83e112c2303c4e68d130fc22b8454d817b079a1fb46258d850e5e1e2461a41898312315a0f3cc4d01d61a945e9838c83cb03e42bd413b9c5a38ac09d87cd19c9062662881890c8a001c0f381e518a206246aa871318b1079e6288189189e001c60186fb0e621ce4322813303621f644ca87ed04de0ebc65f8c5883cb31440c48643077a32fc62c4189989e001c0c48bcb13ca12bc4d3857316ee300c37d81e513ca191c17041e582061cac59081e705561fb445b8bbf03d2082442b86668313269c4f28bcb0ae61cd45ed4173989a1a9405887b2800f31540038645075e32fc62c415f8f9e343209ecc510dea246c0af406190420182099c6d71899) (ReplayFast.packedGroup 6 0x1a9458d8067013500560038c5b189e08dc6288239002a00ec62b40db918601b2053c9dd0e6d005680480150b823edc78c8fa11c02166c0038c5b1dae07fc18f86df189e08dc06484ff058a327466a8c55006e1b947fa84dd10aa420c18e8c57075e03e485c80fd18a2174c7768cb718b242644bf80db18b631643099099000e32dc07e8c55163600544ee8c57045608dc6288bcb189e085c8418f191c02166c76b80c909fe0b147fa84dd006e03e485c90090b823edc7d081ff063e1b7c64e8cd5047e090411c82b9014e385c08b87fb1406138437184f917fe2fe4139903318f6133406f88c117da342428b8b7d185221a451e81e707d9029e62d8c590c26426480480150b823edc78c8fa11c02166c0038ed703fe0c7c36f8c4f046e032427f82c5193a335462a80370dca3fd426e885521060c7462b8cb701fa2c6c07c90b913ba31442e98eed0226094447587150dc617648198307075611e405381410b2a101c85881770275036e74e806b1006072c20381db1ffa40cc8088147091a036c4f88c871d16053c110806f0bb2348418385b908f217242ca8603028642ca08bc2b90dea1c0c0968271084e24241d68bdc82270ae40038c5b196e2c6c00a89dd045608dc6288bcb189e085c78c8e010b363b5c06484ff058a3fd426e85c11f6e3e840ff831f0dbe327466a82390ff603dc37a857b04e21c9c48481cb01be101c81981da81f3001c62d8239189e08dc62880f918ae00ee01d86fb163627746018bcb1826227c10b86690e22199c34d875d147a25343f6826d12722b442f78c291a0903e662a80151e32313c0038c5b046e38042cd8ed7019213fc1628ff509ba07bc80485c11f6e3e840ff831f0dbe327466a80370dca0ebc07e8b1b13ba31442e98eed196e08e462c9099105225fc62b908309f22f2c10b831d09c20dac4048e8b009a093407b86f50b56101c110857b12b23ff4808814713e2053c19480051c2e136474e80f881fb313c0038c5b046e314411c80fd022e315a07ec113217242647d080151f6e3c64627800718b608dc700859b1dae032427f82c5193a0a741e48fab080e0eec2e081ff063e1b7c66a85bf196e31547fa8ffd18ae420c0a3831d13e21c642ec80fd060e23ac36941179806045a089cc5b1896044c62c84c30c2612ec2f384f918ae001c11c8c5b046e314462584470e5e2c9462782ab09c2342c44f82a11a260594381812d12f207ec3cd4117964a312c4ee84e11826342c44f80f70baa1c0c0968acb147a255c3ae84b115a220aa089cc5b18b2130c003823718a208e462a8b8b18ae13e427080fd800e316c11b8c4b18a20ca440440f9861a0a8c84686870ca6075a075c8e917ad03564ed8258817b1c0c0964061842e0daa01cc20d189500560038015046e316a00ac061002a313c628803880c3018462c40b38652093a053c007022d018662d8c4f002a029c4f2861306322c940bd826f00c20ebc0f440a78912316c3098319077a106c627801500c3279462b817b04de109c49c405f8d4a25445e9882101f100ee6118b76807327945a381fc802b00540038cb718b500560038c5b046e005462785fb18a1005612a800718b608dc01c8c4d189e208401d889d12a21a940f580eb18a2001c11c8b1b13ca01840338173180a2f3c37a813d1b56068c3bf81f1014e00543e58beb1846319a01ccc5b007202cc62b8c5b18aa0ebc6278007046e31445a3823f0482316400280bd101e035411b8c51092a2d1c12082391036246427084f904e6294c266824500be2924091899d13d22ad41dc40d5989e2f2c4f28b1b000e08e406a869b0e7220dc1a081cf046209d407840d598a22d1c4f28b1b149213f402182ff133a27a43508ab501a9036e5e589e51636313c352895110422e5c07c8bcf022502f65e58b1b01b61abc122805f12220bfc52440b3989e001c11b8c51168e279458d8c4b017625cc3978b391036057c62b8043900603f201ccc5718b231540038c5b007209545e580b32066010c70b89e5092a2c6c1d7803720123fd478c8fa11c02166c76b81ff063e313c11b80c909fe0b142ef84a1217208e44bf861306321d9457284112106088421380a5017a3144855876f178e334437a891b0cba1f2c3e482710772255c3aa820718ce30a453940bd817a075484c86e2822f01345e985f9017b313c0038e01009a072c3528951104202c40f282668167315c01c800718b6095462a8b1b189e316406f880f13ca12541d7823f048208e43098319017a294c4e285e7048a017c48880a504d60bfc57d8af10fc60bd2021cc5b00722c6c0218c57000e313c4f28c5518b2037c407823718a225cc24a83af047e09043098319183202f44e2842714a6029408b812d035e2d043d6837d041d010e8198c5718b231540038c5b04aa08dc6288973092a0ebc01b90091fea3c647d08e010b363b5c0ff831f189e032427f82c50bbe128485c861306321d9457284112106109c0529099025a1eb466880b3008500e678c8c4f000e316c11b8e010b363b5c06484ff058a3fd47d0829d07923eac0ea8c5918b63c6412a80390632316c3098c55000e08dc62889c5014a365201cd03318ae313c625872f0256001c11b8c5112e6288470a8c55006e40247fa8fa11c02166c76b81ff063e032427f82c50bbe12842e98eed217208e40ed8ceb2106)) (q (ReplayFast.packedGroup 6 0x19e74e806f0b363b5c0648c4f0ba608dc77684530bf63c6416281ff0646013414290b90082001411f8241033240cc8418037075e184c804825d047242647db8057047a04bc6778067035e2da452983e10759019e46680670b7210fc07a86e32152026424b82bd0a7a008c28283e91715019e690802111c212440334099a15242ac073811101322f9a09ec9ef189e2fb4044802f099a1bbc139835e8137039c04c8cd080d72fb4020802b18b631644f7809b0082316c0158c5900d6130c66e409b989a208430983af027501ae62780cf2172316c015804113de057474e8bed18b2001c700861319ba11fc0448e8b00de04f462c8c5b008200ac66e84cb21060ebc2da861308fe00dc0bc8f191c02166c0ae806b0b8e313c0028c2b09fe0b1428e80071dae3b841e482851dda27bc40185d32132015c04d8cdd0996420c1d785b5006e00341f583df025e0624246903281371abc1228199206604bc37d8b1504da05dc1f0892d14922f3c30e809b1609066651287a882f317ec627415d97da01040158c5b18b20ae40ae82b9008200ac62785fb028105766268bcd1042313c00a89510fea05742fd8c4e82bb00144f7828d10a606ec0db8bbb06a62d4c27e85b5125a08d20a0c0050fbd04be8048ff51f6e22e40ed86e3035210fa050cb1f179218aa020cc5718b601043248645026901c64018b471a8e2ce44b9872f0e1e2bfc5ba86bd0ed2292a020cc5718b6191c4f7864900560ebc700859b1d16098c2e38c4d0c8a42e431e8639196e31640b58bed017e144441c8831106e3c64002908302e601041598a791dae3b8446f8313058a19ec0978c5b0c9201043228c4d017e20dc038873509fa3422038cc5b02d632dc62c86490c8e191405f887d00560ebc05182b30a2220e4002883717da27bc050816d02ba2f2c58d843517b636741238071149d04be74e806f025e1cd427e8d08825f316462d802b0146039c53c8037201240cc84c8b211fea128437280a10dfa1c542ec825b08f2165485889f1181a07bc45c87a31d620084433816c81cf184c297825f0e01028662c8c5b0c2600ac00d80e68083316c65b8c4d0c92191c3228511017e20e4015800502e605ac78c8837106227bc85c863d0c72313c0a08c5b0c92191c32285111e3238042cd8e8b04c6171c62784ff058a14746288c5902d6184c0158005017e20dc4188c4d10722fb44f783af206642e431e8639196e001c43e83631dae0a6c77083c9050a0104395826d025e13f405041419d3a050439a84fd1a1105067458e010b36098c2e384ff058a14747768c51164205041e48ed71dc105067fa802b18b2420c01b90091d1631348198c5b2132001c14284a10dca1bf40a08179003e05746a587150bb2096c23c8595216227c460681ef117214dc1b3868e82f3316462d802b0d9e29d20bbc26d01410506819802b213231640038e01003a17040a08111042217847d6849f086a385a0b9c29b1aa102864cf89bb084e0baa020cc59210600dc80490991fea128437286fd008231648419009213217040238111042208f47db853706ce02841c3404182da007c0ae8d4b0e2a176412d84790b2a42c44f88c0d03de22e429b8367008105b630986cf02da0e0c24a8ac91455044629781110e0105ae32486450c8e36845ce8889017d0596059854c82bf31546018cfe82ab4264846909d2166353c412414398aa02446a38391149104f61b3867f0d5d004610c80111a8104ee65f85468253191465f4123898603f2048cc551806299c670404f97da0a1c522403f9dae380474582631dc2313401f8c4e805731540278c4f0056315c4018b7280eb315458a865702aa2a5a027cc4f18ae1f12018c3670cfe3502015cc5518b600c44f7802b0c8e19243958c5918a208dc322861500ea094c62786fb009e299c14380bf18ad013e62a8b150c8e192420280a30566316430a82e516ce210c3a58b270252013c10f84c709d2315a015cc5118b600ac11b82b318b2028c1198283191e313414081b30c2a31545f689ef012229ac38985468123314462d802b046e0acc62c80a304660a0c6478c4d050206cc45881830f562fb45098bdd11aa315462786fb162a315c6268c4f18aa300c3fa856102d61452018cc4f18aa316c0188c5518a2316c01582370566024462a8c5118b600ac11b82b3194a0a5406f8c4d0366235452f8b150246315a048ca5f162a2cd44f789c103820f9c3a58c4d036623540918c568063192432381e08057314462d823718b204ec6288c5b027a192448a8c55014618540158c5b18a2191c09e402b8afe1cec58a89ef056632e46ce824b006202440bc821f051600aa09ecc5b046e2fb462a8c59027a2fb441a8c5b18b2050c26684c318c1050e3328c58827b27bc66583c50e260bda09dc9d918a9048e6268c55179a300c091412d9d5e3ac411285128257313462b87f512a2001c489879703a606641ea40b392a202ca091cc550df60b5c0f18372822f1af417d4015989a254400a40598632104c1a48059043d044e393806a81fb0cdc6c340679d1638042d380671c2e024c11840f989ee1d4408640b391361a7c54940579f6e015a00ac82d0d31001e62d8007046e005462785fb18a1026e05283d280cf38040594015800e316c6278237002a315c0678c5080771bd4516401598ae00546278c4d12a2) (ReplayFast.packedGroup 6 0x48a029cc5718aa004462d804f18b20204261800701fa19b46264011802a014c0088c4f18ae312c38787290f761cbc4b9863b001202ec52d8b471672200c6a380430412038427a8817089e10b43ff87f3170a19340a58bf91329004600880070102013c62785fb000a1a32029cc5918ae04f4008808118b2420c62b804f00ea001c18c8c5b075e00dc30990090a6e0e54700859b002a312c5108e150226171c84c8c4d1d16057407f9033189e3b5c2e985fb0b123c641818c8306260a144b9810b1fea35dc37e80531e32316462d8ed7000e097418c83af002a312c5108e151c0216e40de8eed046e0f6420c81410be60ad4158812d01bd014e0d18d4d03de124c1948c0d0f7227c450180528217315c627880312e6270c085842707c227e41228a4904da267c175410b962a260c0868c17138103fe62d8011075e31643098007009e14dc040868d18c6039426584588023004462b40df9d3a12b2008c015120601d400840ab9aee007a03ac0150e5e312a008c015189631540088b1500ea29ac08a407598b2013c18c8c5b0c260054625897318aa313c40186fb180602444e1821b13021af4349893d021a01d43f989950ece2cf42ee407598aa08c44d2807481531c540a7401198b2316c309804f06320ef42448411014a364c4b88015189625cc62a8c4f10061bec60180110122270c2c882870436260435e810b0c362ba45738767034e35ec219401198aa1bec4018015189602940278c5b077a001c19a8c590c2625cc0408a7d0cca19bc120823f016a02a405585850c02118c67e8b150122270c072821b13020044573810a811f32746a68855063a1c540cc830708f206944f8832d202230b468a8f191a49014e38c8052803f068c6a68855181a0cbc68e8d1520222f5c6b187190332007c1834081802a312c62d86470c922cf4417406b9ac61c640cc825b003f11e43c781b48037062437e901100d6187c00d801f181a352c4f88641035206943b9406ba022187c60689f10e32066412d8479034a06d44758d2911cd013e047808118b2316c02784c319ba2e2c11c84f918ae00540354097875e20a2047cc5b0c8a013a040cc55009e00546258081167a1cbc62d8973074a191462786fb162a0ca462c86130986001c0c3809313de04541d981b901ea0ff45028239048208fc4d78b4b11223132040cc5918b6013c26186430cca184c21084f918ae08e400a806b989625cc0498096809f3edc700859b002a312c5108e150226171c62d909918b225cc48190090c26313c0e08037075e315c8418ed711be013c00a8c4b189e316c32381c1000e38042cd8a211c2a044c2e38c591206184c62b8ed711be420c1d780370ba6402436189731f6e426459e872f0652024c4f78d950bf60e940c3813d0926243449884f3014a3c64002831b189a3a2c3df8a0300d60b1420a841101f209741848423083e122c2e08a41008e088c01f8081047a060407f8239046e037c7768ff5037a22e42dc81ef1a3a0c7468a8715028e023a07fc9ef18ae1c1423f87df040a03fc4d7404fa0662cf43978329012636542fd83a5030e04f44868931014a3c6418d8e8b140601ac16284150612170401f823d03021bf438a8199039e27bc3248b670372013a0e7c30708f206944f88c0d10aa14b47fa83e103da037a0e0cc57189e315437d8015189625cc4018c03167a1cbc4e180930122124c48680f51302205c3f98bde829f0664606830713e2069423c40eba022187c60689f1029e06641838479034a06d466880eb11cd06ee327850b0dd506de85984a4836b42cc41d41b3a16615f20d4d0b109490696858883a83473eb42f04199a17217620c4c4a10c21060666a86e482f317d4373415d89f6170a097cd230b8504ae1eb85fe824b0f5c7ff4097812e312a091c12b189d010e6a380428223132c224410585aa316a00ccce9003103d60c08c4a80cb18f403240a198460282073c645024500ee01d8c4e81bf33bc62740c992d22dfa05cc4c3081d02ce6618006801330a4004409f97a2049204dc3c718b501be191867a80d70c4c33d4067817a280a032c2bd0171015e06f819880132fac00440418986184c1d784c508b100ae4f78b35065225cc5f84015802a315a006c3af19ba16d426586af001a0f7c04f4015808200ac62d8c5917da0194020802b18b631640358239189e015c6268015179a20844a882d7016600ec1188c4f0fea25445e683af027a20a427c8355067a074a032cc510c2a2d9411b836908fe13242658bdd13de02246268c2b106a359a02bcc4f019e001c62c8c5b005601ac2de825d189e17ec00289ef047e09045f680410c260ebc02b84c30af206c41b684c5078e23342c9859d005a148c1768265090a11a40da831b0cf2126c08283a280af316462d806b000e00ac09e8e8b1c02019c62c8c5b00d6001c015813d2172184c12e8c4f0bf6001411f82410472010415c8215034a337c0328909100e015c01d809a80af001c015804118b601ac62785fb000a08fc12081992066316484183af0c2608dc776823921323a2c0268e010b363b5c0648c4f0ba6114c2fd8f19058a07fc1918285007600dc80489ef10062fb47db8057047a1b8c1fa80f51fea10fc37d8b1519de16e4690842b179601b460089a712720df470b8a1f084e0c245648b991c5a3614052875305a5)))) (q (q (ReplayFast.packedGroup 6 0x1a2c4f28c51100602c40c88c5b1852308c3fa816b075e31642618cbf012e09cc11c8935128e084c025833f0462205c17a894b0cce1a742f8815915ba0ee40f984aa82b713cc625413f8c9e3c6409f40a998ae2ea462c813d18a1016e62b87f502d602a4061814118ae30b4054816b18b2016c62d823716ca132404386b50265050662a89cc821f316c11b8bd90c32021c6b08cd7075e280413d8567019a27f415283d0818727942668b5518b22d9405840a998ae27946288803015202c2025c947009502c65ec8c5518062c444d38720815302a44108c570a2e02c462580a918a2316c6168c5702d6030c27c809718b1030e062882117b21db44a3845b133a11b40a080c3071e24b4025815102b616a2025c231102e012a061cbd9048a1a742918c428163315c628880313ca2f6448780c30152208462b80b10a2d030e62a8c031622269c1368a98816331440078973121e316c410816b17420e5c25f889b0162268c4ce8231125a0be2058cc5b0fea09ec04b8c5881533e846168f19001e3a7462885d31dda002c18f8c5710062f640b58ba916a602a462b8c5916a61334628890f125a314441089e517b21fd41398b1b12a202c40b240a99896385c062864f02221fac16285df0152030c62a8c03134e297c0cb40a9a132316426689e517b23e848199083021e316c6258065092a184c8048cdd006e2e2c1d781cb0bee2b943b283e1083e049c7fa8d7703aa02a2087cc5508721a744f940c398a22d1c62b8b5317363144007882117b229240d480c316c215ca061cc5716a6314452484cd100620846148c2313ca1fd40b58b1b049225440588bcf0eea043c16780c30a9a21ac43787070472295c33141a991362d3c35988ee832f06a40cb40a98dfa07bc05441c1853e06c43408a63103506f6351863283772c4425141a996221f4c57a85490981065e5888371032e16ca0bacc550e8605d458889a71a75065e58886f31529064e11889a30392189c4c781dd17ee110a09fcc8303961a0409f417d98062c444d387f880c73c641628ed700c505ae3248c5a82bb25cc3f8414b8ffe225c16d84bf056e052a077c0ef0c9d05461828c4c81b73a7432781df01b6385a036c06d1c2d053e40d828e829730446254141838a070c16c413f8c9e3a746268e890bf235f4679412d818a1d2c6d38c4a8247188c342411b921e086a08bc96d1a8903967db823d01c9045626784d10ace0a02011c3e90045044e2e585ea822306ec2e5410b962a297c4e0406b806e4024476852d00d503fe3ac85cc81f3402401b80e4802719fc2de853700f600340098bdc80730acc01c40e583021702040cfb71a3a0202029c05308f101ae0f78d1500d5028632086350141038e08b8c4a8187208412140ab8e2a3034061406f9f6e01bc2e080aa818727c4050c199034a11e4041c307185e096a035cc0d20220cbc5eb806a80a706940f78b0e808f1f1c3ca403f985e191c590402f9f6e065a00ac6af0cc900466018c56800f005462c8c5b000e130c00886db18a1005600a8c4b000e316c62a8c590986004462882370c8a0ddc535802f162a1cbc08a402f98b2316c0088c51000e130c11b8150800f316c00386470c92005462589ef0869001e62d802f0186004462880a1106a08dc8418c57000a208462680371c0200546258a211c2a044c2cd8f190106171c51d82c51d160c24418883720123bbc84c8c3d009e313c76b803f1d3a06f414285c104c2068c0c080e30186316c0088c51014220d411b802f07b217cc4108c4d02820ad400a8c4b000a013c41c82a9000e09741d78c590c2a1174029818701261b0c4f78b3d0e5e009418d80f9021a13cc226804707520f6c2c0836e81c740cc37e80e198961cbc81986c313de2cf409f84e714061c540cc830708f206944f88c0d03de35347fa80df84da2afa061cc4f18aa005462580a1106220dc061872f04da2c5408a40c398aa1bec0088c5118b6028441a82371042313441c8d1f1062316430a80151896001c1de864717e6178c14184f918ae132c45385d1009e1f64397811b162a02443c281d1050e13d412381930d8a0442050cc5b18ae028432480be80b7016c00240a1802a312c3978c5b0022314411b8c5917da2cf41d9847480a7316418c84890abe18541de89710a6e097420c8c6308462da4265868908a21662017cc5718b600546258c4f02d6004462882370142315437d802f16861b0c0298c5901be10a458a8aa70185037e6288c4b056e013c07180e50d5e0ddc1ba840b0475030e55684e88143316c02983b517da31640088c510c2a02840298c5b002a312c5a186c30022314441a8837106220e400282370c8e1c74214870b0581028611b86471749013e15b896f0fbd00be017805318b6191c62d801118a20054627804f18b1014e62b801118a2316c00a8c4b046e30dc62a872f18b218540b5847f132608744188516809f31343fa882112a22f34318889d00a61584625823716721cbc30a847f15662fac43988710fae13dc49f8bf9128d00be626882118aa00546258b1514be27bc061802f0de205f439281d10f7231345e6804e8103221c2e04075806e05e2029cbff0141013e62688f9059208c2008c081009e004462c8c5b0986001c07e8c4d066e167c0298537012e33740208c5709f208e43ee8c4f048a0d7c2b486ef09fa) (q (ReplayFast.packedGroup 6 0x172c3f586d90dbe42645f685c113ca00dc8048fa12066315c0df8bcb1a7e3c6441b8ed7058a2f6c4058c9d19060604035872b1fe9018662885fb18ae2f2c03d80c500a617047db8fa1001e3a7462885d31dda002c78c831f0dbe3164033909917da00dc804903318b6130c322908304e63b5c17484ff058a32740c086fd012a385c09f88ed110e07bc60689f10e3201b45e589e516360182036ce8b163613846d6806d134e02a204ac9e5004610d203dc9e5004610d462540678472316c1d7812880cb2f2c62589730fea20845a681610325014e62885fb18ae316462d83af00ce12540628fa1001e3a7462885d31dda002c78c831f13ca00dc804802320660c64643861300ca19d4841841f00b609ac2f390990bee0f8476b8ff505d213fc16285df1aee1bf402989e50869014e70b81270c9e1c5440581991906096c0ea805280b7316c30983af063219d41b38495018a167c32284c30cde178c1ed823f119200d403b8a5880073144625897309860e5c02d84c30632312c0078bf7133614cc00186b7012a22b424c80a50c1a047c5d1889480cf312c4f280230869016e17c81230ff900ee67b803a8097003c74e80628047315c025802300b6008c62d8237185a012c626816b010e316400282830d69016e62a8b1114aa269c6018c5b046e30b45e589e5189a05ac0078c590506016c06580cd09de2da43578565078a2a2c04b8a9880b7316c11b8c55134e2c44601829f0efa312c5e589e507a2288c02781af06ba133459e843900b61af428d404798b608dc19d80cd1401008e62b80670c5a05ac62b804b189a30b462d8067213231647d0800f1d3a31442e98eed00163c6418f8e8b04ee02cc33b85cb0fd60b142ef8bcb206601ec47588c30fe633cc64185db01863b5c69085b90f8e04ac03a90830dfa1c540cc830708f206944f88c0d0576011c0928ff50b92300c4d387a50f222e2c01185ba81d3298c0a740c398b6314400281c080f705ac033804b189a043c0d581af18ae20e45e581b118b204740618c5700ce04740b5804b189a043c0d78c59133a01ea061cc5112361c1c62d8c2d100630a461189e500f603a406c800116a6328c6cb82d9166207345dd831b156a2abc15b8c4b17de198c0c1887f0a4222bc30640b393ca3a746be80b31c2e29b41c540b39d3a030a03dcc5118b6200c05980f1047224b403d89df017504764048c56821f019c6288c2d18ae200c0258c4d053e05ac0028a63051e08e4087811d0fee2ad40598b5313d104764048c56822b2f2c4f28c0300b5043e616816b0096313462b829f00ce0014147823918a2298c401899d101202cc3fb40c39afa385c5a3816e816727945588aab16362f3c58240a9963600ec3bc847280cf315c5e5800f00ce1fcc0548c510096019c62b8c5b189a05ac0598839036231643098517099a11fc139823909c102ce6168f19001e3a740258e8b04ee019c46181df0b961fac1628c510ffe315c62d85d31dda313414f816b1f4240cc62c800514c60a3c11c80b30fe62e845d88ba90986224c13988a0816702cc7fa8c030df61c8a054cc5518062c444d38a55012f31544f28439139a189c41b810917360bca033cc5118ae200c5e589e500ce31546018b11134e2a642b9826c80cf40247d0800f1d3a31442e98eed001630b478c831f18b6315c5e589e500963a2c626816b206600dc0548ff5012e20e40d881ab035e316484c861321063b5c17484ff058a177c6bb86fd018607540338fa103aa07bc60689f10e3206641838479034a42ac5ac851680cf07bc60689f10e3206641838479034a06d421d88e717ae404402385b91a4235f470b8e1516360b641d687d1084e019a04bc0a91fea30b478c8c51001e315c2e98eed0096313414f816b1f4240cc74e809718b23b5c17484ff058a02ca061cc5b009a320c03d880b13be385432740b3a10600dc804800b1e320c7c2ef8d770dfa316c3098ed7075e3a2c6269099000a0a3c148804d03aa07bc60689f10e3206641838479034a06d4854843b0a5e239c5eb9011008e16e46908d7d1c2e38540908119119a0af42838d2b0bee2e2a04bc0a91fea00dc62d83af20123e840078e9d18a2174c776800b185a3c6418f8c57179627940258c4d053e3a2c0b5903317422ec45d48c590986025c1398613197e420c76b823f009a090417484ff058a177c0ea8d7703de1bf46069099000a27c4531871900da0e5c5fb80b31116116c1ed811d15ca14cc625891b016101b684c8ff520123e848198e9d1f6e17044768d1520222f5c4738155036e067418385c908f216e40d990ad087634840368d7c81670e5c4648347028a222a054cc5b075e314462b8c2918462f2c4f2804b02d6269c25782cf018630a46118c5113ca315c5e584af059e012c62689a7185a0df437c8005015202cc13840c3818620e462c861317da0df45d286f9047202cc13840c39852308c62889e5179612bc1678c4d134e30b414f816b000a0a3c11c86fb016609c2058c15d18a101764ed8c55134e2c446018c5115321f4425783fd11f615544c886f90906058c530867507fa314423d880118b209b4261831500b902a60b58239126e1a0202dcb11134e0372025c05f18ae1fd40b5805b0096030c0a08c2d0fea05ac5ec868b18b608dc41089e519ae043c08a815a8097003c62b8bd90152) (ReplayFast.packedGroup 6 0x316c1d79009001e3a7401c8e8b1c2e35f4088864f004611c462580c5189a012414f81310ba6000c78c9033015a080c61582c51dda316484c897f0026184c1108fb70cf6420c76b8d2101fe16e4072823d01021bf40f78c0d13e21c640cc808308f2069485490ab13a21704022801f1fea0fac1f18b8b0a1219d2023c24113bd010e0218053011a0b34020c10701f500e60018c57027a316200dcc5b0006006c62b804102d600e46288619046e011c69b8c55106e20c406f4053968a06ac6cb4047967a2fb462a8b110e86145c5d28b5316aa0ff46294041807231544f78b3d0e5e040a01ccc5b0036315c0078003189600c462680468063314415980c5053e30ac1c2816b107202fa017cc5b046e1ebc1478a23107e156200ecc4b18a2186411b803906b601b200dcc5518ae300c401801b003a315437d8bcf0caa2a74085401d98aa297c4fa89c7133e2a8c411401b98ae006c00e816b18aa270c40181170122315a010c8390f020a1a00ecc5518ae000c401801b138600744b9802118ae200c00d8c551386351c41b80de804300845f680d910b500864b689810ed6124a00ec00f18aa315c00d8c591386351c4018c0300a6313462d801d0c26003c3618b3d17da31544e18973004619fc24a83670d5e010c000801707820ccc18b896d13022fec14380c715ca116c3ff8cb5014a1bec09c87b50cae2b3c1ee401d98aa270c6a3897301220ca44d7401b8006315c4018c5513de006c0b580bf106e09b4017401b9dae3c640078e9d1c2e044462d8053189a0a7c625877d09fe3bb432782032132316484181131d1635f462b85d30006008c4058c830036308c614801d06ce010c00080208037174c78c800f1c2e193c62d8053189a0a7c625877d1dda202c6418e9d022213fc1628203213231648418e8b1afa03140018c57100631546018023017e20dc3d7826d047e006c018845b086500be62a872b028500863a18a49050e289a00ec2c5050a40247f98c5520663edc45c81890dfa00742dc8d211d620084461843b0702010200ecff3058a22e462a802f01d603cc076818500dd006e14290091fe640cc7db88b9003600bc2dc8d21003a0084461843b086201061cf90330dbe14b40c48855008101660dd8c5480ab033435a405398ae19b462a401ba0123fcc00d8c54808f1fd462a8c0317da27bc4108d3f1622269c3a1853f10b617c434e86c115de16841798d008087031433f8c9680831bf40554035899a022462b403397da03ba014cc0b19a500660b0875e801302bc62a400393ca000c62681b100a6315462d8645001208dc19d80cd0032335a004cc5718a2033c0018023189a06c414f80790af201240298c5508e2316c32283af0012133c26880191ab604dc2eb802919520bbc193400980a6315462d8003189a06c41d780230af201241138a29053e01e4322800f18b2001466e8041098a240411f8241068604dc0d6807f17da059c36280290b3a05a40b682c28007014c62a80030046315c62d82370c5e191466b8619075e021c6b084cd099e13440238a4704f613bc3968a0f0fc9000e62d802300a631543228c5100aa315c5ec882118b2130c07e8151000631642cf802318b614dc32284c301fa001462b8cdd008209cc5fb823f04821f740198035198a0db40218c4b0f2e2ea4004400398b6315462c853709862f646288645001e33740208067075e0e5c13986130fba00cc09b8c4b00061b144b98b9f07ed01560078c5100a631540028c5b18b2130c5f681911042315c011862f0c8a3374020806704e6131412081c5068604dc362813318ae2f6414f81ad14c613c4447884903161e7c0e4898680a7316c32280231622014c11b805918b6014c62b89a7180619143fa8bd900aa316427180610e8613f202ccc4d009215e419d8a290196033454584ed078a034c5d489cc80a7316c03d8c5118ae269c6018c5b00461fd45ec8c590c4e138c3d2809501ce2eb402980591386243c27e405998b6312c02c817d131e2fda02ccc590b3e008c19b89a71806316c02d8bf700ee184c24a898f0a86016437c8656812b315c3fa8c03134e2f642718c51012a270c48784fc812b003c62580c518b619146288c570fea300c04f882117da06440998c57134e2f643138681029608e42f688f5032608c459d81c917062e24243407b804631342bc804914522a2c0d88227053e01e46288c5718062c44322800f139a2ea45e58bad173e13340968c590d0224045318239047e090403f8167132e0db40b48593045e08b437d86670c52246c3bc817e8047008c4f2817a80db312c062848f1895014e62686a311362104029406b93ca31545888c5717c610e2029c1bd1899008e01184b700a5010e46b80e88047315c62d80530046316400289db00860184684839d017e2d4c6268839050e0a7c1c284651021010e0298c57019e3142004cc5710062f2c00489e5167231340a8878710421fd44878b490bfa19cc3a0896d161a13f4021899d178a07dc40b823118ce0dfc22287c101ad01565ec890f103e1a7462582a50ef9014e029802300d60e74626829f13ca316c11b8c571b3602fc0df8b5316aa20e41438005052e0adc1598c4b0d862cf402a8c7e80d7014c62c806198b6130c36d405380a617047db8fa1001e3a7462885d31dda002c5f6802300c20e74745827701b6))) (q (q (ReplayFast.packedGroup 6 0x269c601802718b600b43ea8009179608e4017805d031a1b0421c402798961b0c59e851b0ebd006669f885b15d22bc40b88bfc80133154588881b0011001662b8019000200b411c8003005e314462d8bed10362cd400282cb15f62bc43fb83bf156a315c1e7881914910066804800f1d3a00bc62885d31dda002c78c80131f420c7c7db85c10dbe316c0168ed705d2114c1628c9d0066072c4768887006e05e4405800308c20004120823f047203444f78bed001a0a7c5e5801908961a4428b8d3f15be2ba457d8c59213201a40a986131716420c018808f1fea0f841f589a7075a19e4696804100510066001846101a227bc007876112f6312c24c8093003100060008c57001a316c016823f056e365c00180d1005e314400789731896123447180851f6e004c7d08e170c9e072c4768f191dda174c74e8ed705d2114c1628c9d0b82221c005831f0dbe01d401b880b053e298c0d789011a32090411c89ef17da145c69f8ae918b242640a6861314a6420c013802f019e3142013d0090cea0f847fa8031011d0006009802d18b600bc6288973000603444f7897512c6003415b8901047e365c0008c4b091a315c62a8bed10062f2c69f8743134e12bc5748c2315e2316410d802707da184c1e78ad3153500c68558a0316b202a2016c00301a2316c5f6800d0d0229845d24013800603444f7802f18a22fb400680130d02288c01884cd107e2eec62b800d000603444f7800f002603240168c550df608045f68ae915f630a456f8af102a612340fa824718aa2fb45e18c0302be13a42728a4916de1b045fe8995111e067c2f740318006199462c402d98b6003c5f68003005a011c02b402d98961b0c01840138006316c0078bed047e0904512860b00e6312a002c9ef17da001469f8c56800b003c001802f18a200140688c5b17da00340d8864b1202161c0e082a7119a08e415e81f9087a316400987f70ad2257c2f9802c805f316c0078bed001a0a7c00180d1185608dc19d8c4b0f5e013c4f7802f167a2bec0a94031967a006407b875e8033312c361897317da01a4287400d989a017c00c8c4d000631640188c5b0b5a0034626806a801b184c00183bd01a208a4407834b18ae200c3fa847f0b6a00540068935048e046c625403198b200646268c510061009601282288063000c62d83bd046e315c53e871b0fea1e9462a8229010e0d2c082402b8e822bec03e4019801e2fb462688210006316462d802b077a184c4f78035047208dc11f8241006211d401c800f17da208462c800301a20ef44f78475072611845c5801918ae13e41a788e30d56126462586c300c900e662a866f09f22c4405340358006316c1de89ef18b2184c5f68c4d104204ea018c3bd01a228940fa860b0932312c4b986c302a61d7c298816115f602e42ab400597da312c63480048057316c62c8bed189a20840018c51046e18541de89ef0275006600183bd0c26003c5f689ef006a19bc27c88210a8e090411f823918ae0064007882117da000c4f78d3f0726015c5788adf15f61fec1df85f110b5006662589730d862cf400c4023847224cc6ac401f98aa1be456085188037312c3618b3d0d2e2dea009c3b517da10f448d80f108fa257c40085f3000a23340fc84ea800b312c3f380050d862be406040059aea312a001c003185a00142888c56800b3164001800500c217ec628400598aa000c2bf8005000620d461680bf18ad0016002800318aa0b7439d8002800b312c0028c5b0532313462c82370c8a0de430a84c318aa0d941598003185a028c1e189ef17da315c5e687f502ae1b345aa8941185a1d3400986510206091411d86828027063c10d400598a217ec001c01b18ae316c0098c510c320ebc11b800313de2fb400f801b18b2315c00280030026008c62d8c51053e00c4015816b017e20e41c282b7008900ae0438c5b046e041414180548047316c6288619075e08dc62589ef17da315c018801f989a20842a3816b0269004e00d8c5b0046003c62b880300723134009803f168e01c4015816b18b214dc02185bd003d010e59c870f0e5e038c3948b490ee2324a01fc03f000a006a01fc00f002600fc0218c5b00361cbc0118039189a012414f847118b214dc02581af16d2148c04682cd01f602943df8b3d08bd012e009804b02d625cc01f80448097006c62c9083007e003c62d83af0c26000c00980430632008c29b9099072a3a7401c8e8b1c2a35f4327872f12e609dc626829f18ae200c2e98f19206616c41e885a900963b5c0268eed0a3a091419c8905050a1b1449e810d084a339469085b9034603e437e80e0808b1cbc24987711975010e3978973030e27bc59e83a50652124c4978771037202da01fc0130072313414f801b18b6008c00780c5008e00fc24a8c590c2614dc18c820b19a500fe0c38bed063601cc41c83850232048463e861318b1007e0628049053e11c4021401398ae033c0078e9d1c2e193c08980391d1635f40888023003611c462580c5189a012414f813118b609740018c571006174c78c9033201200dc009816b196e18f462c909912fe184c05f8221210620e441b812f070a05cc16282b301320b447768cf319060a1400f89ef02d60ebc01f872b179e13f40bb401f9fea35dc37e87150332020c23c81a513e230340f783f50f16068a009c01b006e) (ReplayFast.packedGroup 5 0x315c0028239046e08fc120880f045233f421c8c5508ce2cac1228c03134e1f5429183110012314402c810112322a9455383b88013006c62c40058002316c00185ad18ae2f2c1de89e50912003414f80d10d02356414981af056e316418c86130e36005412380050002316c0018c5906321224012800b0abd001662880131b362b7c002800318b60ef40008c570b5a279462c80131b362b7c38d8bcb0012091c62d8001000616b41de80d118b2184c18c8bcb0cfa277c23f80bb014a10046258d091492260c0158adf05fe1dac22f400998aa269c00c4005886e106c2088c4b000a02942138afb15d236044a486bd001202f44a2401b8c26242c20d808b05fa0c045298605016a180200cc01f01b9004e2668664801f18b462b400b8c5a315a004cc57179613f40ca400598aa315c5e589a713220372000c0030002003c41a89ef17da151462d800d053e00142db85fb18a100160008c2d13de2fb400681ab035e09fc3f7835d18b1000662d8003077a315c004800513de000441b843880132f2c0178c51001a0a7c007800301a2000441c8a6318b60e1401187af0012094425487db0f5a1fcc31180a500361ffc41b8bed18960e943618187050e13f444681a11a71002662d800301a200043d78241047e118400986ab0d2200340178839000a008c62889ef00420024266826b15f62bc41df828713c20684054400980060004017800d1072008c628800500123fd44d380a8801303dc0768fb718b6000c068800f00021ebc410804d000a3e844768e9d001a00bc41c8063047a17044438f1918a2174c776800b05a219ec03a8bed00460a7c53189ef08c200240f79083063a090411f80130d561a441c282ad057a402401b8ed71d163454808814718b2184c4bf8b8b1a2217dc00c8e171afa34842dc85c90c060c940508bc70ede00c43808d0904ae30a401d40219796035200dc46101a21234355801919b2104402880850a4500660c3831b1991004e0018461179603444f78c5b00021ebc120823f005e3144006829f1072298c011883710422fb462583a500362cf404984f3030e09a425e802b02923164010828709fa205c18d86230d22130c153824d016200f40d0897b1312026c13982f11ae2122c11188f68013314421e8b3512361fdc23e8ab510ee28aa002c00301a200043d78c5b048208fc512860b1896061c0178c51001a0a7c41c8a63074a0a1c0e381a10d86024c5f6882101ea003c07987ff111a066c45281cd12263262000cc5b00060ef462d8bed000211d462c400198ae001462a8b110002000c4f7800f17da1d0c4d38c030032003c5f689ef0002001462a80131622)) (q (ReplayFast.packedGroup 3 0xc0008489063210442d68af315b62b9c5768005185a002441a80d118ae10e45e58a15048a04240d384590f1a005c1a28cfd08ce006a006c005001a314445a8c59001631540048c5b0002000c62b8c031006003c3d38bcb0b5a122418c861302ea104448c87ff1ad900360028c2d106a316c0018237001a2bb41e281a718ae2f2a006cc590016315462d8237002200040018c570b5a004c3d381148017000c0008c5b13ca0014616883518ae2f2c0d38c590016203c332400b800608a4000400998b6000c000800d000a25bc625896918a20a7c2db81ab003a002c04e8278800b000c62d83bd000216b44f2848901a2) (ReplayFast.packedGroup 1 0x189e001c00180010c8e316a000c00318b60ef462c8c5b001631540068a5f0c26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408400800a000000080002000000000000010008000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408400800a000000080002000000000000010008000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408400800a000000080002000000000000010008000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 100, 157, 175, 205, 207, 219, 230, 235, 242] 0x408400800a000000080002000000000000010008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)

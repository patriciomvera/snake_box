import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xba1540e815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63ac6586b)) (.fork (leaf 0x18628c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcad8e240)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe618c29833) (leaf 0x13683c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x128820)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0x133836))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2bc53827) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11518f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43a869) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbbd702de)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x85)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12c828)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61b435863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3945686d)) (.fork (leaf 0x13a2444688b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd259d338)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762744d88b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b23544c859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdfdb824c)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x640a813024043084)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xfadee25c)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235462855)) (.fork (leaf 0xe21a433849) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822844f899) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13623445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xced96242)) (leaf 0x17a2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023e4748d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646b899)) (.fork (leaf 0xe21bc3382f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd219c32863)) (.fork (leaf 0x1d22a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdcdb224a)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xbfd782ee)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x6704e)) (.fork (leaf 0x1ba2844e81d) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12d8aa)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3646b897)) (.fork (leaf 0xda1ac3282d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10a13d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2b452825) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e2444788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd5da4346)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da39471865)) (.fork (leaf 0xf21dc33837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb6d66234)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc778bf)) (.fork (leaf 0x17627c4d81b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xeedd63aa)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f636c6985b)) (.fork (leaf 0x1e61d439863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63b47586b)) (.fork (leaf 0x2022043c861) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc758723e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1322240c809)) (.fork (leaf 0x17e2844f81f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12f82e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c69893)) (.fork (leaf 0xf21a433865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15226444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x121892)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x15a2944682d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x112a23)) (.fork (leaf 0x1b22644a889) (leaf 0x1458da))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5388)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc35867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xba16c2a853)) (.fork (leaf 0x1111a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xdbdb024a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbdd742e6)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x5702e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149862))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf4de2258)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1101ef)) (.fork (leaf 0x15a2744680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd45a1246)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e6394718a3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb4d62234)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1b627c4d893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xed5d3254)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2b45582b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe0dba24c)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de3b47586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xfbdf03de)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 17 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21e434867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x14227c1081f)) (.fork (leaf 0x14e29451883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19623c45883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd0d9a244)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x116a2b)) (.fork (leaf 0xfa1d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb0d5a2b2)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e440879)) (.fork (leaf 0x1722c454889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16625449883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12681c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11e80c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14a864))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf8dea25a)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21b43284d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e23c4580f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023f470881)) (.fork (leaf 0x1422744d895) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf0dda256)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e61dc39833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148689288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe3dc024e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63bc758cb)) (.fork (leaf 0x14622c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x120810)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfedf63ea)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c69853)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x130830))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15224444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xcbd9031e)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1da2c45688d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe5dc4250)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda1ac2684b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14224447889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12589a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e43a839) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbcd722e2)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x87)) (.fork (leaf 0x1ba2844e895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf3de0258)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61ec35863) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15a2744688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x123816)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d639471863)) (.fork (leaf 0xfa1d432855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11a804)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12a8a4)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021c437851) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x15e2b45588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2744c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe05b924c)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1111e9)) (.fork (leaf 0x102a03) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfb5ef3dc)) (leaf 0x1121cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 21 4 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba35462895)) (.fork (leaf 0xf21a433849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf616c1d81b)) (.fork (leaf 0x1822844f891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13623c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x122814)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d439865) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x129822)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xee1cc33863)) (.fork (leaf 0x1722a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x12e25449883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdd5b324a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3585b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc0d7a2f2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x6b056)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf7de825a)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023c4748b1)) (.fork (leaf 0x15e27c4888f) (leaf 0x141852))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x124818)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfe1dc39837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb7d68236)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc7c881)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea19431825) (leaf 0x12b8a6)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da394568a5)) (.fork (leaf 0x1762bc558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe35bf24e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f63bc758e3)) (.fork (leaf 0x20220430841) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc7d8830e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x19222424809)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xfe5f525e)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3646a855)) (.fork (leaf 0xd219c32829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1922a444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xcdd94242)) (leaf 0x3643c85d0b616628849032)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63ac6d8cb)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe75c7250)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3582f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdc5b124a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11d88a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5b036)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf5de4258)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21b43584d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x10213d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1161ef)) (.fork (leaf 0x10f18d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd55a3246)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x139842))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb5d64234)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2744a815) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3ac718ab)) (.fork (leaf 0x2022043f879) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc658523e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4781f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xfcdf225c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1962ac45883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1cc32855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb1d5c2b6)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xea5cd252)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x143856))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239464869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc2d7e23c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12e82c)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd8daa248)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da39462865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x20238460881)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf1ddc256)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe45c124e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14624c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc9d8c240)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c868))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xff5f73ec)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x13a2540e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d632c5586b)) (.fork (leaf 0x13224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xcb58f240)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61cc31853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1622b45288d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1288a0)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba16c2684b)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12581a)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e43a859) (leaf 0x125643484))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbc5712e0)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x12c8a8)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61b43582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2444688b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd2d9e33a)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21d432855) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb355f2bc)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc758db)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12a824)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762bc568ab) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdfdb836e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1101e9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xfb5ef25c)) (leaf 0x394368670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 21 4 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21c434867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844f899) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19623445883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcf597242)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da3ac728e3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e46c8b9)) (.fork (leaf 0x13e2744d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xe7dc838e)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xea1cc32863)) (.fork (leaf 0x1622a452889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x340580a012223846010) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdcdb2362)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc05792f0)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x6a054)) (.fork (leaf 0x13a2544681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf75e725a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee35c63897)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d452825) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2444788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd65a5348)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1dc39867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x11b806)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4d81b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x12b826)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61d439853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d62b45588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x20220438841) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc758730c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x15222414809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12f8ae)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd219c32849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19226444809) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcd593242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722844c889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe6dc6250)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23646b899)) (.fork (leaf 0xe21bc3584f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x15229c52889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdbdb035e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11d80a)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x5a034)) (.fork (leaf 0x1422744681d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf55e3258)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21b435865) (leaf 0x132834))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1121ef)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x102175) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb5563234)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x110a1f)) (.fork (leaf 0x17627c4d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c6585b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe0dba372)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11f88e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x14620c11803)) (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xfc5f13e0)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x131832))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xda19416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19626c45883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd159b244)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb155b2b4)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13e2744d81b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe9dcc252)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22c454889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a626c49883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdedb624c)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23a472869)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e88c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf95eb25a)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21b42682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xda19426845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e27c4780f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da394628a5)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb956b236)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2744d895) (leaf 0x148860))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xf15db256)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc31833) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689510))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe3dc037e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1de3ac6586b)) (.fork (leaf 0x18622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x120890)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xda1341680d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xff5f725e)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21a433865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19224444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x121812)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1da2b45288d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1101f7)) (.fork (leaf 0x1722644a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe65c5250)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b42682d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1101a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xdb5af24a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e434839) (leaf 0x126645274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbd5732e4)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x5602c)) (.fork (leaf 0x1422744a81d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf45e1258)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 19 4 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ac3182b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x15a2744888d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x123896)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb4561234)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17627c4d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xecdd2254)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021c436869) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62bc568ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe05b9370)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021f43a83d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xfbdf025c)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba35462855)) (.fork (leaf 0xf21a433829) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15623c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x122894)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf21d439855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc758e3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1298a2)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c440871)) (.fork (leaf 0x1d22a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13625449883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b3364)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc157b2f4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x72064)) (.fork (leaf 0x1ba2744681d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf85e925a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1da1b43584d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x20230440841)) (.fork (leaf 0x10f1a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e27c4788b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d2394628a5)) (.fork (leaf 0xee1cc33837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f478881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xf05d9256)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x114621440))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac718cb)) (.fork (leaf 0x12622c41803) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc8589310)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4781f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xfedf625e)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235462895)) (.fork (leaf 0x1d21a433865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14227c4e821) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x11e23445883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xce595242)) (leaf 0x1111b3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1b235c6a8d3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b22e44c889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe75c738c)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238440861)) (.fork (leaf 0x1722a453889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16228448889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdc5b1360)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1ec3983b) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbf57723a)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x6604c)) (.fork (leaf 0x17a2844e81d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12d82a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c63897)) (.fork (leaf 0xda1ac3284d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10613d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023c4778e9)) (.fork (leaf 0x11218d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd5da4246)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc39837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb6565234)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd219431845) (leaf 0xee5d53a8)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762b45588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63b4758cb)) (.fork (leaf 0x2022043e879) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc6d8623e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xfcdf23e2)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61bc3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ea1d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb255d2b8)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1b62744d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeadce252)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646a899)) (.fork (leaf 0xde19c2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdf5b736c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc357f23c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12e8ac)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b43282d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63dc79873)) (.fork (leaf 0x11018f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da39452865)) (.fork (leaf 0x106a0b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba56d236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x5)) (.fork (leaf 0x13a26c4681d) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf25dd256)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x115623444))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe45c1380)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d638c6586b)) (.fork (leaf 0x18624c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xca58d240)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xffdf825e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 18 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x77672b81dd1cb1046e52683528233046408d868a864f1c2c38481848627200c1894323933a26ca190c5f914de17ea18fc7070e0a061218dc67112190c660db820e862b199c488431390020612188c109024606a2089c11303510bae4bb897b13c9056e0ad81a885b70bac4e942d793a20b6c51f82d685b70b6c4e8430f852a0a3c0c14157906a055c41d430d821e0fe2185c9d90df225844a44307843228cc1094305873e0c0e25b848685f712e44c189cc85b3210c16c42ef86ce0d34176c2fd05fe060a175c2cf10420b6642381a885ab273425b807b03990b463f487ed03090b3e4e9881d02b62082166c4a10e410b2e17a82f103050b2614c824c858f0b8417381a6858739e47444239847232e2159c239196d0ac611c8cb4855f08e465942ad847232c20f4c1e917990a2e0f48bca851307a45e4428783d22f1a142c1e9178907ce0f98bbe850707cc5de428183e62eea13fc1f3177109f60f98bb683eb07d45d0427b83ea2e7a139c1f5173909be0fa8b9a84db07d45cc426b80162e42133c201167d09961008b3c84bf080459d425d84022ce212dc1f1163907de0fb8b0c84b307dc58541f983f22bfa101c1f915f907b6577820303da2b8212bc20315b909564e2853c84a7270429540fb937e03ea03ec9c300f909463de89d6849f25842b5872a849b0d7c1a642498d8218a4349423b838e158c3fa855c847332b40008cae846f22ac45681848463271c3498a5f0d2108b658a8b17045315b44e541fb8afa27520facb9503962e5a0f9cbb3176a04420f7cba3143a2e920f5cbcf17a2051a0f4cbc103a22f0a0f0cb831702285c5ac40c381862db2005c00b16fa2db40f2800b03fe08045be81e1165e2cfc5a8800b040207c45be81e116fe2d945b38b59169a2cf41148b2c83cb2d0c5098b4483c32db45928a07164d002e11681e904022d040ff8b3303f62c8c0fb8b1303ea07940f581ef03e607840058e871d0a2a8a005c00b156107860f08abe83e707cc56441ef83de2b5a0f5c1eb15cd07960f28af683eb07d458241e9840207fc0f881f703f22d545ab8b45167e2cbc5988b27163e2c3457f823103da07a456f8ae115b62b3c0688acc84632bbc2f98aea845b08040ff81f116d22dac5ac820716a22cfc5988229963a2c545018b16840f2d645a18a0d1689080e1018acb038a2b32101c1e9159d080659a81cf166d07fe0f881fb164107c60ff820103e207b40f48af115e62bac56f8ae115b62b3c0678acc840307e458041ff83ee2c3a0fdc1fb03f207d458141fb83ee2c420fccaf900062bea0fbcb07038e2c220fac1e503e22bd20f2c1eb03ca2b920f5c1ef03d62b520f7c1f303de2b1a0f9c1f303ea3a147418aa083eb002c55741f383c22af20f8c1e503da2b8a0f2c1eb03ca2b4a0f5c1ef03d62b120f7c1ef03e23a0c7408a9e83e3002c55641ef83c22aea0f6c1e503d22b420f2c1eb03ca2b0a0f5c1eb03da3a0473f8a9c83db002c55541eb83c22ae20f4c1e5158207a40f58e7d1cf62a620f5c00b154d07a60f08ab483cb07940f48e7f1cfa2a6a0f4c00b1551079655b81e193862aca005c9bf154900260048a5d0015077e0048a5b001507760048a590015075e0048a570015074e0048a4f0015001e0048a370015001600289f5000d074600289f3000d073e00289f1000d000e00289ef000d000600089ed0005072e00089eb0005071e00089e90005071600089e7000506a64e289c113c1069e4e189bf13bd06164e089c513b9060e4df89c313b5060600589b5001105fe4d8800a82fb26bc005417b931e002a0bcc98b001505de49a800a82eb24c400541738fb6001a0b6c7d9000d05ae3eb800682b71f5400341598fa2001a0abc7cf000d054e3e6800682a31f2c003414f8f5e000a0a6c7ad0005052e3d5800282771e9400541358cba001a098c65b000d049e32c8006824b195c00341238caa001a090c653000d047e3288006823b193c003411b8c9a001a08cc64b000d045e30c8002822b163c00341138b1a001a084c58b000d03fe2c4800681f3161c00340f78b0a001a07ac583000d03c62c0800681df15fc00340e98a9e001a073c54b000d03962a4800681c7151c00340e18a8a001a06fc543000d037628e800281b7146c00140d98a32000a06bc5170005035628a800281a7144c00140d18a22000a067c50f00050336003850d0009032e003850b0009032600385090009031e0038507000903160038505000903060038503000902f60018501000102ee00184ff000102e600184fd0001025e00184fb0001025600184f90001024e00184f7000102462738008811f1324004408d898e0022045c4c5001102262338008810f0a2c002408585120012041c28500090206141800480f30a04002407584fe0012039c27d000901c613d800480db097c000406984aa0022033c25300110196128800880c7049400240618242001202ec11f0009016e08d800480b30454002405781c6000202ac0e10001014e043800480a3019c000404f80ca0002024c063000100fe030800080770174002402580aa0012011c053000900860028023000d007e0028021000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x371a158c2b107da36da158c36f1b890abe15783ed1b650abe1b78dc085130a2415783e319ad0abe1f88ce485130fbc6794287850e0a241f18cd485130fc4671428787de33c2140c281050e0f8c669428787e23382140c3ef19dd09fe13f828107c63342140c3f119bd09fe1f78cec847308e413f8411193909fe1f98caa84df0acc1378411193509be1f98ca884bb0ac412e8411193109761f98ca684b30abc12c8411192d09661f98ca484af095c144809d17560a0212bc1eb17ad08b6116828704fe09bc5d4422d83d62f52101c25d07b208b412c820304ae0fd227cc633139513de45486270df212521eac90d08c227421e6c9c70d8a0f52191c1c5079903ae0e5813f021603aa004c009064513d60e3833489e725f44bf830d1399070e0db81c2849309244e34305860a276211dc5b50de608ea278c5dd14ca178a277c21114520852276c9cb0e52299c393407d809e07ec03e448f8ad2073c3ab885f0b21122e4ec848f149a122a0abc15713a913ae24789d8890f121c4ec449189222762274c73b1399139e39289ca899b1c8c4e544cb8e722732264c7351399001e00387a8898f1a544e34317862e274a262c0010f69130e0eb89368983231c4eb41df83be13a225cc1cf0b2112d641e89d4896320dc4ea44a7907e2752252c81f13a509860008260894720844e944a183a6227224fc1cb01d50c7618e89d2893b074432f406b838e01aa15bc2b7139d12660e28026856b0ad44e7405f8006017a24ac1cb0c3507560ea89cc857f0afc4e742bd857a273a15cc2b9139d123646489d68913232c4eb44858d22271a240c68b138d11ee34989c688f31a344e34477919a275a23ac1df13590b7616e89d085a70b4c4e8447390762752237c83513a911ae4a589d888d3253c4ec4467801226ca232c94713b1115e39089ca889f230c4eb444d92a22762225c94d13b110e64a489d884e712244ec425f838e15720fcc00909d507960e586fb036e186c31f89cc806f00dc4e7409d84e602745c58b810c1e2e0a04ec43904be2db40f2825f16da10e404e81f916be2d1c12e83d9045a096410183f504ae2b644fc8ada83cb2d645ae81e503f102765a1809d16890e466b983911ae9112605780ab0305110e3b8856b0bbd110660286c9180d10fe42c885f13c90fd61fa8aec84bf097c5ba43e987d2393221ec3e91c9510e612f8b76845b08b458c43d987b22ca201dc9cf006600ec15c44319c4e1184714442f9a3e0ba4690442b98ae1d2462c44279ae621246ba4081939e0adc04082b8883f0b2c1b18352882f1b540d781a9082b00140d344119926090c648440f98ca319c62b8c59189628d4621440d8e66273215dc2bb139d102e0878400881302c426c821a880f0d44521834a87ef211442089e487031fac3f78303860627621acc35906ee0d52135c459025e10a2132c66d0ce60612121c2430f42273212dc2210421081e0e081bf030508061bf838103ff15ec2fc41f5865221244e941f38cfe1a040c241f1838a147a0f7c67b0cee06120f4c9cb0e5229dc39240c39396257c3138720801707bc1fb81e903e607dc5d881f504ca096c00581f103fe08045c88b8117262d0c10380c3168a2e0c2dc8b1681872c7459880c3168a2e0c2f38b2681872cfc5968b3d16a62d940618b7884b7096c5a6826b03c22d82132c26b03c209945b28b7b00162e4a1fbc1eb17b507be5f78bed07ee2f740f78bde87ef07dc5d68283051609ee0f58bd883ef09ec1fb825f16f607dc1328b6687ef2e3c12f8b7516da2e345c18a191701097e0fb8b6316c2081c0fcc1ed169107de0f6825b169d07b612f83f7080e07dc0fc83f503d9101e1168b1a87ef0f6459543f593a22bac0268ae887e7327c0038ca087e333640028cda87df274467382a719d10fb66d683411b5d0fae4e783eb13ae38744908e1e87d7271c70e84471c3d0fa64eb8e490766391a1f3ce6903be39aa133ce71001239ca132c25b16a6099c1ec81ff165d096e13283e7045a096a1f3c3d916590f8e4e88ccd04f2332a0e6c1cd13990f7e4e5895f07bb18bc39043db820a06540c743d9964a07ec59343d793b2257c376894e87ab149c34a43d38aca1caa1e8c72713950f3e3178726879b1654292851e879704440fd873103990f262c9859503090f1e6fe84131bfd0f164eb88c91516232a1e1c81b13a50f0638f89ca836306c44f143bf920e29fc48743bd891a27621ddc5af07731e542fc43b79142228c0c243b58d1e271a1d9c97313950ec62fe80f1075f18240d4439d81620dfc1a7428d885a10cc4f1409f813e028c0c1408f92ba0e62046c005011e0234146439b93a62084545882281e317f407885f8873320744e94397918a275a1cac905114a275a1c9c6e10dca27921c8c855109e06a21c7ca1f03190e366058c20871720fc5358838805300a44e74389904a274a1c3c83f14da20f207bc1911442062a077c0ef01ee17fa1c2ce3103ae38ca1c1ca2f04210dee11e831886f3252c544895086eb0d3c524834a86e7350c6ac436f9b76074c6de43439ca60d0a1b5c39f090d0d86525848e868f1cf44e641dd83ba39721a1c1dd1cb50d0644b89d4867717fc5308600838727340e189cb0e861cf2199c333138d0ce62dd85c50bfd046608c89c6866b164c2ae433382620494345415b81fe056a195c85113c9)) (q (ReplayFast.packedGroup 6 0x1a562b58398871329941c443d187a2298c2c846938c0e15bc2ff469188aa10a227ac57509e916464e587430b210f464e587430c5a0f4231cc04708be043c0a181868c3f06140f786390c3d1a3e3c2877d042604ac4e3412388ae048c273426184ee09821b8c68f06e2273a347c88b13a51a3601784988d17021c19781a6864315ec1904689896e124a319c23d0c651a1e36081a8834b30140d28c06899b315c3a58c58845b11045f983f083db272c3a285691396133453984e683c307b40f0822c8c93088432489ca8d0b34a4341ccff1a2519f660286dd180d19a6314824f8efa093a32fcdfd11be37fa32ecc05033a301a30fc2370c3d0e2e1c589d487fb0ff451f84008cb7271c31486dd08f51966423857108e5195e6f08df08cab301436a8c068ca730b461a4115848a084a07cc11501f2128a08ec4cb023a1032152c2a5053e060a328c1b3036a060a327c2210256084a253cd491aa103d625380f508dd1936112821f13c5192e2258a9708d519063a086408c9318bc4e346478442271c11383cf1395191624a8184824b04941e8461f830a187c24a4643838a081a320c74713c918de6b58d808c6b32ec1388cbc8c670514107463181ca037c2fd4319847e0c62311c3630699039e23c80e708f5187613289068c3737d470341f583ea069a274c56d0a2e077428d825706860a0a0e1c1b7139a13a453681c28c331d140d4461782220fe230ac7450971184e12389e28c230a9414f82068c0b0d44523834c8bef30d462545f58ac6097a0b9c173096917ce4ea857b08e6055c08985fe8be300040c245ef872e049423b45ed841e289c10a44e9939a18f43a184e88bd304d408f84e88bcf180c53585fc8bb3181c2b885fe838706dc0e189cc8baf15ac3be85da838718f40e145d588ae03e41e845d18c0e15942ef45cf93ae10d44e3862f12421222050c0a1014a060a138c25104e2274a2e3c0a1014a160a2e1c62d11be113a2c5c1b70b1517063b786630ed916fe337866b030916ee3418685072d0ea645783a913b116e6085849e8b4f04a424f45a18ace181c2ef416b891205ac1cb45918c5a13322c7c76f0b1b19c43b6458b814e15fa2c4c95f08710e3e1c7818a8ae70a64052857280af00ac052812d0931015602b8055090d161e3b681b70f2627322c2c1bd0376060a2c1c3a7074a060a2c0c1950332069a2bfc23d044204ac10d43b38766275a2bec9d912ba227c21c4573805a052424c42ab8b4e097a154c2a90556060a2a0c8a71152061229fc6ed13950f6670083d88a2737746f742af9b9e368c15745119af23632287cd4d1ad114366a68d628a17349469d450984b2343a283ccfb1a1d0fce67d8d1487df0fcc1f7450598ba31c2281cc5d18ed14066188c4689ff30c4626427d84fa3082022c04517f913f65f18bfc882301145fb43f197c62fda1f6c3ed07e2144c6e843ed87da377a1f8c3f1055e14446d243f187c6143c6c743e3855a14346bd42ad855a142c6b242ad855a14246a742ad84fe141c69e427f84fe1044693427f84b20fc4688425987c6096413f82ad19850f8e1f18cfc84b313f412c8505191113f627d850318e513ee272850118bd139614284ff18910a1614284fd18650a1613e84fb184509f60f58285181907ae022827d17f1011613681eb17c9009e007800d038a01141878026882f1b3c0d58416866b200c2af81c70dfa15dc19a44bf91321502255c98911c90fae4d5892887d326ac47143e7935614fa07ec4bf01f90a2e27284aa83db07b4145422d83da2dc411683eb171109b60f6826d07ce2dca1c2c38507d1146628c83e88a3b0e1428e456d8a3214722aecdfb1c19156e6fc8e0c8ab337e470545579bae37aa2aacdd71bd1154e6cc82b28aa335bc6c3454f9ae236122a6cd6f1b09152e6a18d5a8a93346c69845479a3a34ca2a2c2891a0d08e663e82388a8731fc11c453d98aa31a229dcc5318d114ce62a8c6a8a5f30a461e400b80163062295c00b182d0a2e5b8826c83db0a2c0f68b4a85172d1c5af42679cc2099a141ce5f04cd09ee7308e6484af397c732409d813a3002005c09d0016300a0fbc25717cd0276295827b05160a0c04e81f7175d14ae12b8bea8a3f095c5f442679cc6099a0eece5503b90fa672283e88a3b390c1f4443d9c8210f228dce3f08790e1670d83848a3338641c243f59c2e0fd228bce1507e90f6670983d88a2b38441ec43ed8a263732159cdab05650ac66d482b086df369c1b783ed1b690dbe1b78dc28a2714442898da107da36c2289c36f1b7d14466c5850f9aee14366b0850b9a96142669c85079a46104668683f187c633e2144ccc905110a1e66382868503331414043ef998209fa1f1c2ad07de0fc465f83e3199d0fc61f88cdc87df0fbc6754239991e08e2137cc8d04dd0976645825c87e7321c12c42ad8a0a0ab41f98c85082232521f9c3f319451416637850398b6140662284ff985e13f660f84fb98120a165fa827d83d62f82136cb87045907ae1f581eb050a09f45d38b8504d907ae0f58bd287d72dbc1f3cb4716b5080e56d820285872b6410142678586099c1f38e6e84cf099c73b42c385860fac1f38e6c87d7099c73a4385870a38bc1f58e24870b0e1471c43f587ea38b41f58e2287eb0e1471b43d987b238ac1f58e2087b30e1471a42b385660fb46dc42b386de) (ReplayFast.packedGroup 6 0x206e059881a904b27544c184bd1399118623089d08f0b1e144e547cf876e209205dc0bb0f9d1c4e38989d68e77165c39d41c3835e070a3f9c7eb0fe500264928008837312dc0dc475b886a1d6a3d9c97d139a12f439b42e585ca2762397c0c50e5d089e11082270c9211e21e8c3d113951a3e3b8868e8b1713642c542ab8de6158c155440b896e102a254c3b309510a86150883485f30e9417c43238a6e0c8a1e3cdfd1bfe0f1c3d945b9874616e2015c0a3005501ce039808507f51efe13889c10f7d13f628f84fc90af090c3c983068daf1b5c4e64851847e2732426c6fd0df221263ef87dd030907960f289ca907f275c4ae816a907b2584225483b92fa112a41cc3a10746060a1c3c38713a920de4e5856b07bf1df41ef483587420982419cd9505610c2e4ec88ad061520be0a1882d808e1262412c18503de18fc3748808904320844ec4823913e257422648218fd6258440fc6ed0d3920764ea87eb12fa11ca40dc0b50305206629482b6902f271c29286ce9013189c24a480793b213641de464b8c9627623fbc1b70d111fce4b087c78dda1e923c0c9cb0f8e115a01ec9cb0f0218bc3e3803c8b9b17344eb47e586fe0d5a3f1c0b300d502a605480ad03051f861db83be8aa7154c2aa47db83d60e3432e432f865e275421389d28fb335f43ebc7511b220dba3eac8d51bfd1a1e36286868e1b205c40c83968b5304c40d4432f9ae60cbc6ba455d9bb237846fb855d0ada07742d483430a361c3428b47d392d611d23e8c57b13a91f3e1db87b90989144628882ae8f9b1f740f947cb910621ea3dac35f13a5167e2cf855f0dd61ed23e4c133026e060a2e6c62f12320e5a2e2c9cb076617342e282cd0f8f2a0c1e042a7854e27423e1c9cd188210ac3d1cc4b18c10aa605982a88d2b1a544e940098f460022200c3f900f210023dec7fb0ffe06123dac7ff0af2097a17cc2f9051f098c1478260881f319c2078c411895199610b8a09041d07c6332852503e11ece20c89e28647199419147b198ae1cb462c4081939e0aec51c82b88077020401d81a68f5f1d2c6f247ad8d721eae08683fc8f53159c0d445b78b6e16d40c245b9828216e227cc9d709f2113a3d3c7030f4b25f44a9427184e2273a079c0f30981074e0e989e48f431e4c20647998ee2272a3cbc6b90006069a3c5c96108ad1e264af89528eff1dfc4e547838496061a3bfc6f507bd1de627c89d68ee712dc25e84688dab0d8c17b86048373276425e89d50ffa112a0d7c6d5037227320d5cc05180e06ac0d781a6875f181c1d7476b8bfa29a43004769939e09a415f475b938e275c317892108f11b3e4e3862f123211e2026c04d13a11afe2cd85de84f309e44e842b5939e0ad452282bc89d304140ca818c8713274c1c484a485870b0c2744519858614621f6c6bf0d9e10c4101863507da37ba2a9c6bf0aa50abe36786bf055d0f6616183d88a2b0b0c28a475788621b3c35f82030c6a0fb46f9436f8d7e0dba28fc4310a3d0fbe31a83ee84b310c431a820304b23452140c635050113ee218820309f631da143c635050d151631a8544808b080c2188044813b10c404e4509840610c431a850889cb10c410184e4855b080c31a8431055909fe10184310c6a09fc69d4411840610c42084755840610c427d8c7084fb10c4101827c83d710c410181ea84db10c4101826c83c310c410181e0850b10c41018285189914be005852e8adb0b0c2b6438585860e1228ec2c30a390fd616183f48a2f0b0c28b45578d9e155a2aac6cf0aa90ac635f82b085671afc6cd82b28ea31b3c6e9474b8d9e375239ec10d093d1cee3b887248e7304fc0a181828e6f043c0ea4219842e285410c47358dea1bb44e6823d0dbe285410b4733881e30ac61a47319226245c4f2472f818e14d41d84723938e0f3429386c50e451cb63ac875503511ca64e586e70e4f1d140f447258f2a19e43b644c7938e131c391ca7507691a5644186948063273c173803105791c7e27189a509dd0a5e14b829b03051c764ec870312fa119238dcb830c1e2e0238bcb430b362d12164c4dd05911c4e2a0852b03091c460a2870f847a085a386ce091bda37c2385c7bb03511c264e385250efa11e237dcdfd0d7237fa377c203086207ac1c6827d08822fca172c89f13461132171c2e305ca278a32cc2c704ea0b72298c65913a9148e298852303e11b9611e86e1821e063a36fc6ed0dea27340dc823d04311b6e2178d1319ea33fa36ccd291a5610bc67a85068daf1324541840c8dab1bbc4e546d38ede272a295c9d712ba07de3dc8396801710c429586d103ee002a368c65d17b91b3e6e483a91b9510c65d189d709f22e92161c43113a1080e36782030a520b0a367c9c7139e0b0c01c82028c6b18d44e746bf9b3e0dc46ce45a99cce099a0fbc1f7013915d62d4857504bd1af609c845308511aee2208bde807b089c3248456805704dc0154029807a00a424c46b991be23740d446b7828a051c48345ad830a07bc2d645c38b86275a2d6c5ad0a6e07c2231c46308aa243a0f2c1850c4e07bc4e58185076e079235ac36306ad05b62d485ad0309054e0b6815309611ab64d1889f12a500ae01584988d57038c07485fa81a3034406785f88d5317fc07085f882e705640b9469d93b225f432545dd94c6177234dc60b0c1a2792128c9d304a2))) (q (q (ReplayFast.packedGroup 6 0x35422b0c56112991a1663a825c857f0afc4e7461b8d0a253215fc2bf13f60af2161c61b058526266fe89391bfd261e0c282ab8aee0aaa4c2c42f19e9142e283850a93071ba4375818490a3273c1b382b687bb272c4b883dc8e33315c38c8c5880cb083c03282108a2306bc3768851041d0ab610182ad1abe109c288497f8a4e1824278458d8e0616324bac69b09e1258e4e38667123221da380c70112c525ce121866492df272c4b8896b8c5e1e0218cc0b1063125a64e386c50a4e0ed2072c0e50bbd030e4e5856b01851a1668589d1139e33dc217868492cb0dc4441834c901319dc31f880892c715e444d439b85b2159c1cd495b86e2220c1a749598ef2127a36cc719034d158668589d11a02344c36c44f58ac213d24abc5410cc125563dc839892a31ee41c444bd897a12dc226494f8a6e0612497c3af0e5e14d4301ca6b0c05247642487db912621ea3a5cc5718c11c5e0e781a88d2b087411982168a131424285463592e20f4228dc21d046a085a218c6eb09e90f8e3dc869485ef146c1a142af923a1c5c3ed420385ee1c5c48e874b055e18d4101843107c636322aec92f0ab91bbe48e87170ddd0b0e49782c287db0bdc38b891d0e960fb23abc2f7123a1c5c3a587568a170bdc2854259923a1c5c3a5825889f71c5c48e84fa8a970bdc2a5437385ee0dca022c7170089142638b891d0a11139638b891d09c90ab617b891d0e2e1d2c15644118e2e10423aac717123a1d5213ec717123a09f20f5c71703d5078638b81e0871b24741c64285923a1c5c142452f923a14ba005c91d001630a461f41dd925e07721a1c92f0685253617b8d3e929724746134949923a30924a3c2f71a8112464ec8491146209ca4a2c2cf12510d2e1bf80b1069518663a18618804f00bc0134043805e010a4a1c77907811126224834a927f26a42d2876c86231dc444185a5062109fe48e82f70e2e342c13f49399186073c35c44f98ef2130454984f8926f24643388906926b230c1fd49338c4e216a498c91d0e2e10441c686d104f9140e281825c8b1f111c483406380c6069a080c7930dce163a076c10101da127a497ce4f104a394217bcd3505ee34d44ea87ef1a6d0bde4e982f71a6d103e628840e824b04d409247198e92079c4e643118e32110c2ed80e5062124a622b831109cd24864e987e71106128a48ecc1b035e3072399c9cd1886313c39948ed939e274c1aa836911d923e61b388f8922b00cc173808092231ebc6fa482780720ada294c883104d141628283ee807314a401c89c6921f1e3c003490b98ae078c62c46df814e04ac11086de8f47079c6158c59186a1e8a480c23f016217b245fc4dd117d23ee1bf809b069d23e61bf809b06a513160c287bd098923de180834a8f6b20143fe87eb0f6a0d4a479c71716da1c6c0f5426d8e2e09b2478cc371896204a477c7511a2d23b62b583c291d71bc4379818484db1c6c13648e985b220ac41886a891cf2434546890a91cb0d5450a835291c7160c07548df8eb223562b283c0829319fc24a414182820524176436586b60d92467c25d18c231d2030c061034d21e643c8464919b220c2b588269197274c2b588ca84bb1d2c12e43ef8e960fba137c74b04dd150e3a5854284731d2c11c45098e96142213fc74b04fd232e4e98961073121e6542844c888f111c4e740b790f202dc1a64499847a083a021c0af00861262464c497093622720efc49b03bd1e960b58135035101463fe87a48093012402881cc880b043c20248c7809a14dc0c3446b93b225843f5846a918b165c3b8876c9013228c404465398ca103c21586529187106c20e81a691831cb44e548bf8e22282431946e3980a1b8c603481398c630ac2804797883a1e5a2d4c0e70b5211ea407c813101e113a21bc437139d22f64e585630dfa115a330c66113a5219e29281848f531a1c31782308f2f106c3cb46618f520b6a2a0c9d31086219a05cc09501721984312863f0a8122ee0a3837a9173005c00882ec91631be437e8184915f18a43a186c1093922b64e8845f00960b4a455c45f0619217e4ec880508c9111e22389d71232271a2d0c85f14be1682454c221138e25c401e474b99061e14640409d8e9602743228bfa813b02746094645980a301c5f98a2c8a831504322462389aa0bcc31148a7913e275a37bc57b0d5101d603880750639021e043808306390dae37386f50dee27344ec84b705e613541b548a5938e1dbc367430d896e0c3244ec19b032e278a44dc56104bd22664ea846f151e12c244bcbdf09fa271c607865c87070e0c109488d89460da44e7486185222182445c7930b2e17fa440c243047a132a2c6c9a50f26165c2c6487d934a07cc3c9884b8b2e1db2263c9c70a4e131a195c84b065521de4e386c110eb18ac23d486b8f1a182c3014805900a2752433c7bb0711131e07184c68a7314e4169486384e20afa1b2c36513c521861af835490bf159c30385e090bb0e841d1881a863f1f743ef831e8c3b25742aa453d92321872299c53d0a66315c62c8c4f188628d4620485b93ae257c1cb48598fbe241a2abc971139515564ec8439150e1132159c2b30aad0a06159855484bb0974140474b813a30522abc74b0aad0dbe3a58de685130dbc6bc8d92850f0a1c31a82891a1120d61438d048ea30a1c681436f86de1d42158cd970561) (ReplayFast.packedGroup 6 0x26a515c18f08021602483c919120d1d5634d888a84bb139412e447398861d520d2c9d5112611ca041cc05180e06940414a27858e020229fc1af093214fc4e64a0d833201041c749c99036194424c485f85e6217a47fc23f0ca217b245ec4350d791f6e4ea889313aa0bec25b89cd0af61aa23bfc34106fe176205dc2a3017519be2d781408cd71f9c3ed44db82ae1862224c27905a50bee17d89d4860b0bb422440bb9396136c18280bb13ae279c37a857c860b272c3b789d712e218bc05d88bd060a19bc33589190e250c164e589d70ede02ec3bf85690c5e135c48c839f13ae227c41f83c5139e27bc2d441418f262722080c5af020102ee4ec80bb13961dbc4eb856b07ba06bc4b8862f135e27344ec84d506020c1205dc39f08b2275c4ec84d5123219c44e5876f0ad60f740d789710c5e26bc4e683050282273c21489ef01761d6c506823111fe16ee3dc85ba9443276421c844d035e1eca50fc3270871287613b84f294370dcc2a6491f923e1f4a50cc36705da026a16fc27505c20b7a354c6a90be5285e44e818e93bb16040c945e9826a27742f44a158ac60f72509c67d0dc606a2508c76f0c5e11ea309c5690e5508d611a86128e9715a43a549fd8cbe0e6c37d48fd93ae272c4b7862f12e215a41e2816b0b51136e26d89a513b1136e1cf89d70546136c4e789ef0ce223f44e58a0d12e227f205dc0bb141927f63dc85cc817727f405d4a0f8af62732326c64d043513b64e5862908f6049c2764a0d939615ac3b783dd102e23aa505c56b07b928263848184940f16a424445fb8c0229c42fd484b8eea212a41dc9d90e0620ea502c37705ad06860a284dd0851020e0d081a680e3020c0384a0393ae106648c889f072d104e20c841313c501c603883fa907b276437a883c833f067c4f1482390462762500c2790715076e0ed82e293fb09e4455498785a2261a116c22d13f31b4448447d58faa37f24fbc6310d561212291c523030927d6282850a93e7013402585f893e3273425b810f0399101625b84048e6f273425b873693df10d4135422d89fa242411688b48c4b18941cb49ed8f2607fa224c37f089115ce023857293d7090c08e49e9913e1e9a4f3c7eb13a9136e26d89a513b126e64b886270ad61dc439049af9372272a448cc6104dd0f4e3a283d28f870314316874a8f3b34b42a547918a0a10ac4e5464f814e193a321c0ad120918fe31f82d083cb190c0f246d9986a1f0a239c57b08e5119e4e88d0b085e26ba17ec7910cf2140a14fc89113021e742334267853e0bf20eec1dd04cd140e3b8893e84bb140c36c825c925f031449742b19afa0ac23f2c81b06f5026e04d87e493c320d468b49df9afe0ac24eeca6d068d276e1038221043526f6373861909d926e62b587710f011d2e37386190e550a0e1d9895d04e5044e316811284af095c14141ab83561d2a366c92f12ad1b2e36586cd13c9265606883b692972954139494985221f9202bc05705dd251e0f083f0922b34b445b48f99aba1432387c2ed060501ae03d806a8dff25c44ab463b82561c3a310c9d108bd052645186ff0c4218ec0a448e38dce2312409c7b10a090b5667a82d48f2f35b46c041ad980a06b460342d587e625346858506837b06f416a45db908e12d216ac9cd04960b520d5cc43139a176c0d588128e03032406086608b3b16743804705932a3012183c7c9060d1ab66fe87971bfd15764be86ac863f0dbc2ae405193460c7c028449d8c5a127217ec2fd04c1046e441811a8b1b06fc00988e28a871dd42c640b9817a1c1405c42878a860a1a11cc239050d15162a1854484f708e42a241dd83ba09ea12bc1dd04ad152e4a3854a91bf251c6ab48b7928e355204ec09d129509be63d826e916b30444a44809916a272c45b88df0f2d1fd64dc89d88b5b21242d6461f9162187a2c3c1af0b0d144637a85108e6b24544e740b789c602da05dc09701751ba60d7873484571e1411545758fea15d227cc6e9101110c62af843084ab13e44eb40fb8ef203ea09bc04d04a9009e09b802687df26f41f747a185e60d8c30245f5939a15ec3d040438536010a2bcc5790be91f4e44487d28eab1d541f7412d85220d9c47c8a4d11f5010e096804293931b9c3b64369839a014c0ea411b86d2046c4ad49c598c2140a4dbc9b711e1270e6ae8d66925f031c49749c185e6093227dc88713c9097627d825c937f0d8c1658604897315c425c4603875e180c1d842c38ab20b0a1c6c38d09fd0e76148839c937b30ac3aa49bb85e621824dcc8b108d5247644185991239225e44b8948929b34ac4a645b58b6a21224dbc6d918c10a5e14b868c8f47041c0d341ab871a00143d181aa815b1f7c3ee87ce804f02b401346d98856310a2f8c5f11035078e62b8c5903c61b624dacb5917be271c5b6871b055d176e6218c611026176c3d841e798ae31643d881e703c610524d9cc5718b2079c0f182c693630dbc6fa450b99ee273c4e88d0b085e142a2edc6550719039607285da84b7029c12d49af9a26264a4d6cc7904dd26ae6fe88c31bfd24266078948920b24245498904914f111c453890c8ed30b843b4461d93b2227c30e4995882e301a2bac5630ae9264e694894c932327644b086fd087115d63758574931f0e3461b4515871a140221ec515068710f41a1498d9a02344a4c5cd29129a)) (q (ReplayFast.packedGroup 6 0x122e46083c0886f20943d9870f03990f564e389190ce21dd443a41d193b212dc1b0419d93a2074406680c9018a12344eb820d041208140fe80b5139e0a440ce843713ae08244d2889f07aa275c44f89a513a2273c148848d041a082410281fd1396247c4af86f514c21dcc22f810f0f121ff41c0880513a61a244308359092e126c3e343d5938e246433887750c560f542b386dd08f506764ec83030b1e12dc1798331021a1e1c3d6848b13a61de43cc83b304aa09c40ce82bf124e0da4163419d938e258c48c8671031e067423d46dd8dba1b923e3c37d142d1e264af87890f8e1ecc4f8870f80a628aa2c7c70f13b110de4e8848d13ae083410481fd08a6273c1498931085210dc21a89c70ace1dd4315847b0dba1b822b3c9a7138d06760ce86dd138d123624689ca89730ea4210858e877707ec1dd42e18ace12e214ec2e105391836306888f0bfd123644d86f513b20e9c1d2881a88c3013423086b3030d11de23b8a77091925ce3178696921730ac12e489b913602cc05a89d70b06212a134c269057d226e05980b5134a160c4ec484b94c2276220ac6711095068e48584150f61016e0d189e280b3016c02c818e8aef066452744b98c0e211c25c4327904a25f4275425f8b6226a43f3825e846f27643f589a5064e287c11b85771135097e441889304be21ea3e8c3410fa2222a35fc56b0d7d24c63f68671138d1c5e5f98b590e3624c2264c121024e1caa20bcc07180a315c62c87190eb2105a051c71901450a7613482bc827b04f414e868c868f0d1c17d84c883231fac4ea40a388561ec44e680031216069a016ca3712e61b5a008c0a3005a00420c7c18f13fe064233ec57b11261e4c2d785fe810719f438b808294eb081c2494a738ce2051c24c46d9836e272c61586d894db06bc37a830294c3227c5304a6b8722000c0fa410580c204140d34a69938e275c3178919148609945034a67904a25f41b04a6192be11a252fc9d9040e252a394c9cb0aca1ca2526c2f309aa2912521c9d70c5e24640b54a3b8766257434482f313a528d6121879b03a9196632c81a6945b1ce41bd4a0f81761fb44e345f9848608f450785f88d331a644eb48f98fae23e46bf4a238af603421ebc9d9113e0f5a4a5c9d912960ef2206c111021e1032377c9c70b7e11e2221c2f3145909864e985a511061dc42b5826108851b8622a86e0807300e44e742af8dde0abc4e34a19911a09c415b49fd93a6030406482d90fd612924f7c59911260cea413c9cf0526209a4dcc7850ee20842129c9cf0072094a4dbc6f11371097612e89ca923b0a4450c48fd91fa271a43ec7e712391c0e381887c84fb09f44db4011802228d24dec27d147513b627689c6928b27f44e947c3819a1f0a493c9bd139515763fe855c923f1bd451145e9949a275a08fc11f0bd11fb614989ee8af31fb42bc42fd8dce0bf2471c79311c51c060658700914f10d4453486f88c2249a3c3c3a703761cf21b0c9d906c2121a234c9d908d22a4421c437986f22762224c341089116763c3891e84cf0e94133458d8fda1672155c7ed0555003e007858c83eb07d46b9422d948608b234ac1b70d2916ce34089cb03e623ac2af82cc8863007400c8082869304ac37242d38ca218ca012c2dd004a0b4a130c0e51289097e12f843113a2273c1a282a714be098413189d30ad6272a12fc9d1139e0d14432886f054e097c42481cb10360d2413044318abe272a1a4ca6713ad097e12f857713a9097e1a4834510de16cc12f81af0fba1f7c5308431139529864e68a610605299e138826313a60e644b889ca811f09c4131808f13a5269e3ba89a685f706bc17d8941090d29960e8839094c718ac1184a1f943e2762030c18f00460182530c8b11395297e40d81cb109129763c3847494b71e143ba821494b3039c0924a23934a1cea201c40314460ffa52bc271062d07d66ba832f03e916ae1d781a90ae218021dcc5370b560ee2528ca511395294e4e586ed14a3257c1e84a4f8082062a512c61f03510b264e3877d0d9d068670781a1054627420d0c805144a0c4c40182c9046e383c42e81cb103611540d084471396383c4e88a4f05410b263f589d3100a1ff470782c9139d293e4eb8271126528967078a2505462742512c9d1149e20043f589d3100a1ff4707880304ca27444e38a25139d293e5278e0f0fd6274c40287fd144a273a527c9cb138e14943be86cf13ad289626e82c910ba22f2011c18f0046061a44bca25031108b61168896934f271c33188769077275c317895f02d51c764ec89a70ffa20ec54a871c87bf0c7411483df13952936317895f0911292e0c18739008e064a18fce3b063d29262c18a4784ea22aa50aca15139529161d9895f09211dfe3bf89d49487242422088968f5712dc3d54a4185f625f42434a3f814e1e8251ec4271a910f6628983d8947726dc3424a399afe1f5a369c2290da6115a3c4c6f50f111e2e3c589ca83b3043c12581d88d3318bc42d44c38d32130a51bc9cd0f261b5a092c5d5024a06a2312c9d70fbe21241db8624860f027c2f681c1060d0c3e0c1830f146b1ce44164a178256285a116c51f17e62fec1164653986a1ccc6288652860f0884183496b93961df44b545df8ad6220c2ef4a338682224c1a84a318522273a4dbc26d0a3e2fec4848c37050a26dc4e54a2d86c6) (q (ReplayFast.packedGroup 6 0xdc4302433f939a0e7c03c43378b0a0c0a193c8eb0b810c6e49989d685fb29940fa407988160c3403c805283bf088c267844503bd0b762a38d0b1a2d0b5e13683f08587043c2b342838ee215ac4b887c284e7043c3c141ab83561a1212fcc6d0db21a1212ac7e70f9508de36c826e845b11dc4eb420d93b20bcc40341b992be06e2104c1b70c75081609c80b10a22272a0fec3b7148502a64ea89d903fa02a405980b50b06054c4e589cd0b361e6c17989cf0af6274417c89bb040e080452086d70d5d02a64e789d901520be44e840a983fa276405489cd02a60e9c40d41e593ae18b409a87530e9a1cc42444149812e1e6c2d68893144502a64e589d709f202a40fe80b10b3627640a48361074e206a054c9d7139e272c2cd89d9036e06fc4e689d50b3e02a417c89d08153081c05481e5038a22840db89cd0f3613e42cf8893038624bc05681e50bb206a40ffc7c50f6e13120fec4d913b107260aa8192833b313c632419591a623644f241498f36209425b814913a9056631e88ae8293224c2bd81510dae14dc31e87bd0291054e4ec81b703a105463cd81fe82931e6c3ed411d803e2752083c3d10e5206a2041c6e30105040e2b585e4818f246418d4085820606540c7401f93a20814106848d018e273400f89d9060607f41048085040a083424680c7139a007c0e8811d13ae07f42d880b1020d021622f89cd00a609d42028085067e0cdc16e401f818e2734087848d13ae0834104820503fa269444f89d108be007c3b1867f0d0219c433c8313138e10dc0a4401f803e247c4e54021808206640c9401f93a2275c4d28a3108be031c4e6810f041208140fe802302a605441a089d108be008400f8659139d05460a886f51395054e0fe8209018e273408789d10ace01344eb89a50162047410281530ebe054400283af0bf607ec4f8884b1395054e4e586f51189054622f80531096272a029c9cd021e008c39b89f100a604120a4c4651476254a083c795125e27344e983810aae0b642a083890c0606a44e787b913a2013429b81cf0efe0b8414882d7046e230416384b7020e075208bc9d104ee22b2063c5b1040a082410689d7091a04740ce8153016a02c406389d3016607f412f89d1022e01343c989d30b1a054402689d30b1a15040a483b30506257419389d909d6072417685670396253a0a8c3af0fa205444b889ca82a31a743608159009a274c0e58689125e05420acc2ed054a2904243835503920dc4366856682a314dc16c89510309045e3c989d30c0615044b889ca818f2744106815313a61fbc24682050fd6276452080b10f26067408e820903fa16c41c085f502220ee40ce820d02a6274c3f7848d040a1fac4ec8a41070217d408889d113ae0a0c06380cb0f760b0c2d881fd04120474058815313a616343f48a8f041a123410289d70fde0a0c3f589d9148227440ce83810bea045c44a81110fce054413988d70f2615ec30685e710d608b439882fc82a3274c4eb87bb068227441068205050602cc1048255093e0a9447689ca822f04442bd888b13da12c41d7815902a2045c139818485870b440e5811710360b0a1dcc603009a159c29b863e839304440e485f485fb266c3bb87d284e7117c463411793ae228c08b84c082a72744058820903fa16c40a9889313da013413982fd0d1109ce40d80010e05054e139819d040a08342468a670f26054c10481fd0b62217c4e7828f10c2206c100804d0f321c9434442fd85fa272a161c27708be1ae41ff42738b621e4c2bd860d033a0814106848d14ce0ee426589d7135226944d089d905e6272c13987470e820ecc39889cf033a0ee4102820d091a299c2fa811102a6047410482f90586206c4ac816a82a70ee4102820d091a299c0ce811d13ae08240fe85b102a6275c450870282a702cc058889f152622843c9857b0bea27641b084cb0c1a044417984b3139609cc3a38741082a266c4d088f513ca1c3c02689cf05f20b0c430881b11a20d043448153098510563b882f30f26105439d88e3138e063c2d988c90ef20d6424f82a48e1f080443089ce8e0706743c981f313950ee61dc8205041a12340ce89d7134a1c0c42589ca8e0728ec4e58771066a1c0c36ec8010d8326944f445ef8af6224c0ab453b8ee21c0a266c7710e510ee6102820d091a07420f9c59f03e6140a161c9bb075e1f42116c8d111ae056434d88951131067637389ca8293274c3e288430a820ecc193838a823b2744102820d091a06744e6857b0f2608b40ce89cd0af61e4c0a4811d0dce272a116c9d314ce047437389ca8293029c1028209041a275c246819d016202d412f8d89139a163421386dd1c1e05242bd8c411bb207f4412897d14ce0c9c4bc8981090e276471e8d471bda0ecc18082ed1aba273c67b842f045a25f44ec8825090e0c0419383b314ce16341db83b910560e2445989ae845b08b40c287b90bde0e2448b891310561d52116c4cd16b209b428f809d001614ec38d8b6d008a08b461d8c4f18ca151432f86811a1615241b9854d0aa60b0c3d788331b0235ac45b8d2d1a2e1d4413788f10e2e26d448c87750c5614943608696877315ec3c983210772013434446dd840a0834246819d139a15ec3c986dd033a273437389ca8dbb047453389d3141e273a0a4c14913991a26085856788be061a253c427094d) (ReplayFast.packedGroup 6 0x1a244e3812b0afe064c27380e10e1e160202ac055001d131e4e8829105c6281225fc38d010d12462838d5088b32694425421b836e086a0cccc430331115e27e86d1131d0f9e272870302ea19744e38bdd09fa1e421eac8c9113a12bc1de43cf8f1614121d6c29109b204744e043ab825605144e38849126d086e11e801f04350b360ba842b112105d64c7817484df1bc433f85028347312c0d140578ebe015a135c2a304d508b64c986be83fb08b41d98a5680af275402b89d9134a212c4eb41b981ae19fc189405789b21e4c35889d1139a090c02680a113ae015c4e987710d12271a0bacc4318961e2c1374057939e274402b82911382007c4ea413792be1572081c5a513a625c43f3888305061504081866080af1e4c02b40c782ea21ba02bc0570d62013412189cd0142274202bc1fd03720ea44d489d700ae1ac43b889c70ce2246431780c7098e205c118817f02ea04dc25f892d10dd07f64e685a513ae275435882430ee201344e989710fce220c2a089d1020619841f380a107a906e617986b113a227344eb8243009a028452289a90ee2271c33889190c5e06dc2638817046206e416683cf0baa157c09381fd035106e624881b909250cfe4f086c0862335cc1968d748347233c0d18086827b310c3c489cc824733fc3a6405789aa1d840a289cf13aa015c4e98123139e274409e839f126104f64e884590d62090c2d287710f26161c19f41238532007c4e040cf83fe06a202bc9d7139e1ac402681230532274450780bb07560eb44e38a710bd6015c0674123939e2754121804d0b4a220c4e88103141e02ec1d589c70fce25c42b58771003e04f40f484570246276c18882d90f7614a202dcd731aea0bf4196832500b506664c781988bc71a244e943f387e6141a296c9c70b7e28221f3c9d307ce15ac4b884c887cf1bfc4e940e181c2178a13ec0e301be1202050c10f08be127a02bc0a100ad094e3c3827c819f1dc427880cf01be094c29683e7026d1d3634b874c8f1330ac2fb87888f23310c62589cd112209bc0d1878b985614523c4c0870f0f068c467410381c2037c08145e381be178a3c1c0e11251184e08e8c6c81f3274c07c86128eef12ec4a9474185e60d7c4a446db8e823782360c9150db61b020cccc4b010d017e0cc804100bd040e3b88102899b13344e5477389b21d2237bc1450d210ffe28281a307dd08be68083f2841f090c3c9820e81fb03f411743fb87f629541ff429d853a273a108c8930b5e1e4c37b41158c92084204cc09902291da638d85008b1b0ecc2c645898b12276216fc45f00960dfc16f47559bfa236c6ff4567886a159a3a9c9cf085e27423a8c6630a951d3636086639a16344a322c011030509ce2cb85a0822f18bc4eb40818cc6051c1394017939e229c040401593a2005c00a82a5022d0b5e14889ce84db09b448488b50c8a0b5a3a4c0b1048a083a3a3c41d0e8113fe3a481e8810f30ac4e588cf09fe10ac621851480eb021c03a83fa8e8b0ecc4af83bc8e831f5c5358d7c8e772db438d841088a7145436885008807114c20147258f0a19241e045db93aa15c42ed471793a625c4252470f800a1cb2383ca11138d10fe21f86868e07027439946e393b2135c0a946d9939615ac4b8896a83c3078448488b50c8a251a297c4fd131e19745ee44458a5e111211cc00b013a14cc0ce82388d9b002c04e85330e6608e2022c4e500891b0669788b68d7f34bc46f454b9a5e152a357cd2d11bd0b7641a82dc8d2f20d468c46858ea20b72137cc6304dd13fe6318684813b027461d400b813a002a157c2af09fd1406157850089fb0abc61b426d84da13f228fc26d0a3d07860f084fc8c53032431441ff83fe061203cc079139907ce37381f284fb09f448545c18de2170219bc33713b101ae006806a84c309844e5425d84fa0972344ca0b139511e623c89cc8837106c4ea420589ba08122f7c5ef13a919d63b489ce8bf30dfc3e84295848a17e2008c295002113d643c89d886db1fe427a41df86da077a32cc91b1332221452e411f823e27322bcc6eb0af118fe44987bd10f518a634386290d2d111629984448beb1de442d4239935a08e2222c445047113960f0851e833b2734620842b0339068e38c84310dc6068a080c9a9020113863a282e089771fac4ea447f939615ac3c5447389ca11ca23ec2a311f511ce3c8847287b3136451f434d86a611fc1a7434388fa120c1a6407787b20d0a037c06f00ee0bd40da87e283f312ec0fc4479847a06dc0a284e086f327643f5897d06f100d601b803508f1106e2bd889308dd09364e5856912dd020e6fe8dff11ba106c04189c70cb9048609081310789004e009800d059609322f2c4d5073e124a283c94d1a16141a2f0c45b03f11776025845f04e5170633a88c48b67155c06f86008b6309dc45545ad91260542017c183005e0c3a27ac70709e916364af894a8acf0a6426a84288aaf17742f045478c161dec35f44e1939a115403c42158f0a1dbc10a44cb84ae13840ee43cf93961df41e7406b8ca201aa262c9d90fd620f2261c9c7123208c224fc897030d123668589d105ba15244c28750890b0a444e74477913e275a08bc9d106fe045a047c08f13ad111632989ac886f1e941e240858256021220ac7390931101616780f90d0d0fc6138885081bb034c06e84848773))))) (q (q (q (ReplayFast.packedGroup 6 0x38f428e41419c7a0bda08fc11f13ad04f622f81fc826f0f140a0412f904a24d2096c38f0319015602a89d8819b033431441278dda04da08ec13d1395041e14882de812b1e542e04093812602540a4410392be275a052c06b0509004603582ae801b0034008407b867e2742035c26d09f9001600289d6808b01144844005800a27540ec858b13aa076426c89cd014e029414189d500d625c400289cf06ce2744148879300f60a5c302834f0fde17e42a083ae81f30dcc2a740a5800a27540ec89d3014a274407c858b139903e600289d50dce04dc03d89ce814b029c4ea81d913a6274426c87a081370e942d8402b8ea6264a002c9d503b21364052897113a2117c4e3867112321c1c3b7862f01ce27540ec811d000a1f9c4d4802b07522284451840b061a16dc13c812f1092040c449866b0bb61ae40d4844f024e20541e0402b805600144d489d5014a1f9c04d8971138e19c448c876f0c5e216448388650fba23ac07c83aa800b275405289c7123218bc00288a111460aac296400583a602944b8802b138e19c445289190c5e241c069820b13aa07644e3862f13a2029408e812d139e0d9c16b800512e2029c083834e841723ac3dc839683a7275405289c7123218bc0e988a111460aac29641d393aa04740ec800513a2271c33888a5025a074c3b2875d0b96179a0e9c9d113aa07644e3862f014a04744e7829106ce04b40028971020e029c1a74107938e1dbc4ea8341020e0eaa096c12d139d04764e389cd0202271c3b789190c5e19c407380a512e227340e989d113aa0eac4e380a70ce222940ec88a11146273c1b3812d05220d3c2bd8793130e0d0406840a593aa07644e984d90137275401581d905e60d8c4e889c70ce2229401b89190496273425b80a504de082c0db806f05ae241c42c809b0fba273c14e823d023909be4ea81d9147e2742052c2f3134a26a43d080a50b8e16c419b424b93aa07644e889c7014e04043d0402b93aa00ac26a81d8821300dc1f8402b805627541cf81d88057273c0158a0f13a1041e2b485710e5604242fd41038f762374227402b939e00ac3f689d0805727540ec802b13a6293417989c70c5e1dbc4e7836708aa12dc53686710816246436980e70baa1ae40a089d1051e15cc2c2806e81af039c2ea84ed035102ee2d4880e8057275401584d503b100ae4ea89cd0056274406b8107139e02ec08189c6820f27644be84c4805727344ea89d313a20a6c3c9857b0546035c373824b0e3a084444985af13e609bc09b81f3138e1f74015810685370a8c1b1847d08861c72137c76f0ce219bc053862281af26a426f89cd13aa274412589d312e209bc26f89a913a2092c4e980bb138e035c4e7426f93b211dc1bc424b93aa28fc0ec411f8c5a047c22741d381961d2a0dec7d50eaa074c1e3418d831a062c08882430dad060e02589cd0496060c0ddc9cd021e06f20c1ca49139a060c08784b708be04a40dd8506841719e44d489c712321c1c35286a111ce241445088a30fbe16d419341838b0616c40c1411d938e2464317876f13aa224c47589cd03b212dc22f82f903fa1ce410581c700de139c08e41fd939a0b0c02980470b0905060fe8488823b16fc0c286ef092a172c1e585fa820f1b9c4ec82f309b21dc42cf893f04de07cc34080011142081c0ff858d020d01ee148859713b2136409589d5003e077c1af82f30e820be41d68a3306ae0ddc1be811d1352276426c82f313aa007c1af8a330b2e1dc4373857b0f260a6c4f6859f0cfa050413781f3040e01ec3e6863f1142163419c81ff0f0504764e6811d047a06dc08783d513e20eec0c7429b8256007c021829b0d1a01344f64297855626a4137887c80eb273425b810f0b0a27c403c80530b0600fc03a4269939e0d7c13441b9846a19320d1c51f17f606e420884570345076e0ed82c6843b198c35f41e98faa1d544f241a7858e017c0d341d993b21bd422c41b993f209b20c9c2f90c8904be3b786f30ac61c82081c39f0fd9035e22a839f00ad0356257849280f7035c06a876c80df0ea444f836080d7269444f87f280af04bc2b34005939e06dc2cb89d50576015c4eb86e70ee2007c0dc836b0afe040c2bd812b04360874111801f047a043c25b86e70ee20134179835f03a208343a280551466125c1e88005074a12dc021858300d601ec11484ff03b1001644583af000a0a5c03785810326117422884c713c5040e4e981030ad625c414181e901c20b6430c87bb0a820f0c3f783b913a10a5e14b858286d7275c15d86e70ee2271c2f184b70ee20bcc0e8874507521ca41d541b98dce26944be895f113e1db40dc89528577165c08ec36b139e04744e681b7021e12dc02689d108be0a444ea89d712e2139409589cd047a086c0c9850702be057403980710575141e1b489dc89cb1bcc3788771138e19c448c862f0d9e205c383852d076e16ea230c9a910f90eae4eb89c70ce224643178a43140d0e5624488c111aa16a21b5c9cd036e047437a89d3096e0d841b589cf021e27441ca89cd036e047437a89d3139e274425b83610752275c37986f10ece0eac1d643958de61bc43b38763075a21241ca411d8ee2274408e89cd09ce117c0db89cf075a274c27289d6872b0e5411e846089cf08f402b804d0a061a9c0a382c289cb25c411e810f096e15ac02681d506d2) (ReplayFast.packedGroup 6 0x25844e880370752271c1b3800d052218141a789e713aa01b41a088210ca2105410a81c7009e0734412853113ae17343dc8a688177026401689cd1042275204cc9d1000a00b44ec89a3014e138c4e983630c0a0bc417a8739013204dc32289ce813300b44ec84e31346029c4e989d113aa1b544e6811512be275a01bc02d13b2275c4af89c70c5e280c04c814f006e246444f80bf000a02ec4e6811f035e1bf445886e9117e042208fc9d7005a27644af8037113e11a44ea410984ca14f406982268177275c01689d9006e227c4af86ed08d2275204cc037005a27644eb895f138e18bc5018271113e246424480bf005a276444f8589035e13d4412800512be15544e6823d021e0da433286e909a6134410f89d107fa230c209848506ba00c201bc03713aa275c01689d90322273c00280a709c6257c05f882113a227340848498806f00b44ec84e31346029c4e98363023e20141a8834113aa00b44ec89d712be271c3178a03029e24ec00284e3017e029c29f8919113e05ac244880304ca026405d823d139a15ec01b411f805a27644d189d306c6001427180bf014e275c4af89c71232275408a89d1139a181424c81b505e2047a05dc0bb042500de12180371101026605d8098801325ec0044109805a003422f8108823f117c05389c7047a043c24c8383026e047c52586510f0a0a9433386c9033e20b209bc1b30931047e31c89be823309c44eb862f12be106205fc145138e00b44ec89d5023225843f589d70c5e246401e811f138e275c48c802d13b2227c08c89610c5e0e5c13889cf06ce2744148803102d612244ea8821139a1fac0a18a29021e117c08480bf097a0ff41b488c2823f276444f89a30616264416f40bf814e00b44ea89d90fd625845148147138e138c38f834f042a02fc1a085a9127a14c208cc9d5028e05144e3802d13b204644d189d7113e212c42689068233274c4ea802d13b205140a1813f028e271c05389d1137e138c4eb862f12be227c48c884b072e241c37e86f9029a1c240c24115903e2762088c1fd058504264ec81af0ca2287432540ff9222383c15740ef848627ca06bc011119d0346267849b077902fe3c2822101ad02ee3c2822114b1027e70785168113381c1fa402d89b200b201ac4ab125500b64ea80bf11262744002811f005a1f9c01a89cd047a026c1868665060e27c439b8739013e271c0fd81c7009e13bc10a89d712e2192448c803d011202ec1d48a690ad21d6439240bb93ae25c44e38919007a0c0c17d889f107e0bda044c9d712e22264298827914d20ea4455403d8112275a01ac005023e00f43328245048600b405f857513aa15ec44980a704b613bc4e389d712e218bc48c8035011322840fb403d805a02fc08f8147025604fc5148143138e275c48c89c713ae18bc4ea87e7000a029c17684ef042a23f4454824d075229040d285ef017500de4fb8618806b271c13289d7123218bc3c2822701a2260c1db832c805b274c08f8005014e0bcc27787850442271c01a8005023e029c2778221138e1e144e982f313aa02fc449857b005a1ffc3fe87fb10e6252c1d989d7007a00dc08f8005014e13bc4e982f3017e275401687fd12960ecc11089c713ae00f43c281470ba61b3a01bc749041e099407786cf132a29a201ac9cd047a12dc45d873713ae24642c6864900de1b3c073816b0e5a174c1e0402d93aa15ec002811f014e13bc11089c7043e08943c289d306c60bcc05f889313a2117c0b6837b0cca1d241078247139e0a4435a837713ae049c08a858d123200f44a5833f0452125c17181b902e61bac016882500de04dc1cb8271057a00dc01a833304ca056c0a58386805b27542bd802d034a17bc20d811101fe09e40d483fb0b860464044810882e7275c11089c70c8e0ce430c882500de290a0b6c005028e047c05384ef0442271c4e982f313ae163448c803d0ba6089a08fc9cf13ae02fc0df81c113a2064c322800d05de06dc0d789d312e227543f38001139a15ec44980a704ce2474138811f0442215c1c4856b0732164443488e90d51047e4b889cd0aea27543f3857b1126271c13289190c5e07b42e68625089e228c0b985a902da1e1408f81a885df275c4e881c1037e02fc4ea82ef0fce274c0c989ce85df273c09589c70c5e24644e881c10e72099c13881bf0002051c4ea81b7139a15ec0d780bf1126064c4e9857512e207b431285cd089e228c0b9816d035215ac2c840bf93ae274400283d913a6136405382ef09de088405f837b139a1b644e343619bb2195a05fc00509b2029c17784ef13a204fc0a182ed017e1812177c9d1139e18440df80a709b20034177411f90ae047a19fc6ab0c62120219cc4db11010cb62ea8a6882db05b4291432784f2106a186c13f037e1992031c10f096e102c200806285ef271c3178971142a271c132891901ad0b7e424853c85af37b47038e091bfa37fc32f8df1083a1b6a161c29703b90aee2a787970545067e01b83b480b7016c001819e83c307843688044855f063470382af04ad0a6e0fe829a855f145c0a0419f9ae635d40fa832d064a067a151c5531066156448881fd1c0e0a6e12b82978a2e074a144cd7d05110a3e1f68e04850b144c702426f86de37da125cd6d1b05082e6b585508017002c29941fd9c7615b20e9ce3b05ed063671e856c8293)) (q (ReplayFast.packedGroup 6 0x137416f81ec800f383c30d8d5102ee00c44ec884b0df2227c4af83350ffa224c2cc82e5109200244bb83bf10f6244c48b887f05d61a6c3bd878f0bce24bc0b9853703fe06a40f28006806336240188d5d02f2359c28587d91ae635d4197884f0652215438280a3079d05364ec89cd12fa0f5c4eb410385220d7c14e862f123210842e78a430b5224e40e787a307f903f6148835f09ba04e421a82df10ba0e0c0b782b681f700ec4e889d313ae199c4ec81190efa275419a895f113e212c48c862f0df203ec4ec89cf05220d7c09586e902de05c415b40fb902e130c0c286a5062a05342e6403b939e27441488d0b16b2147c5b6871b03c2027400589d306be352463689d51bda27645f9845f01d214bc20789ad050e12341b981cd139a08f4087824f0076274c4e881cd139a275412789d90232117c0b080591c1e2f740c38d891a922d6428f8b6d0e36078404e8bf301d214bc207800b18da26b4143848d06e6342c62181a300f602bc615822107fe15846a881770062142c0bc403b938e09bc0cf812b069202142b0807b0432057c0ae8d510206275c6ec889f007636246ae81111c1e13740aa403b939a1ff425e83690075016611e8639139e0a4426e81450dc2087438889c903da1a4403485b90866016411580fd01f5093e0d7884b13ad061e0e689d513ae166444989d90ffa273419a895f113e212c2268659097a1be44bd8977109221ec43f8186839b27544ec897d07ae275a0b0c23d02560d240b08218830f2734087823d0efa212c3178919035e118c35b8219039a1b940c381fb02c20e4c02684810b9218020c8c6c30d8e10fa0bdc6c713b2064431789610ad60a9c127864b132e2674202817b09f50b7e14988bc85af310c62589cd0332233c4e584310caa079a0cfc65d18da067a16ac6c50a4e25ca165cbf300890b0e3398816855f15ac3178a4312fe122a154c1af07b90a9e4ec889f032216220cfc19f010d0a964e68c4108561422150c5650e4d0a6e19787d8805b27644eb8dd91096262401642979856031a137c9c70cba2fcc38d8b6d17be31b45ac8c2b08e506ae2b781aa84b713e41db81fe849b28bc31c8650844f344c006422596b22db438d850084432fcc38d816c843f276410f8464806320cc1598dd91bc209bc01b81fd1bda00c2012c9d11bfa1bec4c483e50efe00920fccd7503ea29ac41489eb0aed00366a48d5d13aa00346fe8dff0cbe10740fc421f952a112a10ec2f10541085639c85dc8223359c05781770aa620cc488855b05ae0442053c1771ace029a06bcb590e36035a0c9cc4316b209b45b688f300d6064a109c06b189506ce4778cff036507e63a98a6b1326354431b8d6710660acc05d41f78efa18bc3904155847a085c24c81ed02a9029e41980a682ab11540af8155085203ac15441ed90ba18ca022c045131e31b404389bd033e2f720e3c65d138d067e32e819e837337644eb8d5302ee359c41980a70fb228f40bc41b593b2257c08a88010f9d06ce689800c83571594303861481af12fc220841717be035a0d2c497095a17920cfcc2b0719064e62581aa81ab125c06a41818af6090c440860d0c8105fe0e5831b103609c4133417d8b0607420bcc50f11f105de4e1824a815f357410540ab815602bc2c140078d96001a0b9c8930bb105b65ac8b6d01d2114a0b5c35f05960d4a0adc9cd021e08f425b8368805b138c4d1802c828704ac1488047016a1a32097c001079100ae148804306090036015800c824325fc0d4405f8066017a08fc0b106fe0dd2084cd010d2e1d44006846705a9003610e820b054600342538636820b0ddc1a740f181621d02074cb590e7503761cd81a8818f145435d80c681b3109c3ec831e80e71a1c03940c796b21da205fc5150d76140205dc7d91bb2029e6f0826f006e0b5c14d40738c56130a027c9190cce243201bcded0ab500d614c89c0805b3624151400d9aba082c6b3824b0545001601689d913ae227c4af8005001a1b7c23489d4804701cc1344005800a008c11e800d09c6193a011c02d139a008c41089d4806337c40ee8e09052d008e011802d13b2273437689d51096275a011c9d313a200b44ec89cd0dda138c4d180a70daa275434e895f13ad003601b83a9138e00b44ec8005009e27444eb862f12be2464244816b140609c400689cf032200f427a861d0616264421c882502f227341328185035e08f4087836900460a9c06e812102ee0d9c45f8031121a230c352817d11c200d40634023800a275c027800d005a27644e381910c3a273411e895f006e0ea421c89190c5e00f435b80be801b00b44ec89d712be00dc1d4804f020a00b44ec89d712be271c3178a03123200dc1d4816b004605343df87c107d60fa4153800513a2273c00680bb13a6122402781af0dfa1be445882651092036c06980d901ba089c0988177014e1ba445f813f121a107c35280c706820dfc0c0817f0bfa03c447080e90d71041623489d4804702ec4ea89c713ae246401b83a9009e001435b810f047a00b44ec895f0c5e12244e8845f08d206bc37686fd017e199404b8801084a1f8427a8a21097a008c1b4812f04ea041205fc3a9035e1bf433284250a7902ee01689d913ae257c01b83a9009e2734376846913a902661be84d303f1013e4e78005017608f401689d91346029c271810f0132) (q (ReplayFast.packedGroup 6 0x33dc30d80a1036500c64e7800709c60a44009803105be0e8c42e802e80b3003400389d31a9231b40168b590a3e2db438d81e10e0626b436689cd00b22f74479806b05ae0b741b989cb0107199c48c8d5d13b2268c4e7835f0522362454b899d132e138c4ea81190efa18bc16489630e4611ec67b803910320e4436186c719fe048c2a6863710660acc04189d902320a441af82bd05ce2624317895f123237b408184210b9e376441d88250b5224e4151832b0806068450040839c1e02ec6b384671aa101664e589d9000e00b44e689d300b2383c6a48c6d16b2147c5b6871b03c21b3438189ad139e138c4d18119091a0dcc685835f0522310c2178ded1bb233dc15f88ef1366245404188cf189630ac61a4083815e362467b8cff044d01664e7811901f900364e789d9000e138c4d1829113a6004c6ae8d4918da00b45ac851f16da1c6c0f08703135a1b346c48c43139a27546f68bf308be08f407486390a5e312c00689cb13b200b44e689d3018e2f74621871b16b22db40f08bf301d214bc6258d5d18da04641298083139e00c412680588107383c4ec89d517ba35246368b590a3e2db438d81e10d9a1c0c4d6848d06e6342c00389a31b12310c2718ded1bb2028c67b83ef010606ca006c9c717be09bc095865d0aee0f6c4e58c2b010e07d46ec82dd1a020dcc34b874d0a9a18dc0068e0f107210d4135400d801a0a8c12c87191355031e22f89cf06be0a440b08349049a05940b18263056d004e0598012805b27540168821139500b64eb802d1395029e3cd88050626239429b8200814735241b98d0b00f6082c2a98561021202866a88dfd1bfe197c6b38747014d011621a885d04d500b64e989cf06be276400384e3005a268c1ce402d93b2275419a895f0dda001c54b81151002031c6368b590a3e2db438d81e1013a27544ec8335139e0a4400389d306be257c08a8805016e268c472834101462fcc074852f081e26b422f8d5d0342342c3768d49085e37b4069812b0cba08f40228085141a028461583d114d60134222876b0a9201ec3048373041618dc01640d39a92274c68589cf085e2d645b6871b03c231b428f82390a920dcc04e819d135a310400389d913460d7c14889d512be045440288e5068202dc2718d5d034236242bd842b0dda25f45f9845f0256197407482cb00f6082c03981f90c6e20cc15980bb1ace35442b0850518560882063c9c70efa18bc1e98a68814706d429b815080e7117c27480ef07b5001e00389ca80c32864252400793ae001c03089d513b21fac2be86fd138e27544ec87eb0c5e0c2c48c871300cf271c3be82c280c327444ec89d5000e1fac4b080fb139e227c2be81af01b6273c2178c6d16b2147c4ea89d9000e1fac07d8b6d0e360784366889f12c215f40308cf70e0626b4342830b0dfa208c4bd89771a1623bc3ce80731b12109c6ec8067027e383c0698bdf0326186c357854f0aa6031c6ec80731b1227540038427139e10bc6368b590a3e27643f580fb16da1c6c0f086cd113e25842be806119ee1c0c4d6868506161bf4411897b12ee342c477879d00ce04fc0698bdf0326186c357854f0aa6383c4fd80d91bb201cc6c489d5000e109c4e7842f18da2d6428f89d90fd603ec5b6871b03c21b3444f89610afa018467b8703135a1a1418586fd104625ec4bb8d0b11de1e74033813f01a62f7c0c9861b0d5e153c2a988f31c1e0a446218ded06be0a746ae8637022220cc6a989110a16156c0fe81dd03a6145c7038dfd1bfe237405182970a0903666a38d510f2e0362063c0c71a8e35443cb80d881b7273411f80b10256041a06cc83301b235746b340d3913e16743be862f1232013c389892301b6034c4ba40679bb2273c2178c6d16b2147c4ea89d9000e1fac07d8b6d0e360784366889f12c215f40308cf70e0626b4342830b0dfa342c477879d00e63624213806717be04fc0c98e0f077e186c22386af0a9e154c0638d471aa21e5c41989c301b1031e0398d8913aa001c4e7842f18da2d6428f89d90fd603ec5b6871b03c21b3444f89610afa018467b8703135a1a1468588ef0f3a064c30d86af027e383c4798291188627346f6835f0e6a19d46ae81e30222354c28585051856031a09fc9cf13aa276400387eb01f615f40d78291139a137421a86bd03d9019e317891906461c4a030c29113b2273425e81af047a043c22f812b14420264042836906921ba40308067058e066c0af815d00e209d40468365058101ce00389d913aa1fac185857d0dfa21f2003c9d713962764039889f000e274c0a689c7123218bc09f804f0cce08c4352413f93b2273c4e3891913aa212c37689cd0df21bf444f89d1047e02c4148837f0bba18e409f86b7109205aa0aac9b304d2078a0a6c9d9113e275442580070dda273411f81af12be02c44e7812b13a2041e4e6810f05220dfc025810708be1ed425e850681f727644be86ed043d01ce00389d313aa272c4e7829909ba02c41af89d91096081428889c7028e108c08c88190591001e00389ca8077271c333859911261ff44be879b0bde24bc0b980730be500c6131821c800f275c4ea803b01f6271c5ac871b16da2f7c0358c6d0a3e078404e840f135a35240058287091a0dcc47989d91a16274c42586ed18860b5c03d80af000e03ec4ea884b035e271c0a689cf13a2) (ReplayFast.packedGroup 6 0x257c19a86dd0a7502ae0f08bf3082214bc05540b193961f9c4b8863505b223340d5870a81570e3436880108147274c4b8856b110621c440d84a3059e26e402c4015939e001c00a80a301e22742051c4d9000d012e492829e808716343c0402b815217b2013c885122e11d200dc66712321df427c859f0c8621243f085a30a4a07c43518972802b275c4e98015138e1b6400d4015939e001c4e8802b004e005409582070ee500ae05580a313a2001c4e7845f00960054021802b021604a41228207001e072420440af93a625c44aa40ab93a6272c00d86e713aa1f9c130897113ad028e26c8006810703744e94081873e0b7a03dc9d312e21fc41f1406d8976227c4ae89a50f4d01866158b5917be09b461a89c701ae272a02cc883139615ac3c085df01ca044a00dc01b13a9007635680c11289006e4e5800709b2274400e80070162016400389d3139a00740db89d106fe273c148801b120202c44ad823f138e296c18c8147001a275a02cc01500b1006e3f3801a80b327340dd807a803b275400e89d08067043c4e983810b1e15042d388c1128500364e389d3123225c4006401d800e27340dd809b042a001c00e89cf05220dfc4e689c708be012c04080611396275c4e9856b138e1dd44e6891900ce25c43178059005a258c16c8721124223ac00d803280c313640034059835e0f72019c7b90e2d007600389cf0086060a00dc381015623da00ccc05180e06b40d84007800e272a00bc9cf0032006c00e82e70066069c30785e70d66005a018c84902e60c8c067400793ae001c0ec89d4805f1bb43a18668800f001c4e8402d8efa0b52003c00713ad00364e9856b049225a416d400793b2001c27189d5139e268c148802f073a0d2c08f8371100a274c4ae85410e0200344e38059001a276400384e31346273c148802f023e274c4ae834b100a0e741b8802d00c22752006c9d513b2001c27189a3139e0a44017811f0696274c006859b152e00b44e68901004e23fc4e581af04ee01b42358030805f272c0578083005a271c333891913b200bc4ae800d14de16542cd89cf000e268c1488a97133a265c4e684e313aa028c317877d05920d7c1ba8119107e1c3423d803d00720af41a086c30d8e06443fa82e909420baa057c9cb005e00b44ec800709c62734006808681430a441ad8104810f166c4e7823d02861a3c2f681af010e1942041c9d513b200bc016800d0b2a166c00389a3139a273c27180830142272c051c9c712321fac4ae85410b3615ac3be862f055229cc164847b01ce16f446586610f7222c426440a1847a166c2f689cb035e09343478087818604ba041c29106be004c05b82f100f500be636802d16b2147c5b6871b03c21c0c4d686cd001a166c4e7800713b2268c14889cd09c6274c6a4835f002602dc1788083000e27644d189d3139e0a44006835f016e0bc42cd84e3002600b44e6802e8107271c5ee88f300d601ec16b82dd06e6020c4e5407b849a1052017c7c9026e00ba030c9cd047e177422f804b021e051c0c489cb008b271c48c82c90efa196c2938956801b003402289d513b2001c27189a3139e0a44006811f0696274c01689cd152e240401389cb035e1944235827700da00c202cc6670d0e130c31789ca808b276400384e31346273c148811f13a601144e5403188be13ca010cd0b00f50036010803113aa003400389d9152e272c4e38667123227644ae80670efa18bc2f4883b00b200f42d4847b11620b843a7817a8043272c6ec80a3000e27644d18d891bb227540068427139e3574636802d16b2147c5b6871b03c21c0c4d6806117be01ac01888f305ae33dc67f86970d9a0b743a8854d0aa6138c148801318862734217845f047a043c09581431856008405f80871c1e028428283f30d5e142c0dc40a39a8e028c707800713b2268c6c489d5001a109c636802d16b2147c5b6871b03c21c0c4d6806117be01ac01888f305ae33dc67f86970d9a0b743a881230a9e154c62189cd09c637b422f823d021e04ac0108c2b017e186c6a88797057620cc4d580bb0e3227d428740a3800e00b44e789cd09c604e416f83a30742050c4e440a185220552043c83905bd01864e58087005a27644ea8007152e00343f5895d1232273c14889cd09c615ac3be862f055225fc31d83c102de05c421b884700c1021e01889d5001a001c4ec8a971396016648c895d066a1df4317883b12fe00f438685a10bae06a4292861e806300c400689cb008b271c48c89d912ba15ac033877d0c5e00f44588720806300b4621871b16b22db40f08bf301d214bc62589cd08be2754006842718da147c38189ad0d9a001c4ec89a31b12138c4e7865d010e0b740188e0f008a273c4ec800709c600b44e689a30062383c6368b590a3e2db438d81e10e0626b43668bf301d21974621852f1896021c16e89d51396117c0958a0d185600342138d89085e37b40638d5d17be09bc6ec8d010d2e1d442a685531a16158408486af037226ac38c8508808b351c1b98cf719fe048c2a78045106e06bc0b0404584de0fcc6a8879710660acc05d8d5d1acd00c611e863905be01141d082d2801b001c4ec89a313a635240068059138e2f7c0188e0f18da00b45ac851f16da1c6c0f08703135a1b3403588f305ae0b741b984e31bb235746c489d51bda342c03d80af0aa6)))) (q (q (ReplayFast.packedGroup 6 0x12c02c89d5002a00444eb801b1395004600889d68097362414882f31aba270400989cb1856184c05a842b0ca626b422280a914be081c0698bf301560ecc62089d71bb205b4467896b0db2141416e85651a92041c48a80e70aa600dc4c58d0b1319006e2bd89ef0c1616643cd860d0096024c2cf84f900360edc0188999032a0562030cd5d01e1010e685898c805337f46ff865f0df623741d7827d0c0100465ac851f002a1c6c5b681e1013a01845ee806b001601644e5810118da26b4143806713aa167c1db862f0efa10ac48c8bf3112616642bd89cf13a2001c00082f9029210bc6f6829106be0bcc03d801118561b646ae80ab1a92233c16e8043036e07040df820718821ce440d8029105e088401c85050592120408382650cda24543ee81ff01ce284c094898b02ee359c032865f13120ebc071860080cb025c159855901fa095c0a0811112223762021c6d90c5e1df4179801100ce167c1db81011232224c2cc857b12961634021849b092e19645348a430b9a1224114812f0ff609c40a585a9074e0c7423784b5028e206c42983251302083c03289e300e617fa04bc9df0a161432039c1d70d35018600a8bf301d22d6438d8b6d03c2147c04e865d01b6002c02c89d1029200044ea857b1126166409580731396040463689ad050e10ac4e7845f00be001c0ef82f9085e37b40a1807b059630ac10380611aba0b7462089d71bb2088406286d90a0a35240838a1b122a18dc140855901fa095c0a0811112220ac46b3898b1a16263202cc9d50af6273c4e8800700020be40a489c700b226ec14882f306820ddc1be89c10026272c2cd80b510361f240548a5f040e160c533845f1192042c09680ef031d016602c89d70002052400389cb13aa167c00a857b13de182c2cc879b0c1a012c049892f05e6224c27c87cf015a0edc06b87bd075e18640e1863d0c5a16344a585c50c7e26640ca849d09821b2c0a5897908dd0166003800105e6275400a88930b322d6428f871b16da078404e8bdf00d607ac4e789c703be15ec4e882f9029210bc0058ded17e6117c32e812b028602940398a5f040e017c4e58c2b076610ac166825d13ae376414382dd00b231b413781071aba0184620807b01ca04a4062822d0c6e0a042ac80fd04ae050408889110562359c06c8d0b054901ee12384b306fa1782030c1d1074e272202cc9cb0b3e1e4c06386e70422133405e809711421f741e880ce8023272c2b280c1035e010a000c9d713a61b6400a805913aa342c4e984271a8e05244e789d1085e2d6428f871b16da078404e800b000e37b45ef81eb00d600442cb85930b2a166c2cc8c6d1b1235744d68287091a286c4e58c2b00c210ac27c856b0f9e028c28282d1000202bc11283b918820bfc5164011802a274c4ea80590f3605244e88007139e24bc03d89cb09f225c427080110a821fbc064401196b2147c00a871b16da078404e8bdf00d6002c4ea89cb19ee151402c842b18560044448848d13a6109c6a389cf13a210bc68588ef122a03e427089710ad601ec6c4879b125e07ac4e38149000e37b40d481c3050618b463687811aba01843c280a30a0a089431d8c408193274c4b882910af61e6c54782d1038a14dc100840711da02cc13887bb0b06099c0d48619066e03fa041c9d30192032c3bf895b010503fe31e834680f7005402c89d50126272c4e9857900f61f3a02cc9d713a6016436c89c68163359c2ac82b101fd01664e989d5084e35746a380150e362db45ac8c2b01562fcc07481e10a3e027432e80db139610ac448800b050e33dc3428a1b0db22f7c12e81230c6e02c402c8d8910660acc4e789d109c205242178ded1a161a0c4c580371bb1028e08389150c6e20cc159898d1316359c3ec813680b3273c4e889d30522117c0a480070b3221b444189a910e204ac0a189cb00f615ac2ba897104a22484167826700b2081c3c280a31372085c0e583a7068a0cf414a818514820c9c29c41379362156c07e813704ad02c64eb80b1138e1b644e940b193ae00545f980e916b21c6c5b681e10a3e027432e80db13a602c44ea84271b12351c4e789d1085e002c6f68d5d139630ac36c842b01562f7c4488cf704ba0a1c091868501f218dc41982b302721f646b3898b1a161a0a058c9d3110616644ea866b13ae1f743ef801513a6224c2bd88830b32272c4c180b10c1216ca0a4c4d9000d031622f80150b3237f46ff865f11ba0ebc2ff860104861e7c3c6804d0aee062c4c481970b6622140de405f94d607d4062857700be090c30785fe80bf0cbc17e82c700bd04fe4888110827326c42ad80fd03ba04de0a08361013d00966fe83e1004904be4ea89c70efa275c021858d14ce15942af83b70b9a29a40a5814f08dd00de6b3824b1066244401b80fd04ae0504088809f0d5a0a6c32b4031925e00c2094c25d08e6340412c409988b6090404c411f8406378c3ab41159c120e1204fce09013d044e70381488223381c04f41099bc637c2083cd010d2d0416707843c81fb383c0c640fb9c1e1462078c54b0415039e1b9820a81cb1e742a640dd8f3a153a035c06b081d036e4c7840e81b3264c6a940d7815a096a069c17d13b103460f083e6818f07cc4ea40279332009a040c4d70101030615089ca817f18d44e540bb81a22762025c99f0095002644a8008816f) (ReplayFast.packedGroup 6 0x274c4b8823d036e12dc243805507520e9400e402f847a06dc25b815300de0bcc1d383a50e8a007640d8022801f001c00089cd036e08f44f881fb139600bc4e9800f047626a44db887c801f001c00089cd001e06dc0ad89cb005e274c3f388831bb2351c6ae842716b2147c00a871b16da078404e873300162fcc07480d1050e33dc3428a1b003a117c6218ded18da00c4091863718560a040b68559006a31b45f980011886273400a871b16da2d64137816117ba0ffa01ac0fd045e124412b8d6702820ac409f4031833204740e3402f8002273404c89cf052208f431c845f000e06dc08784b703aa003c4e5859900de034c179820d06be02cc05d8745092e0d5c347802306ee26a450b89c7075624dc43285d080471a3c2f688bb138e0b2448c862f1486149c1ca400f800e13644ea89d7139627444af8335134600044e680070136003c4e7859906be000400382f3052200bc4e6823d0136117c08784b70256008c09e402f938e00044e6823d0c72001c0db89f1021e12dc0ea815b0136117c44f895f123204643be85e90d320abc404807508161ce4238803f062d003e4e9856b10fa08f40e586270df2206c3478720800718dc3418281131602c2000c9d7002a00bc3cd89cf00060a64000800709aa0e7c00782f306be00c401a83550b360d04397869313aa15ec4be89d105be271c05c89190cce029c0ab8010806300bc4e780030002001c26a839f002a27544e882df007500be4e780030532000400384d5073e003c179845500ae1bdc4eb8145138e10cc216854313a20be403d89d5005e049c4e5402f806a0d6405a881b040e042c0d2828d046a085c034818e8007001c00789cf000213644e8829105f2000c1d389d7103627544e081271395000e4eb801500061e6c4e7800f000e274417c829109b20bcc1af8001005e00044ea8127139500be4dd860513aa0d042cd881b0af625f40e580a714a61aa2001c9d70002273c00389d113aa25f42bd84d9001e117c17c8291005e3524179835f113e272c615842b0dda257c09380b714a236244dd860506b2004c1a080b510361ce4103810b01d61de4018877d023225ac2ea83df04520c5c2368a4307f20ff40d4827900ba000c34584b080632d6428f80150e362db40f0809d0ca6002c0558891050e31b446782dd000e273c17c80b5040e206c2cd834109b235744ea807b08be10bc6f689c704de077c076851b020e0f1c6ec805f122a286c31b855310661564488811101f6095c0828e030cae1f646b3898b1a162632017c9d7139e003c00389d105f20a444e584d9000200bc1d3881b13aa049c4e0402f8002227c4e7800f000e274417c89cb09b20bcc1af89d50af6049c3f989bb0c0a26741a080b510362074103880d1022211442085470e6217d4075400f93ae274c003800f09aa0e7c4e789d105be1b644e34011938e1a1c53181a8801f0054007879b13a2274c000895d000e12ec4e7829113961bb42b584f913aa15ec4be854109c2004430c81a90c7a1cfa008c535125e0c842cd83c90682046c057400f802a2fcc07489cf13a210bc000889f13a625741b680070976351c5ac851f0e362db40f0809d001637b426c89d500da109c2a08c6d002236244e584e10fe610ac376856b133a265c67b827b0062166c05a802f138e2f7c137865d025601ac1658c2b017e26b416e8123045e0ebc0d48d0b0a1603e44c5850f0f2e0ac43ec82b31362156c02182430f1a003c3c282090432310410382ad04ce023c0848dd9110e027c08a828503d201dc12b4043802a273c4ea84e100021bb42bd897d113e15ac2cd802f138e02fc0d483af0fe6265c4ce829108be12ec20686030bfe013406f80e10892127c2ab838b1102060440587151226216a018cb590a3e005438d8b6d03c2027400589d30002001c4e789d113aa01b463689cb19ee09ec44f842b12ba00446c4842709b22fcc2178d471bda357461586d90ca602ac4e38bdf04de342c4d688cf0cba04ac083898d0a1612442a4812306f60394286850f0f2e31044ef8a39023e0acc4d8809f051e156c014400f8b36001c23f80c309e21de4290800f0be100be3be802f024100a607d810504ad006e4cb859c8023268c2cc888300a219aa000c007139e27440a48001073e004416f89c700360be401a89bb05e6275405a8341139615ec10389d7022e019c097401b93ae05240038001073e274c4e889cf05be1b644e3401193ae273c4e8800713aa004400a814900020e7c16f89cb0b3216b429b89c70f36167c3be84f9076e258c018401193ae273c4e8842f00020524003839f0fda271c00d86d91a9227545ac80150e362db40f082931396040412f859f18da10ac00886e318822fcc615816d0a0a010c4c58599112606bc0df82f9040e07143be80c11aba359c6f68117123215ec014851f013a2f74035800b046e0a1c16e8107122a01846ec8177050215641db804703821bdc2168433028a0d7c179807b10360d5c187809706ee00e4488875b19ee044c481866d099607fc0a08a13011209fc701850d0cae0a24188805b046a03da00dc001139e05244e88007073e1fb400889d5112615ec4e389cb022e019c179812e802300044e7814913a2001c1cf87ed138e274c36c89d6800305244e789d1085e2d6428f80150e362db40f0809d000e37b400082f900b2)) (q (ReplayFast.packedGroup 6 0x351c48a80dd000e27340db80171b1200246f68c6d09b206646ae86830c6e262c41982b3047a1cdc6ec80370eb20b8200cc89513c9005e00189d31396003c00c80070002273400489cb0006003c4e987e712e2220c380856b059e004c25b81b7002e13642f6823c803326a4155809508c1005e26c8345016a02cc2c184868027271c48c86670f51000e00489cf13a20a440078007000602a426c89c0800727444e5800f0002273400a8007139e166426c801d0026001c0048001139a272c00a800f036e12dc106849705e602ec26c801d13a202644e7835f05220be40e883a710360d5c1bb80191aba310c5ac871b16da078461585f71bb201bc2cc842f1a16147c04e8733001637b400b87950cf226a42818025012a1bcc67b887d109215146a48907097215245ef86750e6a07ac11281e305fa05d44e28a1b0042000a00bc007001200044e689cb002a003c0db84d9003a00ac11e4013925e1e5401340099bb2003c4e880170026272c00389d309760044000891f139a136404380171b12273c4e8842f16b2147c00a871b16da078404e80010e66003c4e5891f18da26b4685801319ee23bc4e984270d9a12346a3891501ba154c0118009000e12ec00884d9139a06dc6f6802d17be064c341898b0f2e20cc488855b00361f6432b809f0052380c356815a805b1df44bf4023801e272c009800713a612ec008856b12be0cd44e782910002273425b88470e0227f4011888d04e21ee42cd83c9057e18840f78343023613dc16286168047001c4e984bb000227340db89cf052200540e785710c0e211c4fe833b111a09c41a08267057e23941a6881b058e120c01140099396274400b801312be274c25d8541001e227c0048335035218b4016867b0cee07bc38987b9122e244c1c484c1108a0fdc09881350d361dec487402d802e2744000800f1396247c00989d3000e12ec008895f0a8213644e681b703521bec0168ded002e36244e789d1085e2d6428f80150e362db40f0809d00021ccc00789cb123e31b44d68d0b002633dc47789d3084e1b342468d47122a03746ec85530ab2001c25d801109b20cd4017862d113e24643be80cd0a5605fc433402f97be064c341898b0f2e20cc48881110052380c32b801b0fb100b62f6823c804704cc076401b9aba359a008c95f0a82274c00489c71232199c3be862f003600b423d88770022003436186c7075e15c424784fa802700044e6800f1396247c04c800709b206dc44f895f066a273c14884b705e60d7c17c8359002626ec4e08341016a206c2c18a7503961eac06a849b00461f2434a873d08260b8c4f180f30876218a011c89f12be271c03389190cce1df431785e9107617340c28313005a16a4092814b128203d200bc89f1396257c00a8335001e166444989a30ffa00ec00a8cf70b32003c4e5891f18da227c68589d10002310c5ac871b16da078400389cf0046009c4978c2b0bee005c3418193119e2f7c3d889191075005e00789cb002a0cd42cc8893139e001c00089d1123e008c013892f02e600d46a48c2b18da227c62180170cce19ec33b8bdf1092089401881ff1026142a00bc00f1396005419a85991126273c003800113a2247c0118027125e05cc01a8d49007a003c4e58015066a001c00089cd123e16644e78023004e24bc0b9802f17be268c6368291188630ac1128505002e079a01ec50b006100ee4e9856b110621f449087010df200d43bb8609106216ca01ac7fd1346257c12a87df0fba187c16c81a90f762332018c9cf13a210bc5ac851f002a1c6c5b681e1013a0004399800f1396247c63689ad1a1633dc477822d01b205dc00389cd0df6376417c86cd091a13640db8ded00c2143c140855900620e9c40d85ed047900c637d81df139a376417c835f05e6026426c81b7052212dc24980d5006208cc17182bf061235cc1588911022200a47018657051235742864031852227342f680b310361f24086873d01da08641b4816902ce289a017c9a3113e2464483883b10b21f74512402783be0be41af82f3139a026426c81b7052212dc12185ed016602d440d87c90b06043439e821901aa28d41b4816902ce076c15c40239346224c2cc889f138e2464333877d0c5e013c41d802d08f621dc35185aa803b271c31786670efa246423d86c7004e258c0db88930b3212dc03788e7124a1a8c34f85e707621a6c4b38a42801f275c4ea801d001e001c26c89cb0046273c00f8001139a00c4095821b044600bc4e8403193a625c42b589c700ce246431781f711d600f2017c12b139a06dc08784b7047a075426c815b08be026c04c80a1010a04f450b82c700e209d40464023801e001c26c89cf003a007c179835f0c0a274200ec9cb0062001c00089cd036e08f44f8810f096e075426c815b002a007401889cb13a2274c00384bb113e25c400089cd036e043c25b823d03aa13644e7809b052200bc1d3881b0045007600e82ff117201f439c87e500fe08641d3828b09d6022c04884a8805f117c4e98971139a06dc08784b7047a075426c815b005e01e403182ff0166051c095804112ca01140c44031800e0bcc26c8001139a12dc0db806f021e08f40ea89cb0e8a008c02480b50b062744017c9cd047a06dc22f809b148e1ce4029400f93aa003c4eb402792da009a007c00709b2003c4e8401d805e) (q (ReplayFast.packedGroup 4 0x27544e882df13ae15044e589c70cce274c3be862f00260b2400684c30ae2181c1708889110e16f409d86c7091e006419d400993960024001800700020e7c23c89d30976275400889d6801709c448c889f0d3100264e78003000e02044e8400393aa275c0078015003a1e542cb892f000e136400089cd036e000c4e989cf13a20a4400f8009004a1bec1c080828013000c4e984271a16273c4e8842f16b2147c00a871b16da078404e80010e66002c4e58cf70a8a15246a38007139a003c00b800909b2357450d801b1b1237b46ec85530ab203f412b8141022224444198637122a23bc0108bdf047a0054000800f003a1e542cb892f000e272c3b884d9139a06dc00d800313a625c42b5800913a2273c39b814300660ea415740218a3e078404e8733188607ac1098175082e224200ec01b139e27440008009139a001c11e84d9139a06dc14884b70bda02cc05a85830b1e0c0c086813301da1cf4198836904320b1c0b481670571006e00189d31396003c00a89c700ce2464333877d0c5e11ec36186c700361e542cb82ab076e00742b88607091e09cc2ec860d1112006200ec9c70efa274c4b883aa8037273c4e8842f1396000c67b8d0b16b2147c00a871b16da078404e80010e66003c4e3844117ba07ac0ba88ef13a6109c00585450a92) (ReplayFast.packedGroup 2 0x9cb000a000c00384d50006001c000839f08f2001c001839f0002273400484b713960bcc4e7835f036e1b8c3fb89d7076601bc4e882df138e045c00586670efa0f341648039104e040c17382b48013001c00089cd096e000c1cf81b70012135c27583b306060c0423c8015139e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400000500000000000a000000000000090084000000810800000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400000500000000000a000000000000090084000000810800000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400000500000000000a000000000000090084000000810800000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [47, 52, 59, 86, 91, 100, 103, 157, 159, 204, 206, 230, 235] 0x8400000500000000000a000000000000090084000000810800000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1546a128e)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x1201c02803))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x19226444809) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21dc33857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x63e)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfa1b43584d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1fa1f43685d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1762bc568ab) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1706d95b0)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xe21a433849) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1a625449883) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1f43d85b) (leaf 0xccd92242))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fa3ec7587b)) (.fork (leaf 0x1ce2a453887) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19a32462845)) (.fork (leaf 0xe21bc34851) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc74871)) (.fork (leaf 0x17626c4981b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x11621441803) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023f47c881)) (.fork (leaf 0x1da2b45282d) (leaf 0x13ee764ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(finish h)⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(prev h 54 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 125 [126, 117, 61] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1626bd296)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xda19431825) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d2394718a5)) (.fork (leaf 0x15a27446885) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f22043c877) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d46c879)) (.fork (leaf 0x16a2b452825) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21bc3584f) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1161ed)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1857032aa)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1d21c434829) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a4648a9)) (.fork (leaf 0x16a2744c895) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3646b8d3)) (.fork (leaf 0x10c17b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1622a452889) (leaf 0x129e4c496))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae32463847)) (.fork (leaf 0xfa1e43a835) (leaf 0x11c808))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6b85f)) (.fork (leaf 0x12e23c43883) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x60040)) (.fork (leaf 0x1822c456831) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 50 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x15b6af55c)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1c619431823) (leaf 0x6a0940a805))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1d639471863)) (.fork (leaf 0x19a23445885) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1141f7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21b42682d) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10d197) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1f23846c899)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1d62b45582b) (leaf 0x13165b4b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x153876)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xf21a432849) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1b235469895)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd0599244))) (.fork (.fork (leaf 0xb214424809) (leaf 0x110a1f)) (.fork (leaf 0x15229c52889) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xb7567236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23b458871)) (.fork (leaf 0x13a26c4a81d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3744e85d)) (.fork (leaf 0x3105209411822042804) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x20238460881)) (.fork (leaf 0x1822c4578a9) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 48 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1696cb29a)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xee1bc33863) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15e27c4780f) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c234464851)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xc958b240))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x400608be1782c050040)) (.fork (leaf 0xfe1c43782f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1762744d893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1021f43c871) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1622b45288d) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x18ff182b0)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xde1ac3184b) (leaf 0x15229444885))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1aa2744a885) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021f43a85d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xda13425845) (leaf 0x2023f47687d)) (.fork (leaf 0x1d22a444829) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ea1f43a835) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1c629c528a3) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x19226444885) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x7c078)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 52 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 63 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1576a7290)) (leaf 0x1762cc51893)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x9211404805))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a23346288d)) (.fork (leaf 0xfe1dc33857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a29451885) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1822fc5b83f)) (.fork (leaf 0xe21b43284d) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1f23646a899)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12581a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1762b45588b) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1776e72a2)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd219c24829) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a62cc4b893) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1ae34c49853)) (.fork (leaf 0xfa1ec3583b) (leaf 0xced96242))) (.fork (.fork (leaf 0xa212423845) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x19231442845)) (.fork (leaf 0x1e21c436831) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1e23b4748b1)) (.fork (leaf 0x10f19b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11a22442883) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023e4788e1)) (.fork (leaf 0x17e2c45788f) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x165ec4298)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c234466891)) (.fork (leaf 0xf21d434859) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3483905a0ac14a28842024) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x2023045f841)) (.fork (leaf 0xe21bc3384f) (leaf 0x119882))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13e2744d893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021fc3c871) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1578fe)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xf61b435863) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1aa2644a885) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15229444829) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1ea1e43a835) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d45a875)) (.fork (leaf 0x17e27c4b88f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3846f85f)) (.fork (leaf 0x15226444887) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x6604c)) (.fork (leaf 0x1822c454831) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 51 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 82 [81, 86, 90, 66, 114, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x15eeb6294)) (leaf 0x1ea2d459835)) (.fork (leaf 0xda1a432863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d638c51863)) (.fork (leaf 0x15a24446885) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b875) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc74879)) (.fork (leaf 0x16a2a452825) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1942682d) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1b22644a889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23244c859)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1548f8)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xf21c434829) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23c4748a9)) (.fork (leaf 0x13a25449885) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea354698c5)) (.fork (leaf 0x102a03) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d22c4548a7) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x10f1c5)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1e234458871)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c237c6d85f)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x105159) (leaf 0x54028)) (.fork (leaf 0x1622b454891) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 49 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(filled h 19 (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x16ced229c)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xee19c31827) (leaf 0x16e29c1b827))) (.fork (.fork (leaf 0x105133) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a22c44888f) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x10616f) (leaf 0x11a804))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x10d1ef)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043c841) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023fc708c1)) (.fork (leaf 0x1622b44682d) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2b9)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd618c2582b) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d638c658ab)) (.fork (leaf 0x13225c49887) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d43685d) (leaf 0x124818))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1e43b867) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x15226448889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762d459893) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [19, 27, 83, 91] (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x148860)) (leaf 0x16e2cc51893)) (.fork (leaf 0x1be1fc2f857) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x400708de1b834050060)) (.fork (leaf 0x13623c4688b) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21dc2b837) (leaf 0xc057923a))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15229451885) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1ae2644b887) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15a2ac5188b) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x173ee02a0)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf21a433849) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a626c4b893) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1aa34c49853)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16e29c51827) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1aa32462885)) (.fork (leaf 0x1e21c437831) (leaf 0xb55632c4))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1e23bc68871)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fa3846e89d)) (.fork (leaf 0x12621441803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023f4788c1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x14c8e8)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xea19431825) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1da394718c5)) (.fork (leaf 0x13a2344280d) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e43a869) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a46c879)) (.fork (leaf 0x1ca2d452885) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1101bf)) (.fork (leaf 0x1de1c43786b) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021fc3e871) (leaf 0x12689c))) (.fork (.fork (leaf 0x104151) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x15a2ac5288d) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x188f0a2ac)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1d21e434829) (leaf 0x1021e438869))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23a454869)) (.fork (leaf 0x13a2644a815) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c69897)) (.fork (leaf 0x1fa2043e87b) (leaf 0x123896))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1622a452829) (leaf 0x12a64d498))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d232462889)) (.fork (leaf 0xf21d432835) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c6785f)) (.fork (leaf 0x18e29c47887) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc3)) (.fork (leaf 0x1822c454891) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x14a8e4)) (leaf 0x1ea2d459895)) (.fork (leaf 0x1c619c31823) (leaf 0xd212414809))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744688b) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x106a0b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16a2a452885) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1da1c43682d) (leaf 0x2023c4708d1))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c23644c859)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e6f52a6)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd219424829) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d2394648a9)) (.fork (leaf 0x13225449885) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xd159b244))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1161fb)) (.fork (leaf 0x15229c52829) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a468871)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3846f8db)) (.fork (leaf 0x3105209411021441004) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x4c018)) (.fork (leaf 0x1e2304588af) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 58 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x14e8ec)) (leaf 0x16e2cc53897)) (.fork (leaf 0xde19c31827) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1622444788d) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1e238468891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xca58d240))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x15229c51827) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x400608be1782e058040)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1762744d88b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021f438841) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023fc788e1)) (.fork (leaf 0x1622b45282d) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x2b5)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xf61ac3184b) (leaf 0x13a25446885))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1fa2043e86d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e3346584b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1c62cc528a3) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x1922a444885) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2702e03c04005006)) (.fork (leaf 0x16e2d459833) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x157ea854e)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0x1c619c32863) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x13a23445885) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1da3346288d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10d1f7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fe3045f89f)) (.fork (leaf 0xfa1c43684d) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1ae2644b817) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1c236464899)) (.fork (leaf 0xfe1dc3785f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1762b45582b) (leaf 0x130e5a4b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1528f4)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe21a432849) (leaf 0xa213424845))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a62cc4d893) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x122814))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10ea1b)) (.fork (leaf 0x1131a7) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca33462885)) (.fork (leaf 0x1e21c428831) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23b4688b1)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18a23444885) (leaf 0x1288a0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023e4708c1)) (.fork (leaf 0x1622bc568a9) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 47 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x14d8ea)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xee1a433863) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e18d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e2384688c9)) (.fork (leaf 0x1f21e43a859) (leaf 0x120810))) (.fork (.fork (leaf 0xca13422805) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1161a5) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1de1c437867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021fc38841) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x158880)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda1ac3182b) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1ae34c63897)) (.fork (leaf 0x1fa1f43d875) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10314b) (leaf 0x2023f47a87d)) (.fork (leaf 0x1622a444829) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfa1d432835) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1922a444887) (leaf 0x12a824))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x73)) (.fork (leaf 0x1e230458831) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 63 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x14b8e6)) (leaf 0x16a2944a835)) (.fork (leaf 0xd219431825) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2744888d) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21dc3a859) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23d4748d9)) (.fork (leaf 0x16a2b452885) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1da1f43682d) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214424811) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1131ab) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x15587a)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe21a424829) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23a4648a9)) (.fork (leaf 0x16a25449885) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1ea35469895)) (.fork (leaf 0x104a07) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x15229c44829) (leaf 0x12964b494))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1e43a865) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x12e23c44887) (leaf 0x129822))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x5b036)) (.fork (leaf 0x1822c456891) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x14f8ee)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x10a133) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a625c4a893) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1121d1)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x121812))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021c43786d) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1b62744d81b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x10e21441803) (leaf 0x12781e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1da2b45288d) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0x2bd)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21b43584d) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13225c49817) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23646b899)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d63346584b)) (.fork (leaf 0xfe1e43b837) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746c8d1)) (.fork (leaf 0x1922a44c889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16a2cc51893) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1546a1540)) (leaf 0x1762dc59833)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0x820c416829) (leaf 0x400708de1b034050060)) (.fork (leaf 0x11e23445883) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a23346588d)) (.fork (leaf 0xf21dc33837) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfa1b43582d) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e2644b887) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646a899)) (.fork (leaf 0x1fa1f43683d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1508f0)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xe21a433829) (leaf 0x1021c420831))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a62cc4a893) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1b635469853)) (.fork (leaf 0xfe1f43d83b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2a453827) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21bc34831) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1c23746689d)) (.fork (leaf 0x14624c42883) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2023f4788e1)) (.fork (leaf 0x1da2b44682d) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 46 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x14c868)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xea19431845) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19a27446885) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e2384688cf)) (.fork (leaf 0xf21dc34859) (leaf 0xc6585308))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x2023e474879)) (.fork (leaf 0x15a29442825) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xe21bc3582f) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605009912c25044018) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021fc3e879) (leaf 0x12681c))) (.fork (.fork (leaf 0x102151) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1622b45582d) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15687c)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xf21a424829) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23a464869)) (.fork (leaf 0x1aa2744c895) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021f43d875) (leaf 0x123816))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1d22c4548a5) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce32463847)) (.fork (leaf 0x1ea1f43c875) (leaf 0x11c888))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1fa3e47a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x14e25c47887) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x43)) (.fork (leaf 0x1e22c456831) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x14a864)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1c61ac33863) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1ca38c51863)) (.fork (leaf 0x15a2744688b) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x105177) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x15a2a452825) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1da1c43684d) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13225c4a889) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1f23846c859)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1762ac5182b) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1538f6)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21a432829) (leaf 0xf21a42c849))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23a472869)) (.fork (leaf 0x13a2644a893) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1ba354698c5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1141fb)) (.fork (leaf 0x1d22a4538a5) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3105209411821441004) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x42004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x14e86c)) (leaf 0x17e2dc59897)) (.fork (leaf 0xde19c31847) (leaf 0x620b414825))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1d239c718a7)) (.fork (leaf 0x12223c46889) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1e234464851)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x15229c51887) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1de1fc3886f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x13a26c4981b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021f43c841) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1da2c4568a5) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x2b3)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xde1ac3182b) (leaf 0x19231444885))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1fa2043e875) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f46e87d)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x12ce524a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d633c668cb)) (.fork (leaf 0xea1942a835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1c62ac528a3) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1101df)) (.fork (leaf 0x13222442809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7f07e)) (.fork (leaf 0x16e2d459893) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(start h 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x157ea8290)) (leaf 0x16628c49833)) (.fork (leaf 0x10aa13) (leaf 0x11221404805))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x400708de1b836068060)) (.fork (leaf 0x15626c4788b) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1dc33837) (leaf 0x11e80c))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x16a29451885) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1fe3045f8af)) (.fork (leaf 0xe21b43282d) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e2644b817) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12589a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1d62ec568ab) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x152874)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21c434865) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1a626c49883) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b634c49853)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb214424845) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa33462885)) (.fork (leaf 0xe21a428831) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1e23b474871)) (.fork (leaf 0x11519b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x14a23444885) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023e4788c1)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [81, 73, 25] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14d86a)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xde1a433863) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea394718a5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c234466851)) (.fork (leaf 0x1f21e43a869) (leaf 0xc8589310))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10e1a5) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x20230458841)) (.fork (leaf 0xe21bc3382f) (leaf 0xb0559232))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3c47786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021fc3c841) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1da2b45588d) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x18c7112ae)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1ac3184b) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x13225442815) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1d22c454889) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfa1d432855) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c4f85f)) (.fork (leaf 0x19226444887) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x70060)) (.fork (leaf 0x1e22c454831) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x14b866)) (leaf 0x1ea2d452895)) (.fork (leaf 0xea1a432863) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x15a2744888d) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1de3446788f)) (.fork (leaf 0xf21dc3a869) (leaf 0xc458123c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e47a879)) (.fork (leaf 0x1ca2a452885) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xfa1b42682d) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3b45686d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x181efc2a8)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1d21e438869) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23c474869)) (.fork (leaf 0x16a2744a893) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1aa34c62895)) (.fork (leaf 0x10317b) (leaf 0xd259d244))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f47d87d)) (.fork (leaf 0x1d22a453889) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1111c5)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x108159) (leaf 0x5a034)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x14f86e)) (leaf 0x17e2dc53897)) (.fork (leaf 0xce18c23827) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x108133) (leaf 0x1ee39c718c7)) (.fork (leaf 0x340580a012223044010) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1101d1)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x16e2a453887) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0x108a0f) (leaf 0x11a884))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x114a27)) (.fork (leaf 0x1762744d81b) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14621c42883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1da2c45682d) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2bb)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1c43686b) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1b235c64899)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12de544a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1e43b857) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c62cc558a3) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023846f8d9)) (.fork (leaf 0x19226448889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1762d459833) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x156ea6290)) (leaf 0x16e2cc51833)) (.fork (leaf 0x1be1fc2f84f) (leaf 0x5209404805))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x400708de1b836050060)) (.fork (leaf 0x15623c4688b) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da344668c5)) (.fork (leaf 0x1ee1e43b837) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xfa1c436865) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13225c43817) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1b235464899)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15a2ac5182b) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x151872)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf21a433829) (leaf 0xfa1d41e835))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a625c49883) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1ec3585b) (leaf 0xce595242))) (.fork (.fork (leaf 0x107147) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e2bc53827) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1ca32462885)) (.fork (leaf 0x1021c436869) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23b4748d1)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3846e85d)) (.fork (leaf 0x14621441803) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023f4708c1)) (.fork (leaf 0x1622bc5588f) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1656c3298)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xca18c22825) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1da394718a5)) (.fork (leaf 0x19a2b446885) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e2384688cd)) (.fork (leaf 0x1f22043c875) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1822fc58841)) (.fork (leaf 0xfe1c437867) (leaf 0x119802))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021fc3e841) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x107151) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15787e)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xde1b435863) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2644a885) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1d22a452889) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d234464889)) (.fork (leaf 0xf21d42a835) (leaf 0xbb56f238))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3846f89f)) (.fork (leaf 0x13222443885) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x64048)) (.fork (leaf 0x1e2304588a9) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 51 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x15e6b5294)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1c61ac31823) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1ce38c51863)) (.fork (leaf 0x13a24446885) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x108177) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfa1b43282d) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1f236464899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1762ac4582b) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x154878)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf21c434849) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23c4748c9)) (.fork (leaf 0x16a2644a893) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba35469895)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1622a453889) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x10e1c5)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a458871)) (.fork (leaf 0x1ba2744681d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3105208c11021441004) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x104159) (leaf 0x4e01c)) (.fork (leaf 0x1822c4568a9) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x16c6d129c)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xee19c31847) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x103133) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a22444788d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e238468851)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x16e2bc548a7) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10416f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1b62744d88b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e438841) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xba15429845) (leaf 0x2023fc788c1)) (.fork (leaf 0x1da2c45688d) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x2b7)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf61ac3182b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13e2644b893) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23646b899)) (.fork (leaf 0x1fa2043e83d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x12d6534a4))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0x108175) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1c62ac538a3) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x19222442809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1762d4598a3) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(start h 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x15aeae55a)) (leaf 0x10f1b3)) (.fork (leaf 0x1c61ac32863) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce39471863)) (.fork (leaf 0x15a23445885) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x112a23)) (.fork (leaf 0x15a2a452885) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1c43682d) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1c236464859)) (.fork (leaf 0xfe1dc3783f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1d62b45588b) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x17aeee2a4)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe21a432829) (leaf 0x19231c24847))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a62cc49883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x122894))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10f1fb)) (.fork (leaf 0x1622a4538a5) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x19a31442845)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x11b886))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23b468871)) (.fork (leaf 0x1ba2744d895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746689d)) (.fork (leaf 0x18a29444885) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023c4708c1)) (.fork (leaf 0x1822c4578ad) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 48 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 57 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x168eca29a)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd219c31827) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x11518d) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1c234464891)) (.fork (leaf 0x1f22043c869) (leaf 0x120890))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x15e2a4538a3) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x400608be1702c050040)) (.fork (leaf 0xfe1c43784f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13a26c4988b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2022043f871) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1da2b45582d) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x158900)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf61bc35863) (leaf 0x13225444885))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16a2744a885) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1ee35c69897)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xa213425845) (leaf 0x2023f4768dd)) (.fork (leaf 0x1d22c454829) (leaf 0x12c6514a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1d42a835) (leaf 0xbc571238))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x15226444885) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 52 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 63 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x161ebc296)) (leaf 0x1ea2d452835)) (.fork (leaf 0xea1b432863) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d2394718c5)) (.fork (leaf 0x19a2b44888d) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1f21e43b875) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23d474879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe1c43786b) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1131ed)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1622b45588d) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1558fa)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d21c434849) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23a454869)) (.fork (leaf 0x13a2644a885) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x10617b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1d22a453829) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1e43a855) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14e23c44887) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x5d03a)) (.fork (leaf 0x1e2304588ad) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1706d929e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf21c434867) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a626c4a893) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1151d1)) (.fork (leaf 0xfe1f43d86b) (leaf 0x121892))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16e2a453827) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19a32462885)) (.fork (leaf 0xe21bc36851) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23bc748d1)) (.fork (leaf 0x17627c4d81b) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c23746a89d)) (.fork (leaf 0x14622c42883) (leaf 0x12789e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023f47c8c1)) (.fork (leaf 0x15a2944682d) (leaf 0x13e6754e8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x2bf)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xe21b43582d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19a32c4584b)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846e8d1)) (.fork (leaf 0x15226444809) (leaf 0x12b826))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1762dc598a3) (leaf 0x153ea053e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36f4180c2751b7d005e00b830185e60c0600c83019b720c066dd83019b460c066d2830186020ce66ab83399ae60ce619083399b360cde6c48337985a362a190cd791b090c066d283019b460c066a683019852353a00cc2f3003300646ae42f385e60c0617f8d4685e70bcc180c2731a6d0bce17882f385e6349a00bc26d002d0bc613682f185e23452136c26d06030c64680426d84da0c06011830185ce0c06675830199da0c06670830199c60c066698301997e0c0665c8301981632ea00bc01706030bc4180c2f306030064180c2ff060309cc180cda1060335e4180cd850603367c180cd8b06033624180cd150603349c180cd370603351c180cd5d060335cc180cd5706033564180cd4d0603353c180cd45060334d4180cd250603344c180cd0b06033434180c0d106031b345eb401980320c0617f8d4880330064180c2731a7100661798019803234a2179c2f105e70c8468c42f185e20bce18c8d0285e309b4178c30119e109b6011826d85e63352011cccd004709b46674017802e008e6bc8d86802f008c00bc321002f006400bc2ff002f09cc00bc319002f0bcc00bcd75002f35dc00bcd63002f359400bc2f1002f340c00bcd19002f34a400bcd39002f352400bcd5b002f357400bcd4f002f351c00bcd37002f349c00bcd15002f340400bc017066f335419bcceb066f338c19bc69317a9005e6668017802e333a178c30105e30bcc178ccef05e333c4178cce305e33354178c171199d008e178802385fe008e13980238032008e19080238632008e180802385e6008e17380239abe008e6b080239a9a008e6a480239a72008e69480239a2e008e68c80239a16008e681802399de008e678802399c2008e66b802380460cde65c8cbe86430c64190c3211a090c6667c831984de33ea178c2ff05e30bc46a542ff9a7a0bfe0018d3e85e309cc178c2f11a7509ce696827384e634ba178c01905e30bc469540198672006619080199a36006668e80199a160066682801999f2006600c8cfa85e30bc417fc3391a3d0bc617f82f185e2342217fc31905ff0bfc67b4319866e0c6618c8cde866f0cf419bc33719950cf683f833da0fa32da19cc2f106730c8468342f185fe0bc61788cf485ff0c6417fc2ff19b90c6619b83198632332219bd07d066f41ec65a432185e20c861808cf285e30bfc178c2f119b50bfe18c82ff85fe331a18cd07b063341e4659430185e20c061798cd885e30bfc178c2f119890bfe83c82ffa0ee32c2179c2f105e70b9c66142f1a0ee0bc683a8cae85cf41d4173d07319590b5e82482d797da411a005c00b1e710af60058f36853f002c79a429d9e66002e5f18f2c80130024005cc6300150a5e004829798c2002a003c009000f317c0054005800a001e62e800685230014148cc5b000d0a36002828d98b2001a141c009050730c40054003800a000e612800680030004001cc23000509de00082779842000a13ac00104eb307c0014273800209ce60e800284df0004137cc17000509b6000826d9826000a134cbef04d32f945ff425197da09465f18bfc849b2f94126cbef17f509165f1824597da2fe2121ca73001508de533800a846728ec005422f9472002a116ca350015089e519800a843b28c40054215945e002a107ca2b00150836514800a8413286c00542018016080650a800883ff26ac00341fd9352001a0fcc9a7000d07de4d2800683eb268c00341f39342001a0f8c99f000d07be4ce800683bf266c00341db92de001a0ecc96b000d075e4b4800683ab259c00341d392ba001a0e8c957000d073e4aa8006839b254c00341c9800e07264a58004838b001c0e2c9490009070e00381c3928e00120e0c0070383251400241bf800e06fe4a18004837b001c0dec941000906ee48e80028373246c00141b38dee002a0d8c6f10015069e372800283471934003418f8c92001a0c6c647000d061e322800682ff190c003417d8c82001a0bdc63f000d05e631e800682ef18cc00141758c0a000a0b9c5e1000505c62ee800282df11e4004415588ee00220a8c475001104f62398008826b11c4004412988de0022093c46d0011049623480088247119c00441218876002208fc4390011047621a8008823710c40044119885e002208bc42d0011045621580088227108c004411188420022087c41f0011043620e8008820f106c004410588320022081c0090207105c00541018012040620a800a81ff002407fc413001503f600480fd8822002a07dc00901f7103c00540f9801203e6206800a81d30fb400240e787d60012072c3e7000903861f0800481bf0f3400240d78786001206ac3c10009028e1df800481370ee40024099876a001204bc005012f0eb4003409587160002049c385000102460fb8000811f07d4000408d83e60002045c1f1000102260f78000810f04a40044085824e0022041c12500110206091800880ff0484004407d823e0022035c11d0011017e08d800880bb0464004405b822e002202cc1050001015e081800080ab03fc000405381f60002028c0970009013e04a80048083023c002403d811a001201dc087000100e600080398102000a01bc001006f01fc001403580ba0002019c05b000100c602c8000803b0154000401b80a6000200cc0510001005e01d8000802700e40004011806a0002006c0310001) (ReplayFast.packedGroup 6 0x14460ca8bd8818b1aec062c0c517bd143e5eb850f938a1b6a286c8ad17c1142e3f0819a89b31364285cc3b09a514265f08509979a22b21acc35917cd13d65f584f5979a13d64e184eb924a2802234c5b508d32a5c234c5ad08d32fcc234cb3908d1138e52d8194899b16945f944cb97e6132e05184cb81ae16721abcbf106af2efc1ab423597be08d65ee8235900608d2264c00709931264214429583d60a5614a8260898b26c4262c9bd0499130e7f184c3800a3f921f5c79307d51146228842889830b7418b44bd824612f609e81e8824b049425ec15503d112e62cc84b982521672232c46517b112de5968bf0896b270425aca9716f912b64f0824c895726dc255c9cb049912765ec849d825e12760ac819a840f081c5ec449395be124e4e4895e88f3076c23cc68908f3076423ccbdd08f30b7423bcb9f17e511a65e0846988d22e0223ac78304d111ce05284738cce11ce330847381da11c60388bd288df2cac237cca3164d11b6034846d80c22fd2218cbb1165906c616c81b185aa06c621881b080b72f6402dc19100b7064c02dc05b086f04741284431886210de21b846b84222f6221bcbf3086f2e9c21bcae1086f2f7421bcaf7086f10dc235ca4b166510de003843797e610de5d3843795c210de5ee843795ee10de599843794a610de5278437886e11ae5f3846b97b211ae026846b97b211ae5f5846b832211ae0c9846b80b611ae08e846b84a211ae091846b899e11ae1ca846b873e11ae5f4846b9382280221bcbeb086f294c21bca4f086f135c21bc4d1086f2f9c21bcc57086f0e7c21bcbe9086f270450041b185b606c616a81b185b206c621881b1886e06c610581b183622f6211bca99046f124c5f441b188b206c65ee81b197e606c611b81b1836211ae134846b974e11ae570846b95ee11ae599846b948a11ae5f3846b809a11ae0c8813688d327045f54433824e10ce09e84d683632fcc0d8cba703632b840d8cbdd03632bdc0d8c7f1036310cc0d8c851036306c4234c46908d70664235c19308d7301c235cbd308d720bc235c66717a911a62328b3288cf315c233c48908cf0cf42684461954a1186558846188b210f626b843d98ae134221dc1d9083705e4126423797e608de5d3823797ba08de57b8237966a08de5d08237954608de11b841b955a106e22c841b89ae106e247841a88730764126443797e610de5d3843795c210de5ee843795ee2cb221ac9d5049910ce5ee84338fe210ce3a2885088632fcc218cba708632b84218cbdd08632bdc218c5b7165910be59b8b9e885b0b54216c2e906e110ae2478427840a133a212cbeb084b2754212c9b3140d108e4988bea88432bfc210caf908432f74210c50d17e5107e200841f87fa107e500841f924a2fa220ec71f083b1c1c134441b95c22e1220cc4e1083313a45c2441794062faa20ac545082b2d245f9441383d210460d0841183520942207c16d081f111c0cc440d97be10365a1840d8d8a21c2078cbd701e3271c078c9c101e303c41fdc07917d10fd65ea83f58cf60fd632b86a087db167c5f943eb8f320fae0d283eb84d20fae14b8250809b2f54026c047009b01341f5cbd307d7199c34d435b8b3a2fca19dc92d067724dc19dcbe706770f3c19dc33b06b50fa649683e9869a0fa61e78be684ff2f7413fc16504fd0f9e4568be087cb22b45f043e397922faa1f0cbf107c32cb41f0cc9d16550d6e1ad8be687bf2f841efc21106250f76838908086430c847d843d986423eba1ebc3211f5909de13b8e7087a709dc73743cd84ee39b21e5c2771cd50f2613b8e68802f005c6fe4339867237a21e3c3391bcd0f1619c8de487870ce46f143c186723782180c3011b910efe1808dc687770c046e243b98602370a1dbc3011b81006600c8db6876b00646da42f385e636621d9c2f31b2d0bc61788d6e87630bc46b6433f867e354a1d7c33f1aa10bfe17f8d42875b0bfc6a0427384e634ca1d5c2731a6109b61368d2280f701ec68843a980f6343a18cc31919fd0e9618c8cfc8047008c66943a380463342173c2e719810e761738cbe872f41cc655438b97ca2352199cbe3066508d65f68234803f2f8c00f438983a20e264d7824c870f2fac1c3ca01070f280c1c3c1d1070f325c126438597a60e1601283859802009a1b8c8b517c100be0178bd286db1fbc1b6c36d06e313f45ee436d8fde0db63fd836b84fe2f720cdc19b17b10da65f6836997e20da657184f486cb02941b2c0a106cb1a6c1b2c5f117a50d865f8835795c22c9a1aacbf1069f2bdc594434d97ce0d36493834d926e0d365f4834d863a0d4a1a4c9c516f90d1e570834795c609721a2cb3917010d0e5458343951a0d0e09b83418406078219ec4a5067b12b412843219f4e0c860008fa884ef398c13bc2771cc9006617980199b3a006600c832085e70bc4179c2f3067900661798019803235ca178c33f05e30bc46aa42f385e20bce1798d58867f353419fcd4f014b029419fcbd7067f19945ea40a5814a0cfe5e9833f8cd62f5219ecd71067b35e46c142f185e20cf617f8d4485e30bc419ec2731a690bc613682f185e23492136c07b04db09b4689407b9a1601ee686807780f601de5eb80778c4a01de03b8bd2802f0ce400bc0171bd50ce66ee83398506377a00bc017067337346ed40178602005e00b8dca8603)) (q (ReplayFast.packedGroup 6 0x5fc28b46c7830e1b1e0c785168bcb249c2f2c5e50d870c745f446b78d621ade35c824c8d5f088435746b582922f4a357c13104bd17562ea8bd28d5b0b7c356c8a117b91aae5f886ab88c614c21b1c9c106c72eac5c0435d86ba0d8e1b18bf48d532f4c354c0250d53300c01543398be60ce65ec8339826e0ce234ec69d17a915a634d856989ee0ed6331862a873b24ac1cec9270ad10c6618c839d97b20ce610181908603030412242e79af2360200bc01700330ce400cc01905cf37346ec402380460b9e1738301872e0c066548301994e0c061ce830199720c066028cba80330c0400cc019076b0ecc1dacd8b076b36241dac3b50d53368c354cc2d1b491a9673986a5840e39d216dc6a505b72f7c16dc6a905b72f8416dcf0905b70b6c78346a58d4a1aae5f986ab9e121aae44d8f068d533c24354c3691e0d1a9678486a585ca3c1a34fcfc50d3f0a347e343ff87fe1a7e5f4869f97d61a7e4e08fee87ff1a7c1ffcbd707ff3fbc1ffc3ff1fd91a7e7f7869f93a23fb234cd0130d33001c80a4697a04a1a5e22d90228d2b40ac34ac00920591a4682e8691a0be1a463488693968a2f7a348d05f0d23154482e4651a0961946328869197e21a46274904c8ca3412c328cae3209919268288649a0a6192632485078a0e2fca324c6490ca319445f8468f84320972345c2510d171464345c44309a11a1e32a824c8d0314641f64677884219de57b835a8ceb05a433ac16117e919ae79d866b91823cf2332c5f90ac119764278bdc861f0c3c5f0464b97be192e43c864a8cb700141264651a0a2194627f9052826704cc328c14f0a31193e834906a8c9b13f429c464b8fde145a324d0510c93108482942a7854e2f7a323c69f17a919160ad864582ae2fd2321cbd90c8704dc321c4ed0c8317e40cc416d82ba05b60b682508c7f125c128463d840a18f609b81e88c77082c31dc48f03d111962328bf28c73358c31cc68b1ac9117e269845f822a133a22dc45b08bf117c31ccbf10c73298c5f3463797d218de489863799162442232caf70c690c6652d831988ca2fc203dc31900f518d65d08bf28927232c249463384320cca318c13704bd18be79d862f919e3cf20fdc1fb17e918b610c82608c3b187430d462b8cf618ae344824c83c7078c315cc4103d518960398625814216e230fcba317e509661108259825a096230ecbe90c3b31dc48b461b92262fa230bcb9d17e518560508bd289ef1a745ea436989ee0da2309c4e90c2713845c14611925a2802306c87f0c1b221c306cbdf0c1708645ee46098fc618263ef83128c0f21445ee460580e2181609981e088df13c4237c52b08dd180e0598603817a09122ffcbf10bff108459645fd97ba17f643c88508bf305942fcc15904a117d610c825e89ef0ba427bc88117bd0bae34d82eb809a0bae3008be685cb0b94175c2eb09ef2f841b4c88917b903b603c80ec818b2f14062ca8b16f9030e06180c5818a091219acbeb14010cce15a8333826e098204dcbe701372f4c04dc8c90137026c199c333066b0da419ac33509ef12ec27b415f82be17d60b18bf48bdf21fc45945ed97a617b62ed85ed98e6174a283c5070bdb2c1c5ee45e997ae17a603980ee8bcb249c2f2c93706f30de45f445e397a6178e01585e386b2178e04085e382420942078c9c501e117863708bd688a31374228c32508a1154659d85518aa22fca1bdc37b17d1141e21085078a0e2fc207bc0f717ad177e5938bf084fb09f45ee45338a662fc22eec2a517bd0d0609c83408bb304e40f045d797d2175e1958378880310042ebc3fd0baf2fac2ebca010baf249c5f445d18fbe22e22e7cbf30b9f2ecc2e7caf70b9f221c5d045cb8272171e038855a8b8b0c741bc45c197e6170616e85c189fa0d6a2dfcbd70b7f1b742dfcc750db516f60f085bd83d616f603e85bd824e09422ddcbf10b77295c59345b981da2f5a2d1c49103c1167e16e859f85aa167e16f859f97e6167e5ef859f96722e822cecbf30b3b2ce42cec87f0b3b2eb45d0435386a62f9a2c6cbd70b1b1b742c6cc7f0dc116265528589954609a213dc27b17b915f6556857d956209a22bcc2af0af30b6418945778c2615de30d8bf68aeb24b42bac931099d15ce5f08573979e15ce3ef88ac8ae32fac2b8ca010ae3326c504419397b2064e22c81928adf1f3c2b7c7dd17ed15ae1ca84ce8ad3082c2b4c48f0ad316d4267456585ca159616c85658a2e15963f78bde8ac3064c5ec455f8a32135a2aec12f0abb051428c410d97b204360c9810d821a157622182508ab70b242adc20b0ab7123c0f0427984f22f72271c4e317b115665f88559975e0d521a7cbf1069f2ec41a7402997a600a6607802980522f4a2a3c5471fa9155e2a38fd6852f0a5c810455597ae15564d9854f8d721b6a2a3cfcf0a8f0a447e84297a0360a5e14b901c832b06545ec44758f1611d20cac19b032b30ec0ca454585ba15165ee854585ba151616c854585ca15165ef85458fde213a261c4c31fd114ee2618fea896740ec259c4b3207914de103819a8a6b2fc429acbbf0a6b2c9c297cae10a5f2b8c12b452d97c214b62dc852d84160c4a293c20b062514865ec85218406066a214c007085114662538519893e094228bc87117bd0a061408bdc877b0a341dec4df0779145627082568473145411c451394c6) (ReplayFast.packedGroup 6 0x1a463978bd28a7711740c844bb97c212ee2da830a8867105c219c1d7070d102e09a805a87ff15d41eec39f17cd0f0e21983c388fe07a203dc07b1d110ec670e8e36867f37cc70242ff85fe0cfa03dc07b05e312ec178c40b05e30ffc178c3dd05e30f0c178c2f1076109b63678be08047008c1364273804609ca173c02305cd130e011869080f7008c03d44bb804614ea205c02309850ffe01183fe87bb008c1ee43c380460f0a1d8c02307610bc601182f0874f2d4446c40c988160322179c4bb074d008625d802085cf0b9c179469185ce364a139c2730d2109b61368d8e8d2309b46ca42f184da0bc21e4c69120c90b5e81f82d6852f0a5c81c43c187920f02383c3c920010c867c883208d333e4434c47059f1e1a62381cf651ef11c067b28f7a8017002c7a6465180163d2a1dbc651076d0f4e74c8eb2877f3a6c75a42779c9209da1d5ce490755005e00b8e2c87670ecc1df42f385e60f4a136c26d1afd1a96833906a872f32ec1cb43c18782400a34fc3c11ff909b61368d6885cf09b41734691a0b61a4216bd04505ad0a5e805829687933ef41e443219f4a0c8234ccfa306410f667d083d88d2f3e7c1ec43d79f3a0f5a34acf9b07ad002e795800a857b3c9c15e429f9e460a7a14ecf2105390ede77a83b6875f3bc41d743ad9dda0eb216dcee905b5194676687148c933b2438b45579d8a1c622a3cec10e4909de72f82768757398413b43a99cba0eaa1d2ce5907510e8e72a83a480f70e8c03dce5100f701ec71a453b9c7201ee03d8e1a8987387c03dc07b1c050ffe703807b80f637c21eec07b1be90f1e6eb83c6878b37541e243c387ba0f0a19fcdd1078501ee03d833e87bb01ec6e943bf9b660efa1e9cdb1077d0eee6d783ba877336b41dd43b187620ee217fcda9077101ee03d82fe876336ac03dc07b1b190bc603d8d9085cf0bc4173427387620b9a03dcd7d00f709cc6b34023804601ea1e6d06d07b90f2e83783dc872f329c1cb42d78c920b5e16b8650852f1a5414bc697052f0a5c1e5d0110d310f261e4870487830f041ff43c9879214ea1e0c3c109850f261e48fe087830f047ef43c98792155a1e0c3c10a8d0f267e1870687833f0434f43b78e1e1c021d7c7110e150eb6389870c85b71c8416d427784ee1c0a1d5c3d30e350ea61e6871e874b0f2c39343a387921a9219fcdcf07810bfe6d383b684db09b419f427384e60eba136c26d05fd09ce1d183ac84db09b413943a387560e8e69083a387520e8e67283a4872f0e8c1cbc39719791a4e2a886928edf22e418942eb85d62f52086c10d033514b65e3852c8df71bec5ec46cf855a1b3a374c6610dd11db63308bd48def2a2c37b4451800e11423b5c5ef17c111be22d846e89270a3424945798af22f8225cc8ad17c1103e2078bd8886310c45f8434d925a0d3204dc113013500a6014802e87df12e45f9438d800a0fba000c00107190aa61548bde85470a8c5ef45998b322fca3b4c87517bd1d9e4598be08ddf22bc5f0427584ea1bba3b2c86d17bd1d8e4378bde86ff0dfc5f445318a622fc23b0cb9b17e51b7636e8bd6805700ac5e94027804e2f4a0ccc19917b1065e0cb8bd8832306445ec475f90962f723aecb2917e11d6e5988bf08eb321cc5ef475790922f723aac85317b91d4e4288bdc8ea321345ee474f94122faa3a6ca0517d51d2e5058bea8e8f281c5f54743800a26b237fc2830dfd166e2cd8bf285430a845ef45978b2e2fca2d0c5a117e51d064788be68ba7174c5e9430d861a2f8218ac31517c10c4e1898be08a7314e45f8473f96562fc2185c30b17c10c461888be08db71b6c5eb46d98db22f5a36fc6df17ad176e2ed8bd28d371a6c5ea46a38d462f52079c0f317ad03d607a8bd686fb0df45f4438387062fa21c0c38117d103be0778bd68e7b28045f546a18d422f52016c02d17a500960128bd28e7723bc5f3473991d62f9a121c8e917cd06ce12181b287d72f5c1f5c9c50db906b60d683ea8e6f082c39bc48b03c11cd610f873590062f72399cbeb0e672714500473185821cc60a481e08e5f17cc5ea472d921e2fa220ac551082b10545ef4507851a257a117c2d5045f0b74117cbdf045f2ce45f941b3845e06ca210c4210a0d05760ae8bd88e572f64395c45903211ca65718729977a0d22011c02319cd1a963528e788e4f1a9473d47259da23b5a390cef91dfd0b6e16d8f0e8e3f1a9473e471b8d4a39fa38cced11db11c5e7688eda8e2b3b4476e47139df23c02388cef91e051c3e77c8f048e1b0b6c788470b85b63c4a34fc69f1f951c1e34f8fcc87ff0ffc7f9470587fe3fd234cc69920311a5e34b90288d2b1a5481847038d4a3a02380c2db1e291a463489060803300646fd46518ca2413a324c64920a9005e00b8e148dfb1f7c37ec7e1099d1bee22386fb82ca06621fdca9107f513fe09684ff82820942210c4ff084310845f846f997e22cb237bca8d0def2a2437bc3fb03c11bd603c86f589360782152c60305491bce27886f389c22c9a378c2570de31454378c4f1164d1bb6053825c8dd704fc5e946e9814a1ba632f86e98d6a095a373c9b90c551b9603b86e580f21b62371c2dd17e514f603b853d8c4214f62f28bd28a03140429e46e197b21b860c886e18282016a367c2d5062506ce0d982688d9b1ae428b46cb97e61b2e2a18bde8d93))) (q (q (ReplayFast.packedGroup 6 0x20ee5f9883b970620ee570883b95be20ee1a3883b90ae20ee347883b8fee20ee3ac883b97be20ee360883b907611d242ccae110b30d1c42cc60d10b1217e09b86f490b713fc42dc11b06d521665f588598e8e21664ee885996ba2166571885995be21661a388598d1e21663dc88598fee21665ef88598d6e216636080f290af087c42bc81904b91c6e10c871b843e1c6e5ef871b96721c6a42acb970e8d1d26172874890a70c7c5f348518a060daa1ffcbeb07ff0ffc39e46b18436096a0bfcbdf02ff2f5c0bfc7b902ff1ac40bfc6dd02ff05fc40f483783ae1512229c453106d074e0bc81d383a61ee2427c1310a31213623f825090972f5c425c621109716fc425c6d9109707dc409484988be21262698849889603da337cbd70cdf1884337c66f0db1211e091878482eb05d45fb477382621dca422c4450afb13e4299452797c2149e2db85268ad7115c2b5433d8afa0cf2421cf3b10870cbc79e431185aa0c42420ce8310831cd474246bb9b161aee35d8d8888071014201c403048920f67bf883d98aa3df23a6c4350e9920ee21a822c907304fc12b480d97d22036313880c86cf3cec1b3c8c91e790d7e7bf835f9efa0d7e1b3835f86be2fd241bc44704a120d609b8256845b185c116c22d08ed20ce19787408daf01dc36bc82b0dad20c65f088318b6e20c6105830a905b3d5c7b646d78dae16e208ac11501ef04f412840f381ee03ce60d80f284eb279c13a40ed905603b64e080ed938a03b60768be890230fcc408c3f904890b7e11782df85be1fda400c0770db106ce5f981b38d5a06ce5ef81b3836620064008810901b2fa4406c925101920ae4e38bea905301c439847d997c21f6610887d88ce319c43dc4827852209323e6ca970f9b2a6c3e6cbe90f9b0e6c26c406f88ba15aa036c45d0f99019e033806d80de2fd2032c06500db01b45fa482596722e121c1c4d50707102c1c14823845e2e1240fc6db103f1eac3b2481d88ea20763ff8758900710d423b475795061d5e54982688e931ab45f947458e921d120d9cbf303672f740d9caf703672f7c0d9cb390367200c0d9c465036711dc0d9c51703671d640d9c439036706cc3ab481b88b60662409c659102719c41264811845e20463f588118fee0d1a400cbf310031ac4400c8010d6d203e400824c887307dc21c47458e8a09a2406c8bf0e59201e4e78be8900310d4400caf508ed1ff65f587fd924a1cf23fdcb3917051fe610f87f984321d923fbc21f0fef086428b47f584a21fd609a837c8fe72f5c3f9c24d0fe71adc3f9c6590bc11fc603c87ed93822fa23f5c22f17051fa65f987e985b22f7a254c5ad17e5128625484a1894209423f3c75d0fcf075c3a347e597161d1a35ec14904c11ace35e86b38d660932187c30f17c11f8e5ef87e384421f8e0d082a68fc312445f4475f8ebe1f860c787528fb71f6c5f047dd9e761f7618f8f3c835738cc0d5c1ab1c611f6e10587d98b5a0c4a187c20b061f16b4187447388e61f663308bd68faf21fc3ebc60d0faf2f7c3ebc2e906d51f5628c87d5867a173a3e9c0a50d351f4618d84288f3308443e847938f321e4e3c982688fa316d418b478397d21e0e1ca87828f9b0e5426a47cb95ce1f2e4dd87cb9196141a3e4cbeb0f9310d42e247c797ae1f1e31087bf8cbe1b623decbeb0f7b248c39e47b997d61ee621a874681ab0d6406ac0d506a516665f9859985ca16623d8cbeb0f6317143d8c9250f4f07641c347a585ca2fca3d1cbeb0f470ffc2194665980e19960a286648acf19542b3c6690acf10d45f545638ace158e2b184d68f3b01242b0479b88ba2f9a3cbc0490f2f04b43cbc1410f2f17e40864795860e0f92238c66108e3199c238c47117ad1e4667087918092338a2e2c5c517d5059e700816782ce37fa114cbdf04530684114c22905511e3e333878f8be21a6a21ac9dd08691e1e35080ab815a02ae05582448afb0a0c2be4785823609423c1cbe90f0701d427140bf9b1602fe05f8d888b8b1d1c2e2cc91082d138e2e28be88873061c21c41fb94ae2f9a021c45b008704dc021c15f0087138c021c1990087010c0fd477f95ee19723becbdf0efb1cd43ac477b8c561dee57e865c8ef309843bcc1990ef301fc21b471380ee1c4a3bbcbe70eef17c43bbc8bf04851dd65228775949e09a23b9c21b04bd1a1e334868684672f9c119cbf104672914119c75d046708cc39c47278e4e2fc23b8c43f0ee3112c12846759fee19d633a8ff88e5f40f4397c57d20751c962ef8725843a12da33ac9ef0e49037e06f828088931154224c44904a119165ec8645840a19160f486458e1e0662236c32d08510c96192842882d319140b4c67504a105860218bf480d301a40b0c64502c309440b0c16902c30584236472795e61c9e522875c8e232f7c388c4150e231b2c388472593da0932390c16504a11c7e5ef871b835a1d62382c67904991a5e7b086979eba1a5e38286968e33117426747078e162f7234bcf750d2f3dc434bcf8b0d2f3e1c34bc6970e0f1a54383cfbb0e0f3ee4383c7070e331a7c38cd009052d1b2e43c86cb910e1b2a385c70b17b11c5e5f9871590fe2f7a389c7bf03c11c463f787588e1f01f4387c2510e1f110c387c11d09ad1c3605286468e1717e40cc46cf808e2f4a348c2070d232f64348c5370d2330540cc40498092) (ReplayFast.packedGroup 6 0x8564d88215937a085620b8215842a08765ee821d8c5608761b2821d8b720876039821d97a608762f884f6842b1d2410ac2dd042b0b5410ac215043b2fcc10ec70d17bd085610e8215842a167a2f6cbd50bdb1ecc2f6c2090bdb116c2f6c4950bdb02b42f6c5b70bdb310c2f6c5ad0bdb1fdc2f6cbf10bdb2fac2f6cbf30bdb2f742f6cb750bdb2d8c2f6cbd90bdb17b431ac0a50c6b18d436bc5ff0daf10c436bc69b0daf1a8436bcaf50daf012436bc4c50daf064436bc67d0daf090413e4635937a18d65f986358e9218d616a863597be18d631a86d7843a1b5e57a86d788ea1b5e1fd84c48c6b2f7c31ac63517e517b605685ed892a17b611b85ed8f6617b65ea85ed8b6e17b65f585ed8b5a17b65f985ed952e17b65ba85ed97b217b65f485ed97e217b64d885ed938a17b641585ed988617b622d85ed858617b636b85ed8b7217b603985ed97a617b621885ed8e4a17b657a85ed8eae17b626285ed8d0e17b638485ed8b8617b62e985ed8bb617b62f6871b80921c6e5f3871b83221c6e1ca871b863e1c6e0a083828c6b1c6c31a47b384161ece24a87b3952e1ece5f487b3815a1ece41587b385861ece41487b397aa1ece41d87b3846e1ece18587b3862e1ece5ec87b38e921ece22c87b380de1ece26787b397ce1ece21187b397d61ece39987b393621ece45c87b386ca1ece20b87b38f6e1ece3d988598b722166039885997a621662f888598e7221660ea8859898a216634388598d4e21660c685da90772dd42ef4829815a20a62db882996ea177a360c1990d8330540cd40c181821b063608829848a20a614884c4900b21fc45c47f797e21fde2d687f797e61fde5ba87d195ee1be224ac4950fa3082c3e8c0ad0fa30b0c3e8c7d10fef2fac3fbc0f10fef03443fbc1e10fef04dc5ec47d181da2faa3e6cc6f0d4102b610580ac89c70e54271c4e317d11e861e78244864f3cec193c3271e79054e0a98428854b0a945ef44e380e6138a3cbc39f0e791e4e43c88b88d031a045f9475f82821d2e22a87d089a7028412b4041808209f213dcbd304f70c7401241b386f606ce626837c815b02b40d9c2c3036721945ec40ad84f602b60d980ad953602b605684d397b2134e22c8614815b0b0c056cbd5015b06cc056cbf1015b09ec056ca9b015b2a5c056cbe9015b2a4c056cbd9015b01bc056c30b015b0c5c056cbe7015b1d24056c365015b1cf4056c615015b1f34056c45b015b113c056c5df015b14d4056cb77015b2d74056c12d015b04fc056c7d5015b1464056cbd3015b02b45ee41318262117e22f84d381ee134a38cc6870d4d1ab626986ad98a2135a13dc2c304f706cc13dcbeb04f7125413dc73d04f72f6413dc13704f7078413dc07904f518561ff84ce84f72fa413dc7fd04f724ac13dc71917cd06ce16181b3836609ee4328bd8845b09fc27f421f9b16087e3608d8883672f540d9c2c3036716d40d9c5b7036716b40d9cbf103672fac0d9cbf303672f640d9c22d036721b40d9cb5d03672b7c0d9c1b3043f2f7410fcaf7043f0d3c10fc21f04f71ab413dc8870629087e5ee821f97e6087e3af821f88ee087e113821f93aa087e21a821f8eae087e315821f900a19720d9cbf103670b0c0d9cbd503672fcc0d9c86d03672b840d9cae303672a5c0d9cbe9036708dc0d9c1b3043f1ab410fc315043f183410fc87f043f216410fc365043f097c10fcbe7043f074c10fc06d043f1e5c10fc129043f04f415341b3858606ce5ea81b397e606ce5f881b397d606ce43681b396ba06ce54b81b397d206ce54981b3846e06ce10f81b3836609ee0568614843f2b7c10fcae1043f2b8c10fcb5d043f2a5c10fcbe9043f08dc10fc315043f22e410fc747043f216410fc365043f1ee410fc7a1043f029410fcbe7043f0fec10fc1d3043f1a8410fc06d043f086410fc5f5043f1e5c10fc439043f063c10fc129043f04f410fc877054d02b65f880ad858602b65f980ad90da02b656f80ad95c202b657180ad97d602b616a80ad836602b65ef80ad814a02b605380ad813a02b63c980ad884202b657980ad95ea02b657b80ad88ea02b63ac80ad87f602b610f80ad886a02b612680ad84be02b63a580ad8c2e02b600280ad828202b61cd80ad848a02b619e80ad80da02b626a80ad97ce02b60c280ad8be202b613d80ad815a191a3c9c2d50f272f7c3c9cbf30f271d743c9c59f0e3711dc38dc2150e1b10d4386c47507f71d8c1fdc1a30eb106ce11781b3970606ce56f81b395c606ce16a81b38e9206ce16181b3868e06ce41d81b3836603ca116cbd9045b16dc116cbf1045b2f54116cbeb045b08dc116c5ad045b2fcc116c2c3045b20a4116c63d045b04dc116cbd3045b0784116c3fb045b21bc116cb5d045b2b8c116cae1045b2b7c116c52f045b08b4386cbdd0e1b0d3c386c45b0e1b0ce40e9422d826e08b612f822d97e608b62fa822d97be08b6116870d8d5a1c3643f8314845b2f7c116c21f045b2fcc116c7f7045b1c6c116c759045b113c116c793045b0ce4116c70d045b10e4116486f8b6a21be2db886f8b5a21be4368bf28eef2f9c3bbc9250eed1d7e5f9875f8ebe200a436cbeb10db21b43a341d38d36074e0e984f690db10c4436cb8b170521ae39a886b8fde0982433c86717bd21a603c81ec90cf11d43ac4865826e1bda430c7450ea5)) (q (ReplayFast.packedGroup 6 0xce5f4803397d600ce1ca803397ce00ce1cc8033873600ce1c88033842200ce54d8033952600ce541803397e200ce5de80338e6a00ce4748033832200ce0cc8033809200ce476803391de00ce5e9803380e600ce1618033841200ce05080338e6600ce08480338e7a00ce20b803382be00ce415803381de00ce05d8033816e00ce019873b97be1cee1bd873b865e1cee121873b8e76202652288098eea20260ea880988ea2026262880990121d92477ca9711df2fa4477c39b11df2fc4477cbeb11df23cc477c04911df2ef447748f397d623ce5de88f396ea1cf2476ca9711db2fa4476cbeb11db2ef4476c39b11db2f5c476c9c50e7923a654b88e997d223a61ca88e997ce23a65f888e997b223a637f88e9873623a610888e991d223b65e988ed828223b609688ed91da23ce54b88f397d223ce5f588f397e223ce5de88f3873623ce47988f58e662f5a479cbd311e72a5c479cbe911e72fac479c39511e72f9c479cbf111e72ef4479c39b11e70b0c479c41711e72f54479c5f111e723c4479cbf311e7159c34d48f185ba1f62477cbd511df12dc477c69b11df195421948ed97d623b65de88ed951623b654d88ed91d623b65eb88ed841223b618488ed882e23b626b88ed97aa23b628c88ed8be223b65f988ed8ace1a6a475cbeb11d7271439e48e9827e2f62472c32b04891cd654b873597d21cd65f5873597e21cd65de873587361cd65b1873c8dff2f6437fc4590dff116c37fca970dff2fa437fcbeb0dff2fc437fcbbd0dff0e6c37fc73d0dff2dd42ef45c38422170e2db87348947061c251c17b0d4505ae5d5816b97b205ae108816b858605ae024816b8e5605ae0c8816b97e205ae22d816b88ba05ae1b0816b97ce05ae2f8816b97a605ae050816b89a605ae297852a82872f640a1c04902870a0c0a1cbe90287050c0b5c13f02d705040b5cbd302d717c40b5c5c302d72f9c0b5c6ff02d70e540b5c45d02d701b40b5c56102d7016c0b5c40b02d712840b5c4a302d705ac032c06506f9238e0c7876491c32eac470c74911c308bc470c2d511c311e4470cbdf11c30d14470c6c70989237e3fc827c91bb249446248db85ba236e2378bf291b30b7446ccbab17e5235e5de8bea8967410c259c4b305ad23567a888d591c23d3a469cbdd11a71fbc3aa430d86260c36617830c91a32f54468c6610d3502ae33e80aa919f0b5418b48cd97be23363f7840c909313ec29941e58c0a079642481e4918f1c8c463c4e116f923162468be88cb70b0c32dc2ad0cb72f5c32dc72517bd02ae34680ab8cb602aa461c87917bd230641c8bd2917f21e445fc87f117f2f7445ec4fd17e518fe241863e9177122445dc44b099d22de32f8bd6916b134445ac4cf116b122428c48b38db222ce44e85e09163168c458c1e511630174424413183ca04c60a58130915f08dc26748a389561b6a3d3c1790f4d204e0bc881397d6204e49687a78f4e105a3f9c92d08651e3e03e84368e2b155438acbd70e2b204c38ac7f30e2b26fc36c452b88b614ae29585de8d2f11645ec42b997c20ae615c86978e2a1d9a2cfcb3908ed16265458589977616262c4859f95ba20921e3c1eb078f228c0f043b38f1e2f521b3c14909a50bc62cf82f19fb61a5a13bc36704ef0ecc1784017802e09da1d5c0170755008e1b3802284e70d9c139421d843a0f1a261c36709850f067ed83c0867f0ecc19f42978b3e0a5a34fcfdb0d3d01ee1b3807b876601ea455c3b31bed22961d98df88033006470948a3824e228e0418250913f01145fa489d830e22760f8824c9093212426744eb97d613ae4e084ea9137108444dcaf511372bdc44dc4c5113709f444dc657113719f43504895844a225610c88958c1a22565ee889595ee2256315865c91232a2c448ca8d03c11c8e571872389d22fc20a3c723028f051c5e9442d85ca10b65f9842d910e10b643f842d97ba10b62168bde8f0b04a43c2488f814a223e05086dc91172f5c445c6b70db922265f58889924a1d3a29dcbd90a77011c29d488580ea0d02440cbf111032bf41f0478997522fca3c0c7890f031e045fb487b80e621ee1fe85b890eb2f5443ac66d0f7121ce22d887395aa1852438c42110e32bdc1f6486f907e13da436c44104a110de09e843690b3138412f483d97be20f63b1883d990a1d9241dc077107718a40f0479b924a1e6e3cd839c9053129c414c44309ad1fde31587f7849a1fde57e85448fbb009c3eec3850fbb00745fa4325889a0c923becbe10efb0c4c3bec2610efb1d243be47b382561ece09d82508f4322ec283479180ba09423c1c5b30f0712343c1c2110e6b116426746ab97e21aae355873587a21e82392c9b90e372d0c5c0470d855a17d236bcbd70daf2fac36bc9c50daf1b7431ac4390e8d0cde3f0878285cf0294173c8211069089611282e78e6a2f7a00bc019002f005c70c421d86ce0876173821d9b4a08766d1821d866e08722f6cf930bdb20f47ca459fa06a167e11b9032803300641d9cded076705346f743678f222f6210ec4c3076508563ee821586ce2f9a104c2c3041317b4104c209042b082c18b4209892a08261618209815a082611b82098bda082654b820997d208265b18209905608265ea82098f660826104821588b608565ec821584220856267821580de08561cd821597ce08565f582158e66) (ReplayFast.packedGroup 6 0x9de57182778ebe09de13b8283831a1a8213bcbd904ef2f9c13bc45d04ef2fa413bc5db04ef174c13bc04904ef0c7c13bc0d504ef20441c1417f97e605fe5f8817f95c605fe5ec817f842205fe3dc817f82fe09de3a38277838a09de1af827790962f4a0e9ca8b03a72a6c0e9cbd903a7002c0e9c5c303a72fc40e9cae103a72b7c0e9cae303a72dd40e9c21103a7074c13bcbf304ef16b413bc82904ef136413bc4cf04ef127c13bc45b04ef113c13bc68b04ef13fc13bc28304ef1d5c13bc27707370e6c1dfc2ad077f2f7c1dfc3bf079b2f741e6c2dd079b17e41e6c21b079b066c1e6c281079b096c1e6c049079b02941e6cbd5079b222c1e6c68d0d450efe5f883bf95f61d721cdcae107372b8c1cdcbd9073714bc1cdc25f073701fc1cdc19b073701243e94277858609de297827786ca2f520e9ca8b03a72a6c0e9cbd903a7002c0e9c5c303a72fc40e9cae103a72b8c0e9cb7503a709dc0e9c2c303a72f540e9c39703a72f4c0e9c5f103a50e5e09f84d284ef2a2c13bca9b04ef2f6413bc00b04ef170c13bcbf104ef2b8413bcadf04ef2b8c13bcb7504ef2d7413bc21104ef09dc1cbc35f02fd00ce4ee803395ea00ce30f8033974a00ce28c8033893e00ce2ca80338b2200ce449803380662f721afcbd906bf04fc1afc2ad06bf1c341afc83906bf2f741afc0a506bf0d541afc69b05e3116c178c049032109de5ba827797a609de3a3827793ba212a10ac519006717e4019c21b06d5002e54b800b97d2002e1cd800b801600ce2d6803397e600ce019821596ea15c2019c033042b2f7410ac00b042b16dc10acbeb042b2fc410acbbd042b16b410acbf3042b2bdc37c400b9516002e54b800b97d2002e1ca800b97ce002e5f5800b8dfe002e54d800b97b2002e108800b89ae002e371800b978e002e5de800b96de002e5d5800b97e6002e24f800b9052002e5f8800b96b2002e541800b9526002e019800b97ba002e1cd800b8dc2002e27f800b8092002e0cc800b8e8a002e3ba800b8b1e002e29c800b89ca002e28c800b80fe002e0058215858608563a7821597aa085610a827786ca098210acbd5042b0b6410acbdf042b1d2410acbdd042b159410ac8d3042b1a6c10ac66d087101ee421807b842a2f4a005cbd900172a2c005c21100172a6c005c6ff0017135c005ca9700172fa4005cbeb00171b8c005cbab00172fcc005c49f00172ef4005cbf1001720a4005c4ff00170664005ca9300173e54005c03300172f74005ceb700172a0c005c73b00172f1c005cb6f00172dc4005d06300174164005c3cd0017193c005c3c9001712cc005c39500171dd4005c58f001714e4005c4e500171c3c005ce3100171464005c08100170b64005cbdf00172104005c59300173fdc005c399001712c4005c6e100170034005c2e300170d7c005cedf00173c64005cdcd00174014005cf6700170e6c005cfb500173864005cbd700171aec005cbd500170874005c8a500170064005ce2900173834005ce2500173914005ce3f00170ea4005ce950017368c005c4c300170ee4005c3c5001722ac005ce0900173884005ce3b00170e94005ce9100173ac4005c64900170ebc005c3ab00170efc005c3b700170af4005c00b00f71f1c03dc63900f735e403dcbd300f70e5c03dc84300f709dc03dc07b05e33d24178c3a305e31c0c178ce8d05e33ab4178cea905e3155c178c54705e30eb4178c2db05e30a7c178c29d05e33d1c178cf4505e11dd65ec877585820f7a04fc09f04890a5e80482968dc72a6c371ca8b0dc71bfc371cbd90dc70844371c4d70dc700cc371cbdd0dc72a5c371cbe90dc70e54371cbe70dc70e6c371ca830dc71b8c3bacbf10eeb1ffc3bac8030eeb177c3bac7750fab0a0c3eac8e90fab2f5c3eac30d0fab2f643eac2110fab1cf43eac7a70fab2d8c3eac0490fab1f54476c0fb0dc123a65f588e9938a1cf2401cb750e791ffe54b87ff97d21ffe1cd87ff8ffe200e5ba873c8fff1b8c3ffcbf10fff00cc3ffcbdd0fff1ffc401c2d910072fcc401caf70df11ffe54187ff952e1ffe5f487ff872a1ffe5f387ff80661ffe5ee87ff8dc61ffe5f887ff8bbe1ffe3ba87ff948a1ffe3a487ff87361ffe54987ff97be1ffe23a87ff8ffe200e3ac880396c61cf239dce010e771d146ff473397e61cce59c88028dc72a5c371cbe90dc70e6c371c3950dc72f9c371cbd90dc70844371cbd50dc71bac3d34033952e00ce5f4803397d600ce1cd80338dc600ce5eb8033938a00ce019873c8aff15fc399c4e9170500ce545803397d600ce54d80338dfe00ce5ec8033842200ce01987338b6e1cce5de873397561cce5f9873a8dc700cc371c5b70dc72f64371cbeb0dc70844371c7330dc72f1c371cbab0dc71b8c18647a78d361e9e3d384f68e672a6c399ca8b0e671bfc399cbd90e670844399c0330e6716dc399c4d70e672a5c399cbe90e672fac399c3950e672f9c399c39b0e671cf4399c4170e672f54399c6eb0e671cd439948098cfa1a8a39dc4d70e772f6439dc4fd0e7720a439dc49f0e7714e439dc4ff0e771394385473397b21cce10887328dd72f64375c0490dd717c4375c6eb0e551cd634d873582f213da399c9bd0e672f64399c4c50e6710d4399c1d90e672fcc399c4f70e67127c399c0490dc100ce5ec80338dfe00ce5458033952e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b8e2de86e3821e0782033c06703cd085e26782178dfa085a34ac7230d2b15b434ac6931709085e10b8be08a3b1c8c28e457b899e15ee391857b8af61a5624886958fda2df228ec6930a3b1a5428ec64f0a3b147425b46c997c21b2643c87668d3f116c34fca57115d1a5621086958d261a565c6864e8d1b2f64346c2030d1b04dc0c84215842a1252327cbf30c9f0b941ad463997c218e644387668c4b2fa4312c9c11019182e3e88bf08bb713145be45d3840e174e10883e489e73a0c279c2251d090ca60a0832989e60ca619484288b2f2fcc2cbc35b0b2f31ac2cb45958b2a133a20dc35f0837106c3aa45c9840e172637e859598d613522c9cc07005903d607a8bd68b23132c301457d8dfa13a622d84e98d2e177a26ccae309b32b841e244d381fa134e22788b48967127c25944c38282130e09684c38a32130e34584b388fa1362250cbdd09431d14213444b8d261a021c2cbdd070b18ac3a8404597a601161c28045804a01160138045808a112e00d8bf480830144020443f88fa10fe244843f89fe10fe128843f84360f1221bca97086f26d45c0417b82f61b221ecc45b07b31a5c3ae4301816a0c021ebc49f0dc101b61ec806d80da0f5e7dc83d78d2a0f5e1eb84378bda3e0a213cbdd084f21e4213c62b0ea903d607a8427985616e2205caf5096d0f3661f87c4878b097c1e2cc2704b50f063bf8bdc877f2f7c1dfcb390eb10e9e3128bd687372f4c1cdc13f073701cc1cdc04707370c741cdc0a100490e2e32f869a8707124421342e78e460b9a1afc75306bf076c3aa430397aa0c0e33183038d420c0e0b8869a852f274419a4283938a2e0213bc203061509a608f8269823a0fb20b5c16b17ad08b65d6882481af14c406bc0d70a710856545820883a713a40e9cae10a7106365f5818d938a1d1a0c1c9c517ad05ae4e286d882c70f144554153887e15f20a3c44b028f13940a1403380662f7a0a1c32d02a504f6225813d89ca14e2094c32f17a5026e719809b8f1a38c2036cfbb00db0f04036c69f052d0196331824c80672074134400b9516002e54d800b97b2002e00580338b8600ce5f88033806601965de8bea806701b4019c14700672fac019c5ad00672fcc019c5b500670194019c0330137044c04dca8b0137271404dcbd7041100ce5458033828e00ce2d6803397e600ce54d803397b200ce00580338b8600ce5f8803380ca00ce57b803397d600ce5ea803380da00ce2da8033842200ce5498033952e00ce181803385f600ce089803396c600ce0948033827a00ce26a8033913600ce4e2803397ae00ce0848033905600ce5f8803397b200ce10880338066026a09eca8b027b2a6c09ecbd9027b002c09ec5c3027b01b409ec45b0bbd04a65458129828e04a65f5812980da04a62da81298b5a04a65f98129953604a65ec8129801604a62e1812997e204a65ea812980ca04a60898129938a04a65eb8129821204a657a8129898a04a65b18129905604a657b812997ba04a65418129952604a6579812984d204a61088129952e04a64058129843204a65ef812988ea04a63b28129894604a60a1816a82271f945c140659516019654d806597b2019600580658b86019603684b6806726c4019c82b00672f74019cbd500672f64019cbe90067044c019c13f00670504019c12d00672f4c019c33d00671284019c03300cb1314032c68700cb04a4032c09100cb060c032c16300cb102c032412997aa04a63ce812990120a02089cbd902270664089c25f02270984089c0d902270df4089c379022704d4089c1130bf1026e5ee809b97b2026e5f4809b8252026e0cc809b84be026e130809b82b2026e050809b8196026e06c809b8552026e1bc809b886e026e18d809a82530504094c12d025304f4094c2a7025304a40c6c785045904f6096813d828204f609e818d886e216a0bfcbdd02ff127c10a41479516051e5ec81478422051e00581479536051e267814788b6051e03681478b86177a036cbeb00db2a2c036ca9b00db2f64036c00b00db170c036cbf100db2b84036cadf00db2b8c036cb7500db2d74036c21100db2a5c036cbe900db074c036cbe700db01b40a3c75f028f01bc0a3cc6b028f05fc0a3c209028f0b0c0a3c147031b1b040c6c52f031b097c0c6c11d031b036c0c6c0d9031b01fc3fa41479516051e54d814797b2051e1088147952e051e5f4814783a6051e5f3814780de051e036814798d6051e5f981478016051e2e1814797e2051e570814796ba051e5ba814795be051e57181478ebe051e549814782fe051e10481478e8e051e4f3814793c6051e39e81478f72051e1618147872e051e17d814788ba051e0a3818d868e063606d818d81b206361be818d8816063602487d2828f2f640a3c12d028f051c0c6cbd5031b2f4c0c6c655031b2fa40c6cbe7031b01b40c6cae3031b1d7c0c6c06f031b31ac0c6cbf3031b0cf40c6c45d031b09dc0c6c077031b1eac0c6c60f031b18640c6c939031b24ec0c6c3a7031b0634141c28306bf17541afc04906bf1e741afc5e706bf1b841afc40b06bf10dc1afcbf706bf04a41afc37d06bf033c1afc2a306bf225c1afc3fb06bf1194305428397ce0a0e5f48283863e0e2a0c6cbd5031b19540c6c5c9031b0634351427797aa09de5e982778caa09de001827797d209de5ec827797ce) (ReplayFast.packedGroup 6 0x1ada0d7c02f035f3024013417997b205e62e9817989c205e65f8817984a605e60bc81af809a2f9a0bccbd902f313840bccbf102f314ac0bcc25302f306440bcc179035f311c0d7c255035f2f540d7c5f3035f0ecc0d7c2eb035f13dc0d7cbd3035f22dc0d7c75f035f1dfc5f4417989e205e6270817997e205e625b8179884205e6295817982f206be5ee81af849206be12981af89de06be3d281af8f2a06be13e81af97b206be0c881af97aa06be17581af8be606be33681af815613da0bcc56d02f313840bccbf102f3311c0bcc24902f3094c0bcc4ed02f313c40bcc4cd02f32f9c0bcc4b702f310840bccaf702f32fcc0bcc5a502f305e40d7c879035f0b940d7c64f035f20fc0d7cbdf035f0a9c0d7c5dd035f21c40d7c681035f1e3c0d7c08d035f06bc109c057042712bc109cbf10427177c109c52b0427144c109c19904272f64109c21308372fd420dc03f08372f4c20dcbd5083717dc20dc6670c8d0be61e182f9891e19120bcc8ef02f313840bccbf102f313c40bcc4cd02f32f9c0bcc4b702f32bdc0bccbf302f316940bccafb02f305e417ccc4705f3094c17cc4ed05f32f5417cc5df05f314ac17cca4f05f323a417ccbd905f30be420dc1910837066420dc271083710b420dc2f90837169420dc7670837202c20dc2d9083718ec20dcbdf08371fbc20dc2eb0837219c20dc66d083707bc20d48f183fe1da2477c4cd11df2f9c477c4e111df13c42dd47558a762f4a266c4e1099b2fc4266c4cd0eab094c3aac2490eab311c3aac56d0eab05e43aac75511df23bc478c2f9009923be15388ef90f223be2da88e88eab094c3aac4ed0eab1d54477c78f11df23bc478c2070d8123be26688ef82f223be62388ef917223be3a488ef910e23be5f988ef8b4e23be10583168eab13343aac56d0eab13843aac2530eab13c43aac75511df23c4477c8b911dd23c610386c091df2fc4477c74911df221c477cbf311df169c477c8710df11d5626687558ada1d56270875584a61d5627687558eaa23be45c88ef840e23be5f8804c9143123c35647558e921d56443875590f21d565f9875597be1d562d3875584d21042266c4e1099b2fc4266c253099b0f94266c207009905e6270817997e205e612981798f2a05e60bc84cd97ce01365ec804d8a5601320bcc4e102f32fc40bcc79502f3094c0bcc179099b0664295417997b205e6270817997e205e63ca81798f4a05e62b68179988e05e6124817984a605e6276817989e205e62ef81798a5605e625b8179914205e65278179899a05e60c88179884205e6438817995fa05e621681798d0205e63c7817982b205e615381798fde05e643c81798eaa05e6175817982f223be5f588ef870e207646e85748f2b081c3ca47a591561e9640e87a491db2f64476c5f90d810136026819091d322e4474c76711d3081c18b48e1896e2386210878691432fc4450caf711432ecc25b42e985d2228617288a197ba22864508bf28f0f2f743c3c78704f9234e5ef88d397e6234e2a188d38b4a234e3f186808c7716d431dc63b11a7082c469c48f11a71e3c26b40a997b202a602380a890f721ec5ec481d85fa20765d9881d8ed62076455881d97be2076450881d85d22f72216c81d02d90be617c842d840e10b62168370916f19845ea48ab85fa1d9a452cbf3114b1314452caf5114b277430f489b80ee226e03c889b916e1b6243dc4ff0e1521ce5e3887393822e023d0c66d0f4117ce2f988738c0221ce5e98861808e2f9a3ffc2010ffd217e622825a884718a436c43dd88460f7242dc0790b4506ce32a839a824f2fa4093c127036705bc0d9427784ee2f8242bc8b510af146442bcc5709ad213610585a290971b1c12648459372222a420cbeb10832f0c420484397aa210e31586a090832fac420c9c50c21207600487448c2318445f547538bf21d4e0b68752901b0f94406c2070e5503ae03b80ea90172fac405c73d1017237430a4809978e0f92401c39b17d1148e21085238a46200e45f880389fa200e0cc87ff90c22f723fac2070feb080c1f240eb93a203ae07586d88fcb10440f547d785521f5e0aa85dc8fab1b5c35047d18b522fca38bc71717bd1f1631587c591c22f723d8c9b10f632cdc5c0420197be080610087b1967e219a366cbdf0d9b2d0c366471796721c5e43f85168a972f642a5c5f10a9717cc2a5cbe70153118c0c8409f8152027a2a0c5410a97152c38b47ab979a2faa25dc2c50977084425d467189362fa222fcbd508bf1a24350439f924e0e7e1cf845e8cb3249c32cc5ad0cb3082c32cc39f0cb3146432cc4d10cb31ab432cc44110990876439873c8033006471440c1843a2292034c6590ce101860308068816b02d40604785910e1f5a332c66517b11dfe0bc87b08b931f7c2e4413d827a2fc20a9c5a902a5102e2058bf08cb70b1432d42b9858a0ae21c5c38b17a91dd639188568ebf21ec5eb475785a2217a3a8c84517e111e63a48478828f12240a3452b95c614aa389c8f117c10c361868be08d831b045ec40f381e62f5a0a6c14d0e2519ce339875195ce141a1cec925073b2f9c1cec45707391cee5448b7c8e1f21fc327435f97ba0d7e43c835f8fde0d7a256c9d909591c0e31186d88dff04e45e9466b80f619ae3358be8899b2fc4266c4b7099b2bdc26646fd96862e222bdc8af0af5)) (q (ReplayFast.packedGroup 6 0x21e33680878cce021e41b80879382021e04387078f921c1e5f98707866a1c1e1ee8706921b2f64486c84d0a751c1e22b870797a61c1e105870789a21c1e099853a810f1a44043cbeb010f13ac043cbe7010f115c043c657010f19b4043c667010f2f4c043c837010f2704043c0a5010f0f94043c767010f081c043c369010f1f24043cbf3010f2434043cb81010f1a4c043c335010f0f74043c4d1010f133c043c4a7010f048c043c207010f115c043cbd3010f01c4043c133010f122c043c251010f06bc043c085010f021c383c2a70e0f1b2438341af835e2f4a486c237121b2a5c486c4d7121b04cc484c07103c120de5f58837906e24265de8909978e241e5f889078b6e2f8241bc837120f2fac483c9c1120f2fc4483cae1120f073c483c4b7120f0ef43a348378b5220de5f987c88e9f053c0f043d38ca20f4e3a783d385ba0f4e5ee83d383ee0f4a328c74f09e70b74279cbdd09e70934279c62b106d0f4e0fa856482c737340b142ff9b9a0bfa03dc07b0ca1005e00b83d389e60f4a481c4f31d19240603d8f448033006472248ff89e63a4246ac4f31d2921de03d8f4690eb01ec7a440c181823832348cbeb0d232f0c348484d825e21360a2825086470f44191482d91aa20b205fcd8b017f02fc42643bd83ea21d2191c32307791a465f58691924e1a464e083348463081c118c691046304140c840f789ba03de26f80f78c0603de12280f78bba03de15180f7846203da1c2c42107091d363a68bea80bf11d443b405d80ba017e02f82a68e9b2ed43a648fd87fa17a247dc69311f72e14464c23711932a2c1a0434d97d60d365e9834d886a0d363e4834d882e0d365f4834d869a23261f488c9863a23261e888c891f3116447cc21111f316dc26b43df97c20f7e2db83de91ef13f41b5415f8722057e1cc815e91eb0da437740df81be0daa479c30909291c762d4885680db1c7403648f1859a23c609b885a91df05fc1f6466b97d619ae5ea866b938a19ae212866b908619ae32987b880db3e2403643ab97be0eae111832797be0c9e05985dc83572a2c0d5cbc30505005e00c80178756005e0d5801797be005e00b83278136392a0d5c019035706ac1d540198182006600c8e1880f719ac03dcbe700f701ec193c32717d10eae72183aa91d30644474c49d08a509e605582788bdf17bc5f048db80920642060cdcd018118be5ea862f8c5613da193c62f064f0c9c5e948c9805a23260278244913b08dc30a433790560cde4e0833690eb075c126484d8d8a2f7a3f4cb430fd32cdc3f445f3814a17ca40bc5f1071504a646481288aeb08642ba480b88f6202e24382508f430b04318442397ae108e4e784228e7f273439fcaeb16f91c767da871d87ba3eca2bac2b50c6111ae11b8b7c84c711ac2ba400984c6002600482608c771c8c31dc4e116f918061ee85c28be7198412b459f97e6167e449859e82630b04098c3dd0263082c098c491026304c4426458d8c4619c2278c92d17cd084e5eb82138db2084e109858c839f2e0c0e7cc931709046636c8119839e22ca082c119020b0784082c1050b7911be229846f89ba10a220ecbd5083b17cc3d343f58c022f52188c87f0ba109565f08255975a1daa129c31117c1089e5e38b7c83f71f7c45c417997aa05e62f987a6809b002c1a4402997ae00a64e18422801305e4004cbe100131384004cbf10013311c004c253001313b4004c4f100132fac004c80b001316d4004c00900531334014cbbd0053116c014c04d005307ec17c4009902e00260bc800997c200264058009988e0026278800989c20026129800997e200265ec80098b6a002618980098e9200265ea800997d6002631d800984aa0026276800991de0026237800997e6002616e800997ba00261fa8009844e002647480098fee00263368009905e00261758009883a002638e8009832200260cd8009801200a608c802984a200a6040802980521cfe5f4873f93761e82113cbdd044f2fc4113cafb044f1cfc113c2270c0d11be477846f902e11be0bc846f97c211be405846f988e11be278846f89c211be129846f97e211be5ec846f8b6a11be189846f8e9211be5ea846f97d611be31d846f97be11be2378875976221d62058875886221d65798875832221d623a88758be621d617588758ed221d627b88758e6a21d63368875913a21d240bc80b102f311c40bc179102f13c440bc4e1102f094c40bcbe1102f2fc440bcbd9102f16d440bc313102f2fac40bc63b102f2f7c40bc81711b71fbc46dc2eb11b72f7446dc8db032123be40588ef89e223be27088ef84a623be5f888ef91de23c65f888f18bbe23c602688f1949e2f9a477cbbd17d51fde16e87f78fee2f72474cbdf11d311d4474c8f110cd18ee5f0863b8bee18ee2d3863b8c762fca2fbcbe10bef2fc42fbc26d0bef0c4c2fbcbdd0bef0b642fbc5f717e5202e0bc880b84162f823e5c4150f97150c28b47a580ee1e9631086cf8d9e09ea3d0cbd50f43210c3d0c7cb0f431e843d2cbd30eff14ec5f343e397d60f8e1f18647924e1cf231dcbe10c7716d431dcbf10c7709b431dcbeb0c772f742fbcbb10c15144e5f5851397621f22266cbf1099b2ef42ef441b80ee106e314855a82f313840bccbf102f305e420dcbcd17d50ece24f85f884932fcc124c103049314fc34042139396) (ReplayFast.packedGroup 6 0x209e16588278b6a209e189882785c2209e5f988278a86209e33688278cae209e41384e0819b1a44066c00f019b160c066c2cb019b16d4066c2e1019b2fcc066c473019b1604066cbdf019b150c066c651019b0a8c066c05d019b0334487c1a1121f123c0f6465197e61946328890f921e1612239c58108e7003c239c58308e70b2c23949178a0a245e1e78532845708ac122490f89ba157a2c0c5830b03082c2c0465197e61946243865188f61942399cbf30e672eac399477b921e2faa2c0c66d0b03195c2c0c5810ef72fcc3bd45818b02245e4158917801e245e34889178b06245e2da89178cda245e32b89179232245e5f3891788ae245e48b891b899e246e1ee891b8b6a246e18683d292332fac48cc92512330f4c1864917891e003a151c2a3122f020c2ee45818b06160600785819056160634885818b6a160617085818b02245e5f58917978e18522c0c581001d243e5dc87c8904f2fac413c4fd104f1704413c539104f12b4413cbcd0b891ffe5f587ff97721f223bdcbeb0ef72eac3e440f797be03de5f980f78a8603de1ad80f78b3603de27c80f68e8b12b4444445197d611460238451809211465f38451924a1e9a07bc4fb01ed0cc65ec833189ae0cc62ae83318662114622880808bb301c42ec466597b21996345866580ba199630281968bfb2f742fec77b049902fe6c480bf921e02fe05f88268663135c198cbd906631574198c4cf06630f74198c4fd06630204198c19106631374198c429066314e4198c04906630cc42fecb230485160e5f085838cda160e32b85838b0617f65f985fd975a17f65f585fd93821ee22c1cbe10b07160c2fec45b0bfb2fac2fecbc70bfb13ac2fecbe70bfb115c1ab4583801e160e34885838b4a160e5f085838cce160e5e9858397d6160e4e08583978e160e1f28583840e160e2c185fd8cca17f624785fc8ccb2f84332cbeb0ccb2f1c332c7670ccb2704332c5a50ccb19b4332c6570ccb2a5c332c7450ccb19943ffcbf10fff2b843a7cb890e9f17143a7c3bd096d1d1620a87458d961d165c48745922a2f72332c6670ccb2f4c332cbe10ccb2fac332cbc70ccb13ac332cbe70ccb0f94332cbd90ccb011c332c2070ccb1d9c332c9c10ccb1694332c6150ccb2f64332cbe10ccb0da4332c5a50ccb121c332c47b0ccb0ecc332cbdd0ccb21e4332c6390ccb1944332c12f0ccb066c302c07d0c0b01fc153458397d6160e5e385838b0618522fec0710bfb1d3c30245d9840a17621d9c6650e1502065ec8081810e02061d984d680c32f64030cbd300c318ac030c08100c3064c030420195c208065f8820195da08065ec8201842208060e98201810e08062108201840217f618685fd8e921ffa100cbdd04032f7c100c5fd040321e4100c2010e892456570891597e2245627e81d2870b2f741c2cae1070b2fc41c2cbd9070b11641c2caed070b021c1c2c1d3070b1d141c2491384220c32488cbbd0969243e6c5890f8602362241bcbe1106f2efc1f2470f9382089a01fcbd9007f00fc5e9408197b20206385808184a202065ee80818c5602060c98081805e0206040819a8e0f2eb4383cb39039d196627e853280c301840cd46518d02194627c82508c0b18142af41af89f2168201fc03f035d0b8622c8bd8835f066c0d7c011005d064e02484f6810f2f64043c199010f301c0c9400f97d6003e043800f978e003e5f0800f858e003a00ac45917b1003e5f5800f810e003e5d5800f97e6003e5e3800f97c2003e5de800f97e2003e32b800f8cda003e41b800f9382003e007801588ae00565f38015924a00561e9801584160c32007c657001f19b4007c667001f1a44007c087001f0294007c821001f1c3c007cbe7001f2fac007cbc7001f2f4c007c837001f243c007cbab001f2fcc007cbbd001f2fc4007c9c1001f2dfc007c659001f14b4007cbe1001f082c007cbd3001f01c4007c2e1001f0b8c007c651001f0f74007c4cf001f1344007c48b001f0774007c4af001f1464007c1af001f003c00ac0150e0f1c1c185465997d619665e3865997a6196641b8659977a19665f8865997c219664878659938219665bf86598e1e19665f38659975619665f986598cb2244629686518fd2194232cc20b0cb32f4c32cc0710cb30f7432cc1e50cb3134432cc48b0cb304cc32cc659122306bc488c08503d51c3e5f5870f97561c3e5f9870f978e1c3e5f0870f977a1c3e5f8870f93821c3e492870e921f2fac487cbab121f2fcc487cbc7121f2f84487cbbd121f2fc4487c9c1121f08dc487c00b121f082c487c071121f0b1c487c1e5121f0f74387c3d30a59021e32b80878cda021e5f580879382021e043870f97e21c3e570870f839e1c3e25b870f877a1d1a043c0870e1f195c387c66d0e1f199c387c6910e1f20dc387cbeb0e1f2704387c4eb0e1f2f9c387c7c90e1f2fcc387c3350e1f0f74387c4570e1f2f84387cbd30e1f082c387c4d10e1f133c387c1230e1f129c486470782162fd2043c0870e0f0b1c383c0870e0f1a44383cbeb0e0f195c383c66d0e0f20dc383c9c10e0f0f94383c7670e0f081c383c7070e1f2e04387c6930e1f1c3c487c2bb17bd1c3e5f5870f917e1c3e387890f895a1d1a383cbeb0e0f13ac383cbe70e0f115c383c9c10e0f08dc30a40878d22021e5f5808789d6021e5f380878cae))) (q (q (ReplayFast.packedGroup 6 0x2061e8835280a71164029cbeb00a72f1c029c82b00a7033c029cbf30f7100be003802f97d200be057802f8cce00be5e9802f805e014e5ec80538936014e16985d8805f0204017c0af005f2fac017c15b005f2f64017c0a5005f199c017c007005f2fa4017cbeb005f09a4017cbf3005f2f4c017c3fd005f15cc017c48d005f0954017cbe7005f2f84017c2e1005f16c4017c073005f1984017c207005f085c017c2d3005f2074017c4d7005f0e44017c399005f1d7c017c8fd005f1574017c053005f00fc017c01b005f02ec017c0b7005f00bc155c64b05572d6c0bc426997c209a65dc8638807f00fc5e94081800e020605780818cce020633680818cae020212ac4e317d102065f4808197a602065ee808197b20206102808197b202065f0808197d6020612a80818b6202062b9808188b202062468081899e0206040826997e609a65dc8269886a04d2040cbd901031164040c4fd01030204134c4dd0a710956169825582721bd2057c0af04ab081c12ac15b17d508ae6b1822b815635920adc80917c102be057815b97c2056e333815b97a6056e003815b97d2056e039815b8cae056e052815b82b608ae5e2822b97d608ae5ec822b827208ae367822b97ce08ae496822b882e08ae1c3822b82f208ae0ea822b832208ae012822b88b620ca0aec48502bb1264385415b97d2055e248815797c2055e5e9815797b2055e09c815788b2055e5f58157978e055e12a81578322055e5f9815782f2055e1ee8594815f2f84057c667015f2f4c057c007015f2fa4057c073015f1984057c66d015f195c057c0a5015f2f7c057cbeb015f2f1c057c3e5015f081c057c0af02af0aec0abc5a3029102be5f080af97d602be5e380af87ca02be10380af97a602be5f480af80e602be3ef80af8d2e02be0578157886a055e31c815797ba055e09a815781ea055e41587b8826b0f7420b40f597d203d607a813586fa04d626a813586f204d609a8157865a0eca097c697025f1f7c097cbeb025f2f1c097c217025f0f7420b40f588fa03d624483b2815f2f84057cbdf015f2fac057cbc7015f0f94057c207015f1f7c057c697015f2f64057c0f5015f2f4c057cbf3015f033c057c12f015f17a4057c0af02af02dc071403f896200fe2ae803f807e2fd2071c7df01c716a4071cbd901c71a5c071c20701c7021c071c0e302672f64099c47d0267315c099c489026722d4099c4d10267016c099c1570267056c099c4af113d04be15d8bde81c7085c071c4d701c70f74071c55d01c705e439540cf8b52033e5f580cf978e033e41580cf81c6033e067812f8c2a04be11b812f88fa04be62b812f891204be5c0812f8d1604be34982a281eb2fac07acbc701eb2f4c07ac07301eb03d4097c82b025f04bc099cbf30f7104be415812f97d604be5e3812f97a604be039812f8b5204be066812f97ba04be30a812f846e04be23e812f98ae04be244812f86ee04be5c0812f8d1604be0978133804a04ce02481338e8e04ce0fa862e819b16a4066cbeb019b2f1c066c915019b2274113400f97be003e11582a4800f195c003c66d000f001c007c00f019b160c066c667019b2f4c066c0cd0267172c5ec40cd952e03365f880cd97d603364e080cd95c203365de874e800f160c003c20b000d00565dc8804800f2fac003c66d000f195c003c007002b2eac3e4400797e6001e2c18007800e005600780158d22005633680158cae005600a80cd819a04ce22c8bd8819b161c066c58b019b2fac066c5b5019b1344066c563019b0f74066c539019b0f4c066c9af0fed005600a80cd8b06033600380cd8b02033600780cd8d22033616580cd8cda033632b80cd89c2033616c80cd97be03365f580cd8b6a03362c280cd846e03364e080cd87a603361ee80cd89a203362c780cd8a7203360e980cd8fee03365de86fc800f001c066c00f019b160c066c5b5019b0b2c066c66d019b195c066c3130ffd001e00780078d22001e2c180078b6a001e16580078cce001e5e980078626001e00380cd97e603365f580cd8b6a03362e380cd8266033645080cd978e03362758be6800f003c003c583000f0b2c003c691000f16d4003c313000f0334003c331000f2f74003c879000f1fbc003c2ab000f0b84003cbf3000f1604003c667000f2f4c003c661000f19b4003c0a5000f2f64003c087000f0574003c53f000f1c44003c7cb000f1e2c003c00704d31b14134c47101dd001e21380078942001e003816c82bb199c0aecbd302bb021c0aecbd902bb16d40aec31302bb2f740aec87902bb1fbc0aecbeb02bb19b40aec65702bb19440aec26902bb03f40aec10302bb05741afc75306bf24341afc35f071310841c4cbe707130e24228c7450b2d0cc63488331801e0cc62c1833185960cc62da833185c20cc62c083318cce0cc65e9833197e60cc65ec8331810e0cc60b2833182b20cc640583318ca20cc626b83318662114629f84518aba114622888e885570334155c6910557003c155c58305570b2c155c5b505570c4c155c2e105572fcc155c4730557042c155c10905571604155c66705572f4c155c54305571944155c82705572f74155c7ef055721e4155c103055703f4155cbf305572f64155c087055701f4155c07f05571d4c155c2ab121f1084487c0b7121f0fb4487c4af02d1209e00788278b06) (ReplayFast.packedGroup 6 0x33e5e980cf97d2033e03980cf906e033e10380cf819e03d62d480f597d603d65f980f58c7203d63dc80f5886a03d65ee80f59056039e09a80f4819f2f84067cbbf019f1d9c067c837019f081c067c459019f2b84067cbd3019f2fa4067c073019f2fac067c0b3019f20ac067c9b1019f0314067c4cf019f22bc067c8bb019f03d4067c47d019f2e14067cbdd019f1a4c067c879019f18e4067c62b019f2fcc067c1930cc903365ec80cd801e033606680cf9776033e57080cf8cce033e5e980cf800e033e5f480cf80e6033e32b80cf814a033e09c80cf8d9e033e5f380cf94ae033e59980cf8fe62faa066c2c7019b003c066cbe1019b2efc066c667019b001c066cbe9019b0f94066c207019b0aec066cbdf02ad03165f580c587ca031610380c588b203165e980c587ba031609a80c598ae031621a80c589ae03160bc80c597e603162ae880c816711ac30a40af936202be59b8b86805f080c186400f801e00be0178053800e014e5f480538cce014e5e98053858e014e2488053910a2f62007cbd9001f0294007c667001f195c007c66d001f1984007c007001f00bc007c00f00a72f4c029cbe900a70b2c029c3fd00a717a4029c053015f16cc057c609015f0314057c459015f0334057c0b3015f033c057c56d015f02bc073c79307bd033e33380cf800e033e5f480cf805e033e00780cf814a033e33080cf97a6033e16580cf87fa033e2f480cf8cae033e33680cf80a6033e06280cf8b66033e30480cf88b2033e06680cf8166033e5f980cf8a72033e27e80cf97ba033e3c983de819b0294066cbd3019b2fa4066c073019b0b2c066c3fd019b16e404040b397be02ce05e80b38b6602ce16580b397e602ce05980cd89be033607b80cd8c06033605188488167150c059c0bd016702cc066c5b3019b0b2c066c3fd019b2f4c066c073019b0294066c585019b14e4066c0d7019b1aac066c481019b13e4066c603019b2f9c066c84d019b0cac066c813019b0094066c04909ed02be5f980af97ba02be27e80af8cb202be2e080af813202ba062c053018b2f0c5f5405397d6014e5f4805397a6014e246805380a602ee5ec80bb8f0602ee10880bb88b202ee30080bb91f202ee09a80bb82f202ee21a80bb832202ee2ae8bf280a72fac029c2cb0a59003e017800f8b6e003e5ec800f805e003e062800f985e003e029800f9516003e05d800f801e033633380cd97a6033600380cd97d2033633080cd814a033630480cd819a033e2f480cf819e039e3c983de819f2f7c067c0bd019f02cc067cbeb019f1164067c667019f2f4c067c007019f2fa4067c073019f19b4067c657019f0294067c0cf01cf1c8c073c0d701cf1aac073c24501cf2f9c073c32b01cf204c073c19301cf04e401240cf97a6033e5be80cf9362033e26280cf8c56033e0c980cf8522033e12280cf8656033e09c8024819b2fac066c667019b2f4c066c007019b2fa4066c073019b0294066c82b019b0cd4066c92d019b2f9c066c1390d9d03165ec80c5805e031610180c5858e0c5a029cbd900a700bc029c0c500a72fac029c10b00a70424029cc2f00a702ec029c00f00a7001c029cbe900a7199c029cbd300a71984029c66d00a7195c029c0a500a70844029c45900a70f7c029c053019b17a4066c0cd019f2fcc067c435019f1ee4067c135019f26c4067c5c3019f22ec067c4d1019f18ac067c193019f11f402d40cd87be03365e980cd80e6033606680cf97be033e3c980cf90f2033e07180cf919a033e05c80cf8036033e05880cf849a033e31580cf8326033e01680cf85222392066cbd3019b01cc066c0b7007f116401fc211007f2f4c01fc087007f04cc01fc5c3007f23e401fc391007d014e22c8053800e014e5f480538cce014e5e980538cda014e32b80539056014e30a80538f72014e11b805397e6014e5be80539702014e02980cd819a033e40a80cf9686033e59f8384818b2f64062c02f018b0844062c317058502ee05d80c597562faa05dc02f017702ec062cc2f018b2fac062cbc70a4d02ee5f980bb805e02ee5f580bb978e02ee163830e801f003c5ec40af89960102007c02f001f16dc007408197d6020621a808197a602065f4808180e602066178081882e02062f4808187ba0206496808188b20202007c00f015f244c017408197ce020618e8081808e02061c0808181ce0d32007c02f001f199c007c007001f2fa4007c661001f19b4007c657001f0294007c0af001f16dc007cbeb001f2f1c007cbdd001f2f4c007c073001f0204007c7df001f2a2c007c1fb001f1164007c00f0177005405dc8bf0177074c05dc539017714cc05dcb850177147405dc13f017712b405dc6cf017713c420b404181ca01060208244801f2a2c007cbdf001f0ac4007408197d602065ee80818b86020622c8081826a020621a8081895a02065f98081801602062e0808189fa020634a8538801f2fac007cbc7001f1164007c073001f2f7c007c00f010317a4040c0bb010310d4040c7b101030934040c2910103180c040c41701030f74040c92d01032f9c040c047010102ee5f980bb89fa02ee48a80bb8cb202ee04c80bb91f61642007c82b001f0fcc007c3f9001f0314007cb81001f1c8c007c693001f035c00740998a72026604c8532815f001c057c49117d102065f380818656)) (q (ReplayFast.packedGroup 6 0x2faa00dc00700372fa400dc0a50037199c00dc657003719b400dc6610037003c00dc01b006f2fcc01bcbf1006f2f8401bcbb3006f00dc01cc3fd00732f4c01cc0730073123401cc039007f17a401fc76b007f2f7c01fcbeb007f1ee401fc435007f04d401fc5d7007f180c01fc291098900e60078039803600e65f980398cae00e6336803985a600de5f8803797c200de5d9803795c200de2058037849a00de59b8037970600de4d88bea8037029400dc00700372fa400dc66700372f4c00dc0730037006c01bc00f006f2fc401bcae1006f00dc01cc5bb00732f6401ccbe7007304e43674037801e00de5f8803795c200de00d8037800e00de5f4803787ca00de10380378cae00de1b08037896e00de22d8037886600de1ee80378922165200dcbe10037003c00dcbbf17e1003e333800f8cae003e336800f8cc2003e003800f806e003e01c800f8036003e029800f801e00fe5f9803f97b200fe052803f97d200fe01f804f8f72013e4158080807f2fac01fcbd3007f01cc01fc0a5007f16e401fc0f3007f20ac01fc74d007f24b401fc459007f2f9c01fc31d007f011c01fc02d007f0fa401fc04f1021003e01b800f801e00fe16e803f97ba00fe16c803f97be00fe052803f8cc200fe003803f97d200fe333803f97a600fe029803f97d600fe00d803f807200fe3a4803f8cda00fe32b803f807e01861fe806191fa0186466806189e601863a38061882e01865b38061925a01862b2806197ce018619180b4807f00dc01fc5ab007f029401fc661007f001c01fcbe9007f199c01fcbd3007f01cc01fc053007f006c01fc039007f003c01fc66d007f2f6401fc061007f232401f406197b2018616e806197ba01865f58061905601864d880618b720186315806185ee01860c980618e5604fa029c2c7006d00fe16e803f97ba00fe336803f96fa00fe5c0803f8fd200fe315803f8a8a00fe22c803f8842074a00dc6570037006c01fcbf3007f19b401fc007007f2fa401fc037007f00e401fcbeb007f10d401fc5b7007f2f6401fc459007f04d41c1401b806e006e007801b85b2006e5ef801b85ba006e5ee801b8fde006e171801b8e92006e333801b97a6006e003801b97d2006e039801b8cc2006e336801b8cae006e052801b80a6006e030801b8b72006e2f4801b8216006e206801b849a006e148801b8b6e006e5e9801b80e6006e5ec801b803600fa030c00700c32fa4030c82b00c300dc030c5b700c300e4030cbd900c31164030c33500c30f741c14053858e00da01cc03900a72f0c5f54039801e00e601b80398cce00e65e98039800e00e65f4803980e600e633680398cae00e62db80398072014e16380538416014e248805383ca014e1ee805397d6014e5d580539932014e1e98bf2807300dc01cc00f0073199c01ccbd30073001c01ccbe90073198401cc66d0073195c01cc0a5007300e4029c3fd00a70b14029c48d00a717a4029c25500a72fac029cbe700a7014c030cbab17e5014e16c805397be014e16e805397ba014e3f7805397d6014e3a4805396b6014e5b98053919a014e2b280538eb2014e1e980538c5e014e35f8053925e014e49080538bd61e0201cc0370073003c01cc00b00732fac01ccbab0073326401ccbf30073021c01cc0530073042c01cc2f7007300dc01cc00f00730b6401ccbdf00730b7401ccbdd00731fbc01cc2e3007316dc01cc66700732f4c01cc00700732fa401cc073007319b401cc6570073029401ccbd9007300fc01cc459007300e4030c3d300c30804030c3dd00c32dfc030c13f00c322ec030c4b300c31344030c7e900c3129c030405380a602c62db80b184160c2a043c2c7006d014e5e38bea806f00dc029c00f00a72f84029c3690ecd00de5f08037978e2faa007c00f006f001c01bcbe9006f199c01bc657006f00dc029cbbb00a72b84029c053010f2f9c043cbd9010f2f4c043c073010f0294043c1390d9d014e5f5805394ae014e496805388662cca022cb83008b0ef43a34037819a00de00780378cce00de5e98037800e00de5f480378cda00de32b8037818a00de5f58037977a00de01b8045891a02ea01bc0cd006f149c01bcbd9006f003c01bcbbf006f029401bc667006f195c01bc66d006f198401bc007006f033401bc0c5006f16dc01bcae1006f2f4c01bcbe9006f01cc01bc053006f116401bc211006f0c5c01bc109006f042c01bcbeb006f02cc01bc82b006f131401bc5e9006f0a4401bc01b006f00dc022c76f008b2fac022c211008b1164022c5b7008b2fa4022cbd3008b00fc022cbf3008b221c022c435008b039c5ee40378b6e00de1088037862e00de084803797d600de5708037977e00de22c8037816600de2628037852200de00d803797a600de0718037801600de5f98037970a00de41280378d26021a00dcbd3003701cc00dc037003700e400dc0b90037006c022c0b1008b0914022c32b008b164c022408797a6021e22c80878422021e04380b7914e02de2db80b7862e02de5f580b7821602de08480b7977e02de03980b797be02de30280b7816e033e01f80cf97e6033e21a80cf95ea033e09780cf88ce1d82062cbe9018b03d4062c0cf018b2f64062cbe1018b1234062c5b1018b2efc062c459018b031426740cf819e2f6207ac20701eb056c5f540cf88b2033e5f080cf977e) (ReplayFast.packedGroup 6 0x2704000c1090003042c000cbe9000301e4000c0ef000307ac000c1e100031b8c000c051000300c4000c0b500031e3c000c08900030574000c40f00030484000cbf500032f74000c2350003224c000c23b000308f4000c60700030084000c0c900032c14000c0c700031314000c68700030d74000c0e5000305f4000c001003f007c013c375004d021e001808797c2021e5f8808791ae021e04380e397b2038e071812f801604be2d6812f97e604be5ea812f825e05e6001817997c205e65ec817985860b9a097cbeb025f1ec4097cbe1025f0b0c097c0a5025f2094097c60b025f2f7c097cbdd025f0864097c261025f04fc097cbd3025f102c34340f387362f9a071c00301c72f84071cbf101c7235c071c08701c70b0c071cbd901c70294071c2e701c7080c071c0e301e723c4079cbe901e7073c079cb3901e72f7c079c60b01e718cc5ee40e38006038e5f080e38b5a2fca001c00301c716c4071c17901c72fcc071c08701c70b34071cbd901c7000c071c0a501c70b9c071c12f01c703cc071cbdd01c72fac071c0e304d105e62d4800282af27040abc9270e7904ce0d687f8825f2eb43e840f797be03de41280f78f5e0efa07ac5530bf103ce5d680f3814a03ce16680f3826e03ce31980f3906a03ce17380f384c203ce5ef80f389ce03ce38380f3844a03ce30680f3967203ce5f480f38e2e03ce30980f382f603ce03c80f38da203ce41580f383a203ce0f880f3849a03ce07780f385220c0205dc2b70d1d000e16680028173209405cc00b0bdd000e5ec800385ce000e5f8800397aa000e05d800397b2000e00180b997d602e605c80f3977e03ce25a80f3896e03ce5f480f3836603ce1cd80f398de03ce33480f3808a03ce26280f383b613da001cbf100070294001cbd90007021c001c0bb0007000c079cbbf01e718cc079c2e701e72f7c079c0f301eb2fcc07acb3901eb2e1407ac8f30bdd03ce05280f397b203ce04380f385ce03ce41a80f3826e03ce5f880f3817603ce5df80f397d603ce26680f381c603ce1f280f38fea03ce29580f3896e03ce46d80f38f4e03ce39a80f389ee03ce1ee80f395a603ce0ed80f38b2a03ce26280f3846e2df205cc0030173021c05ccbd90173029405cc0b901e718cc5ef40b997e202e604380b9817602e65f380b981ea02e605280b9800602e65df80b981e602e65f980b9967202e643f80b98bde02e639380b9862202e618480b9841202e65c280b98e4602e63ba80b98d1e02e2079cbd501e702ec079cbe701e7000c079cbd901e70b9c079cbf101e72efc079cbd901e712dc079c5bb01e7174c079cc6b01e72fac079c4eb01e72fa4079c0f301ef04fc07bcbd301ef31bc07bc65501ef19a407bc04501ef131407bc1db09ed03ce5f880f3977e03ce2ef80f388b603ce5ec80f391b603ce07980f789aa03de1ee87a681eb2fc407acbd901eb2efc07ac20501eb23c407ac4eb17d103ce5ec80f3898e03ce24580f388fa190201cc03917e1003e139800e81cf0894073c60d077d038e18480e3809e038e10a8226819f2a24387400380062faa02bc1f9049900fe3068bf28007000c01fcbd9007f0b341734003859a000e5f880038176000e5df800397ba000e5ea80038c16000e5f980038b5a000e0678003840e000e2ef800388b6000e37c800395fa000e2ff800397b2000e0528003826e000e36480038ece000e5ef800386d2000e41f8003807e000e25a80038f76000e5f480038692000e2ed8003844e000e5c280038922000e03c80038006015e32a80579056015e34980578b92015e434805797a6015e07780578b2e015e09a80578732015e1c88057833e015e02b80e38806038e19587dc807f2f6401fc8f1007f2fa401fc4f7007f1c3c01fcc6f007f08dc01f40cf97e2033e5df80cf97ba033e30580cf97e6033e2d6815a819b27041f140c597d2031654b862481772fc405dc08701772f6405dc5a501772fcc05dc5b501770b4405dc7ab017702ec062c60d0ecd02ee05280bb826e098205ccbdf01732ce405ccadd10cd02de63784f6816714ac0c840b190062f9a043c00717a901b60368087905a0932040cbd901031584040cc330a2101ce24c8073890a17e2035c2cd10c901863d987e480a726c438d404f858e03b2025c0030f7100fe2ec8bd280732bdc25b403788b60d5a016c43d005b135c016cbe9005b08dc387401b81f60922007c3b9001f0eec007cda5001f1aec0114007800e003e5f4800f8cce003e5e9800f8036003e016800f97d6003e007803797e200de1fe80378cae00de2da8037891a00de570803784aa00de5f38037977a00de25b80378bbe00de219803788b6098a016c00f005b2fc4016cae1005b19b4016c657005b00dc016c02d00732fcc01cc40b0073093401ccb3700732e0c01cc9b117d500b601c802d801e00b65f8802d95c200b601b802d814a00b6003802d97d200b6333802d97a600b6039802d803600b632b802d8cda00b65f5802d896e00b61b0802d8bfe00b62d6802d886600b6022802d936200b6262802d8fee00b6205802d83b600b634e802d91ce00b65f3802d863a00b612a802d809600b611b802d891200b613d802d805a00fe5c2803f80d6112a01cc00f00732fc401ccae1007300dc01cc657007319b401cc4b7007320ac0224037801e00de5f88037977a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b45f9407b80921a8a007c5b7001f2fac007cbd9001f04dc007c723001f0b34007cbdd001f17d4007c00f00f7022403dc0a700f70f1403dc5b500f72fc403dcadf00f72b7403dc12f00f7080c03dc02300f72f7c03dcb3900f7089403dcbd900f7080c03dcbd500f704dc03dc2cd00f704bc03dc00300f7014c03dc36300f72fa403dc07900f707ac03dc1e100f7126403dc07300f70f1c03dc71f00f7148403dc19900f71d2403dc04900f7045c03dc1fb0d45008e11b8023892a006606c81e0801f003c00cc0190047008c03dc07b010f16a45f9407b84d22faa011c00f00472f54011c019004704bc011c00300472fc4011c07b00472fcc011c5a500472b7c011c3e500471eec011407b84d22faa00cc00f00330b3400cc72300330d9c00cc5b7003101b63ef826280332f5400cc12f0033000c00ccbf100330064036cbf300db169c036c00b00db2b7c011c2730d4100665e980198006005e5ea8017825e005e1aa801788b6005e19c869a801f0b34007c723001f2f64007c137001f04bc007cbdd001f17d4007cbdf001f05cc007c7b5001f003c00bcbe1002f20dc00bc371002f2fc400bc87f002f16a45f9400f8b6e003e00780178b5a2fca007d057001f2fc4007cbd9001f080c007c723001f0b34007cbdd001f0d9c007cbd3001f05cc007c709001f083c007c7c1001f1ea4007ceb9001f3a7c007c017001f04dc007c5f5001f3b7c007c3b7001f3864007c167001f0304007ce25001f0064007cbdf001f026c007ce3f001f0ea4007c8d5001f3abc007c649001f0ebc007c07b001f095c007c0a7001f18c4007c225001f35e4007cbd5001f04bc007c3cb001f1cbc007cb39001f2b7c007c0e7001f0efc007c765001f08ac007c087001f3c64007c749001f003c011c02300db0af4036c31500db058c036c87500db0374036c0d900db036c036ce0900db2fac036d00500db3694036ce2100db0bfc036ce3b00db0cfc036c3a500db0ec4036c8ff00db0e8c036ceab00db240c036c55700db3a9c036c3ad00db151c036c29f00db0b6c036c87700db0a74036cf6100db2404036c70100db3d74036cf7700db0a54036c5ad00db16d4036c46900db1a94036d06300db0d14036c7b100db2fa4036c3c900db1244036c1ed00db061c036cbe700db3d9c036c5f100db3dc4036c4a300db3e34036c8a500db01b40cfc589033d05ce5ec8173826e05ce3918173859a05ce12b817382e606e610381b997aa06e609b81b9800606e61b281b997ce06e622e81b991b61a6a0c3cbe9030f2f640c3c74b030f049c476417382e6061e5f98187830e06e641b81b98b522fc20c3c5ad17e505ce5ec8173826e05ce3918173859a05ce5ee81738bea05ce5ef8173825e05ce0b9818797c2061e43f837082e716dc0b9cbdd02e7002c0b9cbd902e7080c0b9c72302e70b340b9c36702e72f4c0b9c63102e708940b9c13702e717d40b9cbdf02e72f540b9c12f02e7000c0b9cbf102e72b7c0b9c5ad02e716d40b9c46902e70d140b9cbeb02e72fa40b9c9b102e701e40b9c49102e707b40b9c23b02e71e340b9c3cd02e70efc0b9c61902e7183c0b9c89902e7225c0b9c173030f2fdc0c3c9f9030f06e40c342c7827e02a2158cbdd056317e4158c85104a109fe5ee827f97be09fe158827f8e1a09fe347827f843209fe096827f828209fe065827f84fe0b1a169c12f05a716b4169cbf30c150b1e3eb8250819b03345f54263910e22e20c3cb39030f2b740c3c2c7030f185c0c3c8a5030f187c0c3c421030f2bcc0c3423b8bce08ee11d86a2830f1a840c3c475030f1d240c3c67d030f061c46f41cd8142073609f8262804f0904013417397a605ce5f5817385a605ce39e8173882e05ce4f1817397ee05ce2f381738d4605ce0b981cd8cf207362ea81cd839a10d2169cbeb05a7279c20b42cb88b60642163cbf3058f224c23242bf898a008215dc19105771b0415dc45508590aae09682ab8442098214ac699052b0c8414ac5ed1f1509ee5f5827b93c609ee490841684f3270439e406d8cea01b2139cbeb04e71a24139c67b04e718ac139c4c504e72e04119c1f50e8d07665ef81d997e2076656e81d995be07665f581d987ba076609a81d98e7a076611981d983b209ce21c827396be09ce23a827391c61312131c2b70c5904be2d7812f825e2fca12ac88704ab09545ee424997be092610c824984c60926391824989de09264708249812e0922131cbdf04c717d4131c6ed04c70604131c0df04910956281825582ca1e12124cbdf04930afc124c36904930914124c541054908ee3428704843f177410fc0bd11c108064d78201937609320fdc62b04f107e611283c083cb0b0c0f2c14903cb0cdc0f2c52f03cb09840f2c21903cb2f7c0f2cb391705074e2ff836a82af055c5f541d1851a100a0d6c86f0eb9067e82182d682fb052c0bec4ed04ad05e616680ec82bb053c192412f975a04be5d3890681c7052448440bf9382191a044c2cd04ad007e16688348007000c00fcbe1003f16d400f4087843e02fa013c2650d81008659c8b88803f000c00fcbe1003f16dc043400d814a0036415800d8daa00364e0800d97d2003603c800d852a03ba000cbd90003080c000c199000301fc000c19100030034000c0af00030294000cbdf00032df4000c82b00031b54000c04f0003) (ReplayFast.packedGroup 6 0x2b60568bd481670e4c0b440ad97e202b605680b3936202ce4de80b38c5602ce15b80b38d4202ce27b80b3809202ce63780b397a602ce41c80b3827e02ca056cbf1015b0adc056c2ab015b02b4079c8f101e704dc079cbe901e714bc079c60b01e72fcc079c2d701e713ac5f340ad856e02b600180ad815a03ce31c80f38ece03ce5f980f385d203ce07982f7889e0bde245861481e70aac079cbf101e71464079c0f305ef1c8c17bc83905ef2f4c17bc1f905ef110c17bc3d905ef094417bc54d10e107e626881f9887a07e63cb81f9818a2f9a056c003015b02b40fcc44f03f3122c30a40ad97e202b618780ad815a07e639e81f987ba07e615b81f9800607e63a381f9855607e60fc82f797d20bde17b831188b60c461aa83118a6a0c462618bf285ef0adc17bc00305ef002c17bc85705ef2e0417bc22705ef2fcc17bc1f505ef0d1c17bcadf112907e639e81f987ba07e615b81f9800607e63a381f985fa07e615581f989d607e654b81f9922207e643981f997ce07e61a381f995be07e634981f983ea07e622e81f9912a07e617b8680815b0adc056c003015b02b40fcc31703f3233c0fcc1f9044d0c3e5f8830f856e0c3e001830f97c20c3e136830f861a0c3e0fc85f6860308145ec40f397e203ce25b80f3970603ce3498870815f2f54057cbd9015f0814057c0af01e726c4079c9c101e726f4079c0f317d102be5ec80af815e0c065f08301840a0c065ef830186020c3e15b830f85560c3e001830f88b20c3e184830f84ae0c3e0a0830f8a320c3e17084d086131c8c184c4e50613146401643018c722fca057cbd9015f02bc180c9b106032704180c9bd06032fa4180c21101e502be5ec80af97be02be15b80af800602be10880af855602be22c80af8e7a02be30a80af87ba02be24580af89a202be28c80af97e60c0200bcbf3002f1a6c00bc4f7002f19a400bc62b002f005c057c0af06131084184caf706131c8c29c42bd88b20af621e82bd80920af62f882bd8dc20af615e8be681e718ac079c84301e713dc079cc6f01e71bac079430184220c0622c83018e8e0c0639e83018c2a0c061ee830189a20c0609183018dc20c0602483018d360c062b3830197a60c0641c8301827e0c06272877885ff2fa417fc079026107e616c81f985d207e2178cbdf05e3141417842f78c2a0bde42384d083f32fcc0fccbdd03f32bdc0fccadf03f30d1c0fcc01703f10bc628182f18c060bc63eb82f18f220aa2171cbdf05c70adc171c00305c70864171c22b05490b861ee873c8297052c170c4e50111017602e82e182220b1a16dc23705b7124416dc87317d10b5e00182d785ae0b6e23f82db89220b6e24582db97d20b6e16d82c685af0b3416bc00305af1ab416bc2d705c3052c170c44d05c3216c170c4cf05c32fa416dc9c10f2d0b5e25382d7909e104a163c519058f0b1c12842d393821cf2163c44109a10af623e856a85770aec5ec42318fbe08c214fc2cf11a501b65e7806c81fb03f4237429d976e0c4214ac2c717b108ee5dc826282af2f140ab422b922e2fc2107c91317c107ee32c8bf0805f00bc5f041e991fa2f5a0f2c04717b106e61ee83a0833f19a4249415d891605720c3c20711b505ce1b488aa82cf12ec5f0415382a62fc20b1c9cf0e7503b65ec80ed8fbe03b610380ed809203b62a580ed832203b629b80ed97a603b60388104813704dc04dc0a70137139c044404f8c561a9a007c87906e1000e04d800397ba000e001800f809e003e1348bea8007000c007c69b001f2f64007c205001f04dc007c00f01db2fcc076c5a901db2fac076c4cd01db116c076c0490321026e04d80ed8b5203b2093c137024f2f7c093c7e3024f0864093c5f5024f0a9c093c36b024f1394093c1a90e4103b65f580ed813603b65f980ed824e03b602780ed825e03b62f780ed81da2f7a093c5b1013503b65ec80ed826e03b616680ed8bea03b627280ed8a4a03b600780ed825e03b610280ed8df603b638580ed882203b623f80ed90d203b60f480ed896a2fa206ec87f06e1026e04d80dd97b2037609b80dd840e037600780dd825e037600180dd8bbe037622d80dd91b61a6a04dc12f01370f94027cbeb009f2f54027c5b7009f000c027c69b009f003c027c12f009f026c027c2d3009f2f74027c5ad009f2fcc027cbf1009f177c027c45b009f16d4027c309009f0ce4027cbd3009f0284027c1e5009f013c06ecbe701bb239c39e404397b2010e2ef8043826e010e18c804380921a6a01acbe9006b01e401acbd9006b04dc01ac2cd006b295c01ac087006b2f9c01ac31b006b126401ac379006b0dec01ac1ed006b0e3c01ac0350085021e5f4808797b2021e22d808794ae021e0cc808797ce021e0398087810e17e204dcbe1013716dc04d40d197b2034634d80d180921caa04dcbe101372f6404dc1370137003c04d40c197b2030626680c19382030607680c181e2030622d80c197d2030606880c18332030603981e081372f6404dc203013704bc04dc00301371a6c04dc2f10bbd021e5f4808780f2021e0938868802f2fcc00bc67b002f18ac00bc435085d003e007801797b2005e09b80178e46005e166801784ae005e097801783720f92007c00f002f16b45f9400f859a003e391800f86ce003e5e9800f801e005e2db80178006005a007c00f010f)) (q (ReplayFast.packedGroup 6 0x3d64de830081e704dc5ec40ed8c662f7a027c017009f2f64027c00d009f03b4027c0a5009f029c027c09d009f0d94027cbe7009f013c079cbdf01e72f74079c1cd01e72f4c079c13701e7152c34d404f97be013e5ee804f8432013e15b804f840e013e16b804f809e03ce2fa80f389ca03ce07980f58a3e03d609380f586d603d607a878681e7118c079cbdd01e72f7c079c21901e70adc079c00301e708ac079c2e301e7180c079c24501e7154c079c229056103b65ee80ed8c662f7a00bcbd9002f003400bcbdd002f2f7c00bc219002f0adc00bc003002f2f8400bc253002f09b400bc2d5002f005c076cbf101db03b4079c0a501e7029c079c0cb01e71a84079c5dd01e71544079c0f3029713640a5c5ff02972e1c0a5c27d029726f405540f397e203ce5ef80f3856e03ce5ee80f385aa03ce07680f3814a03ce35080f3814e03ce10c80f3849e03ce0c080f384fe03ce14080f38bfe03ce56f80aa81db2fc4076cbdd01db0864076c62d01db0d1c076c18103a5005e001801797be005e5ee801784da005e5f08017856e005e129801785aa005e10c801788b2005e00b80ed814a03b605380ed819603b63eb80ed809e03b62fa80ed89ca03b62fc80ed8d3603b60248510809f2f74027cbdf009f0864027c2b7009f0504079401797ba005e5ef801797c2005e16a80178006005e13680178432005e15b80178d1e005e316801789ca005e27380f2801b2f54006cbd9001b02b4006cbdf001b0adc006c00d002f013c00bc01701db1c8c076c13701db081c076c86501db0e5c076c2e701db20d4076cbd301db1a6c076c36501db0124076c0ed02972f9c0a5c23102972fc40a5c07902972b7c068401797be005e15b801797b2005e0568017809e005e103801790ca005e00680178e46005e0a580178006005e5f08017872e005e186801797a6005e174801785b2005e5f98017869e005e22c8017802e055e2f8815798de055e5f381578d42055e34481578366055e56c873c809f0034027c723009f052c027cbd9009f2f7c027c2b7009f0e5c027cbd3009f013c0abc1ad02af055c45c41ad8e4606b65ef81ad856e06b617381ad8d3606b609b81ad872e06b65e981ad840a152a0abc75d02af20fc0abc7cd035903465f480d1924e03464e080b7816e2832058c6830163179c27b404f8296013e5ec804f815a013e5ef804f856e013e5f0804f809e02c62ac80b197e602c616c87d8809f2f64027cbe1009f2f7c027c2b7009f0034027c723009f0e5c027cbd3009f1164143400d829600365ec800d815a00365ef800d856e00362ef800d81a20036058800d840e00363ef800d90ca003609b800d81da00365be800d856e00364d8800d937a0036006804e816302c40abc15b02af2f640abc13702af03440abc0ad02af2f7c0abc2b702af080c0abc15704672fa4119c0790b4502c606880b197b202c60a580b18bbe02c605680b188b202c62b980b081a302b4068cbd901a3052c068c5df01a302fc068cbe901a32f84068c00301a304dc068c02f01a3080c068c23301a30294068423380f208ce5ec8233826e08ce5ef8233856e08ce1998233850a08ce24881ec83e7232c05b41b3936206ce4e081b3937a06ce26281b397d206ce0d988428297052c0f9cad7015902de5ea80b78c3a02de0f980b682972f540a5cbdf02970adc0a5c14b04671c8c119cbd904670e5c119cbd30467116c119c2e704671a6c119c33902b5052e1f2814b829608ce22d80b197be02c615b80b1815a02c65ec80b1861e02c609b80b1840602c60c880b1809202c627b80b18d3602c60ab80b1846602c640980b083a318ac0e8c4f703a3210c0e8c04903a331bc0e8cbd303a304fc0e8c3a703a30c1c0c8414b88b6052e5ec814b815a052e5ef814b856e052e5f0814b829607465f881d194ae07465f381d197aa07460e883118e460c461cb831197a60a1e173828786721a6a05bc843016f18ac05b41d197e207465ef81d1856e074605681d197b207465f081d1861e074600181d18c16074644081d18df207465f981d185b2074606681d197d207461cd81d18466074663781d18d42074633d81d1898a07465c381d18e8e074634981d1877a074633b81d1875607420a5cbe10297116c0a5c14b050f0294143c0a1050f2f4c143cbd5050f0ce434d414b97be052e15b814b815a052e5ec814b97c2052e22d814b8006052e155814b8622052e09b814b906a052e199814b805e052e101814b82960a1e03c82878e460a1e1118287850e0c86142832190d20c860f58321809a0c86242832181de0c86128832190560c86408832186ee0c8619d873c86232fa4188c0ad017d08ce1198bd4861f080c43242338d3608ce33482338c5e08ce4d8823384662e1a180c551170d0b5e16a88f4815b2f64056c0ad05af029416bcbd505af0b5c180c69b06030d94180c04906032f9c180c45d060304dc0c842f797aa0bde05282f780060bde22f82f786ca0bde34d82f78d420bde5f382f780920bde33d82f788ba0bde0c882f7898a0bde0a082f78f2e0bde26882f780b6133a178c45905e32f54178c3390d35016e091805a85af08145ec40f3830203ca056cbd9015b2f7c056c0ad05af18cc5ee40f397ba03ce178836a815f2fcc057c519015f1344057c3dd0e7902b65ef80ad97b202b605780ad8602) (ReplayFast.packedGroup 6 0x7ec020c53900830264020c63b00831a54020c64f0083132c020c04100f70b34078403197b200c65f88031858600c6018807b826e01ee101807b97aa01ee02f807b872e01ee41a807b97a601ee052807b8a961a6a02fc00100bf2f6402fc20300bf1c8c02fc70f00bf2fa4478403197aa00c6161803197b200c65f88031814600c61cb803197a600c603d8031801a00c6000803180a600c6001803188b200c629c8031884200c645f80318062017e415805f938a017e4e0805f937a017e5f4805f815a017e5ee805f89fa017e5f9805f8b3a017e399805f9672017e412805f88c2017e05a805f8a06017e555805f88ee017e4fc805f8caa017e001805f887e017e560805f89b6017e1ca805f97ce017e2f8805f8946017e351805f8486017e0c7805f841a017a05ac655016b10f405ac11b016b129405ac2bd016b13fc05ac6a3016b17d436340ad85860742018cbf100630034018c0a30063000c018cbd900631164018c2c300630e5c018cbd30063014c018c031015b2f74056c0f5015b19a417840a381462f52055c459015703cc18440a38e46028e1a480a397e2028e00680a38c76028e4de80a38006028e00080a3845a028e5f980a38e1e028e5f480a39056028e34a80a389ca028e03d80a380a6028e5ec80a38136028e17e80a3814602ae5ee80ab89fa02ae0bf83ec81470004051c2c301472f64051c69703a1026e000809b937a026e415809b8586026e5ec809b8006026e260809b97ba026e34b81d080f708445ec400197b20006001800197c200061618001800201ee11b807b861e01ee101807b80f6026e31e809b91e2026e09b809b97d2026e011809b9382026e275809b906a026e130809b8e7a026e30a809b97ce026e083809b81060e7a03dcbe100f7002c000cbe10003000403dcbd500f72f6403dc2c300f7026c03dc83500f7029403dc39700f72f4c03dc13700f7097c03dc00300f7080c03dc30d00f7003403dc02f00f7014c03dc0f500f72f7403dc0ab00f7099403dcbf300f7066c03dc7c500f5026e001809b97b2026e5f0809b8406026e186809b8002023e391808f96fa023e4d8808f805e023e411808f97ba01465ea805184e6014607a80518a56014627b805197a601460248051827e01461088190805f26f4017cadf16f900065ec800197c20006001800197e20006000802f97ba00be017805188b20146028808f8f42023e133853880a32f64028c051011f08dc047cbe1011f2fc4047c2c3011f0c3c047c5c3011f0004047cbdd011f000c047c02f011f0b74047cbf3011f0b54047c22f011f1d24047c203011f1c8c047c08f013723c404dcbe901372704027408f8f5e023e5c1808f87f6023e4de808f886a04d2028cbe100a30004028cbdd00a3000c028cbf100a32f64028c02f00a30b74028cbf300a3080c028c13700a32f54028c2c300a30144047c9b1011f26f4047c08f01370e5c04dc83501372f4c04dc0a50137152c04dc7c50d45023e001808f801a023e5ec808f97c2023e000808f97ba023e017808f85ba023e5f9808f8e462092028cbf100a318ec028c7a100a3099c028c4590a7100c65f880318c7600c61a28031917a14e2000cbf100032f84000cbd900030b0c000c001006308dc018c30f0063080c018c00b006323c4018cbe900632704027400197b200065f080018406000609b800197e200065ea8001858600060008031872e00c641a803197a600c605280318a961a6a000cbf100032f64000c45900032fc4000c4e500031c8c000cbd9000302b4000cbe100032f54000c12700032704000cbe9000326c4000c07900032714000c82b0003000c000c02f00031d24000c09b0003080c000c13700030424000c2c300030034000c19100030664000c049000309c4000c08f00031a6c000c0a5000303cc000c261000321ac000c0ef00030a2c000c051000302d4000c235000308f4000c23900030324000c2ef00030bb4000c71d00030004018c2450063031c018c291006313ec018c03101471a1c051c533014707ac051cbd30147028c072c8fb01ed0006001800197b200060178001801a00065f080018586000609b8001814a0006130800185160006101800181e600060cc800189ca0006391800180f200063a48001813600065ea800181d20006072800181ee000637180018002052e27c814b823a168207bc4e501ef1c8c07bc00301ef03dc0a5c76902971e340a5c869029712140a5c25102971de40d7412797c2049e5ea812797b2049e161812796fa049e31d812785ce049e1cb812788b2049e34d812786722f4a07acbd501eb18bc07acc6f108503ce09680f384c203ce03f819881db012434d40ad97b202b65f080ad858602b6001827681572f84055c00301570b741864097959e04c2027c003009f013c04bcbe7012f13ac04bc2ff0e79013e22b8614802f029434d400d97b20036056800d97be003615b800d801a005e4328017861e005e103815a801b2f54006c00d002f2f7400bcbd9002f2f7c00bc04f002f2fc400bc0ed002f029400bc69b002f005c04bc137012f15d404bc52b030d005e5ef8017856e005e5ec8017801a005e5ee8017802e025e027809781da025e5f88097814a025e3508097814e025e10c809785ae025e079809789b2025e2ff809791c2025e13e8097812e02ae05580f5854a))) (q (q (ReplayFast.packedGroup 6 0x6400f4035806200d611b8035801a00d65ec8035800600d65ea803587ca00d610380358bde00d65f98035806a0106052804186ca010634d804197ce010602480418d5a010622e83d6806b2f6401ac02d003d00ce09686b080632f64018c06b0063081c018c20307c900b6007802d8a5600b6391802d800200b65ec802d800600b6019802d809e00b6018802d805a00d62bd803591e200d625f803597d200d64e083fe8063013c018c04100632f64018c033006304dc018c2cd006300c401ac723006b003c01ac00d006b000401ac0cf006b01ac01acbe9006b01e401ac1e1006b00d4028c13700a31b24028cbdd00a301cc0cc404f840a2f62020c03300830b34020c03100831c8c020c00100832f64020c00300830104027c04f00a31254028c31700a3089c028cb8500a308bc028c17900a32f74028c0a500a30bdc021404f8082013e5ec804f8066013e018804f801a013e000804f8006013e02780518af60146478805197d201464e0805187ba1cf2027c137009f0b34027c723009f01ac027c227009f1b24027c0c117b901061028bd8806700cc020c7bb00832f64020c00d00830004020c04f0083000c020c723008300cc020c20700831f7c020c02d008312d4020cbe9008300c4020c8250081013e000804f8006013e391804f8066013e103804f801a013e3ef804f805a013e25a804f97d2013e018804f801e013e5ec804f8016013e05c804f809e01465f9805181f60146269805187ba018a020cbf30083129c020c49f008313fc020c72300831b24020c5ff00831d9c020c36900830644020c17f0083134c020c3dd083900ce019804180160f9a019c041006700cc028c00d00a30004028c72300a312d4028c03100a3003c028cbd900a3017c028c3e7006b1c8c01ac227006b20ac01ac053006b00bc01ac10b006b042401ac051006b2f7401ac5df0069017e391805f801a017e412805f97e6017e000805f8066017e25a805f97d2017e018805f801e017e5ec805f8006017e016805f893e017e02f807b89a601ee1ee8063883a1b8202fc3e5009f1c8c027c825009f2fcc027c053009f00bc027c08f009f0144027c17f0bfd0106020804f80160f92020c03300831c8c020c3e500830034020c82500832fcc020c0010083000c020c2c300831304020c79317b900ce1f2803384222f62018cbd90063000c018c4e5006300c4019c03300830b34020c13700830104027c237009f01ac027c3c30c8901065ec80418066010601880418e46010600080418e1e01064788be8806700cc020c03100831394020c7230083013c020c00d008312d4020cbe90083010402fc0b917e5013e000804f8006013e391804f8062013e006804f8066013e3ef804f805a013e272804f97b2013e161804f8172013e5f9804f8156013e24f804f894e013e17b804f90f62f72019c031006700cc027c3e5009f2f64027c137009f0b34027c05f009f08dc027c06b009f0784027c7f1009d00ce1f28033801600ce5ea80338e4600ce0068033904a00ce5f980338c7600ce1a48033800200ce34a803380a600ce0078033896a00ce5f48033806200ce28f803389ca00ce5ec8033800600ce04d803385fa00ce3c9803382fe0fb2018c20517b1003e5ec800f97e2003e22c800f801e00c611b803197b200c60018031806200ce0358033899e00ce1ee80338066018e478806385a62fa2019c00300672f64019cbf10067018c019c53900671084019c00f006708dc019c031006701ac019c4d700670034019c00100672a4c019c03300f72f7403dc4fd00f72fcc03dc59d00f70cf403dcab100f7050403dc47500f70f1403dc21901cd00ce001803397b200ce0078033846e00ce018803380d600ce5498033950600ce5f8803380c600ce298803389ae00ce29c8033823600ce0008033801a00ce019807b893e01ee27f807b878a01ee11285228067003c019ca9700672fa4019ca9300672a0c019c00100672fc4019c00d0067000c019cbd90067018c019c539006722fc019c4210067035c019c237006700c4019c06b0067135c019c4cf00672fcc019c59d0067167c019cb3900670cf4019cab1006727a4019c14100670ca4019c429006700cc03dc3c500f70dcc03dc36f00f70a6c03dc29900f7088c03dc38d0489018e5ec8063801e018e018806380d6018e11b806397e2018e001806389ca018e031807b859a01ee09b807b87861912031c00f00c71eec031cbf100c71394031c4b900c700c4031c00f00c708dc031cbd900c72fc4031c2c300c70c3c031c21500c7170c031c8f900c7042c031c10900c7024c031c00b00c723c4031c63d00c704dc031cbe900c71e3c031c08d00c70784031c4eb00c70674031c06300f705845f34031840a2f62007cbd9001f2fc4007c459001f00c4007cbf1001f0034007c001001f000c007c00f00f714e403dc8bf0ecd003e03d800f97e6003e0078099806202665f8809980020266391809989ca0266387809997d20266020809980620f9a03dc03100f717bc0064041801a010600080418d9201065ee804197b20106001804191e201063ef8041887a01062538041893e21ea007c001001f1e54007c207001f2f64007cbf1001f1164007c031001f0034007c001001f000c007c00f00830374020c37100832f74020cbf3008322fc020c3690083) (ReplayFast.packedGroup 6 0x10e39180439102010e49380438d92010e02180638caa018e3348063840202da02bca0d00af07cc39640538be2014e46e87a6809f13dc027cc6f0d41009e3ef8792802b000c00acbdd002b0054013cbe1004f009c027cbdf009f08441364027826e009e000802785a2009e5ee802780ae009e1cb802797a6009e0278027802a009e5f0802797aa009e0018027878a009e12b80278436009e10780278e26009e0b380278422009e132802797e6009e06c802781b6009e2ad8027804e014e0cc805397ce014e22d8053889e014e22180538eee014e12880539016014e0a8805386fa014e005805380a6018e5bc801880bf080c3ab4057809e015e2b68000809f0054027cbe1009f2f74027c001009f0b44027c003009f013c02bcbdf00af094c02bc26d00af086402bc2d500af177402bc32700af032c02bc0bd00af098402bc25d00af060402bc4ef00af037c122404f826e013a028c40100a31614028c0cd1189013e00a804f97c2013e5ee804f8002013e168804f8006013e027805184ae01461e2805184360146107805182ce0146108805184ca014606d8051833201462c280518886202a027c003009f0004027cbd5009f0054027cbe1009f0144027c2d1009f2f74027c713009f083c027c723009f002c027c04f00af2f9c029cbf300a709ec029c2d500a71d24029c22f00a70084029c9c500a726f4029c4eb00a72fa4029c05300af1ccc02bcaf5057d014e16880538d8e014e1fd805382f6014e35180538be2014e2f580538bf6014e5e980538f02014e050805383d2014e35f827480a30844028c00100a31d5c028cbe900a31e6c13c404f85aa013e3a4804f8422013e391804f88ba013e360804f8322013e132804f8092013e130804f814a013e117804f9712013e4d8804f937a013e351804f88f2212a020c1870d35005609b801597aa0056000801585a2005600a804184ae0106052804186ca010634d804197ce0106024804188ba01062e98190802b0054020c56d0001005609b8014806300b42c2401597ba0056000801585a2005600a803197be00c631680318bea00c60528031813a00c627080318a5600c634d8031830e00c6024803185ae00c60c88031849200c610886ee802b2f5400ac001002b0b4400ac0150063095c018c0a500630d94018c69b00632f9c018c04900631174018c7f503210056018801597ba0056000801580060056391801589c2005627680158a5600562ff8015896e00562e98015802a01060c380418332010634d80418e6a01060b2804182b2010640580418f46133a00ac3e5002b0054020c8b900832fcc020c74911dd00d63fa82f8806304dc018cbdd00630004018c2d1006300c401acbdf006b18b401ac219006b17d401ac0a5006b029c01ac723006b138401ac52b006b1a6c01ac187006b0b5c10f403197aa00c60008031880200c65ee803185a200c60018031806200d612b80358b0a00d61b2803597ce00d63fa8035892e00d624188ec80630004018cbdd0063000c018c72300631384018c4ed006317fc018c031006b1f7c01ac29d006b15cc01ac8b9006b2fcc01ac749006b05fc1f6403197aa00c6000803189c200c639180318b7600c65f380318de600c61f080318a5600c62768031880200c616880318fea00c63218031832200c63608031810e00c63ab803181fe00c60248031808e00c64938031951200c637180318e6a00c627b803197a600c603b8031938200c60cf803183b600c630d803180ae2e22016c82b005b107c016cbe7005b117430a400f801e00b60c5802d830a00b622e802d888600b6086802d97ce00b6405802d8a7e00b620f858480330f742b8400f8a32003e42b8040801b2f54006c7cd09ed00065ec8001826e00065ec8001805a0006000800d97aa0036161800d84ae0036052800d86ca003634d800d97ce0036024800d8422003622e8190800300b4000c00d00030004007cbd9001f000c007cbd5001f0f94007c6c9001f1d9c007c207001f17bc007cbdd001f0da4007cbf3001f013c007c7df001f003c00cc12d0033050400cc01900631174018c857006900665ec8019825a00660008019801a006600c803180a600c60168031800600c65f38031806201461b280ba801f0004007cbd9001f00b4007c00f00a30da4028c04f00a31f7c028cbf300a30034028c87d00a3081c028c01900a3014c028c02f00a3000c028c3c500a3086c028c05f00a32f9c028c45d00a3061c028c05100c71a6c031c4f700c72fa4031c43b0b89017e02f806389d62fa202fc7df00bf2fcc02fc20700bf2f5402fc05100bf113c02fc44300bf0f6402fc51900bf094402fc42100bf12cc02fc59900bf0f7402fc13500bf1e9c02fc41d00bf279402fc40900bf17ac02fc50b00bf15bc02fc26f02bd014645a8051832201461ee841c809f081c027cbd5009f000c027c2cd009f04dc027c01f009f1dcc027c631009f0294027c365009f1a6c027cbe7009f061c027c6c1009f1124027c26b009f0494027c4bd07d901063f681f8806b1fb40574031827e00c65e98031828200c63ef8031840e00c65f380318be200c6062803190ae00c62618031826a00c634b803189d200c61ec803183b200c60eb8718803300b400ccbd9003308dc00cc031003300d400cc2030033082400cc00b00330b3400cc1370033)) (q (ReplayFast.packedGroup 6 0x8e1cb802397a6008e0168023809e008e33d80238006008e01380238062008e5f9802380a2008e5f48023833e144a006c015001b2f54006c027001b00d4006c00f001b00b4006c031001b2fcc006caf7001b0844006c023001b0004006c2d1001b0e5c006cbd3001b2f7c006c003001b221c006c043001b0f64006c00d00a7042c029c10900a7013c029c0b100a719fc029c05300af105402bc54900af173c02bc47700af06ec02bc56700af15bc02bc69b00af09bc02bc04900af17c402bc79d00af1b8402bc19100af2f9c02bc4d100af0504059405397aa014e00a80538002014e1688053806a014e0078053872e014e5e98053809e014e33d8053804e014e01680538062014e5f980538006014e028805397d2014e0cf877a801b003c006c02d001b0844006c035001b009c006cbdf001b0054006c001001b0b44006c003001b1e64006c00d00a70144029c2f700a70a2412e400d801e0036016800d84120036000800d85a20036011800d97aa003600a800d806a00361cb800d97a600365f4800d8c4e003600680538f36015a028c3fd00a312342c24043802a010e5ea8043804e010e01a8043801e010e01680438062010e11d8bf280630844018c00100630b44018c39700632f4c018cbdf0063000c018c54300630b64018c03100871234021c4870087014c021c47b00872fa4021cbe700870034021c79700870b1c021c05d008708841e2402d806a00b6007802d804e00b65ef802d800600b60168043808601461088051861a01461448051826e0f12021c01500870004021c02700872f7c021c02d0087150c021cbf3008701b4011402d97aa00b6000802d880200b6011802d85a200b601a802d872e00b65e9802d802a00b6001802d8b0a00b6545802d891a0142011c00100470b44011c0350047003c011c39700472f4c011cbd500470054011c05f004704dc011c20300470224011cbe900470294011c3650047008c016c79b005b0034016c69b005b2f9c016c057005b0ce4016c6c1005b01dc082400f804e003e5ef800f802a003e000800f84d2003e5f9800f8a86003e021800f8006003e01a800f8002003e168800f802a003e134800f805a003e2c2800f8ae6003e245800f840a003e5f9800f804e003e5ef800f872e003e17b800f97a6003e12b800f8556003a016c003005b0004016c2d1005b00d4016c043005b15cc016c41f005b2f9c016c45d005b20ac016c73d005b0f74016c027005b2f7c016cbf3005b0814016c02d00c71344031c48700c71464031c12d00c70964031c22100c70294031c0d300c71a6c031c2a100c70124031c07d032d010e5ea804397c2010e01a8043802a010e000804385a2010e0018043826e010e1028043891e010e3ab80438bb2010e0f0804397a6010e03b80438086018e01680638b0a018e365876680a32fa4028c19f01a100d6013803597be00d600a8035800200d61688035800600d6391803589c200d627680358bfe00d6305803597e600d62a18035806a014616c80518f32014634080518546014606582aa806b000401ac2d1006b005401ac027006b1c8c01ac4e1006b17fc01ac60b006b2f7c01acbf3006b150c01ac4ef006b2f8401ac03500a32fa4028c76700a32fcc028c00300a30da4028c64f00a30eac028c4030b8900d60018035800200d61688035802a00d637980358e4600d62708035804e00d65ef80358c1600d65f980358a8600d627680358bfe00d601a80518ae601465f080518a5601462778051891a0146102805190ae01462ca80518ece01461108051826a01461b480518c9e014620282a4806b2fcc01acbdf006b04dc01ac29f006b081401ac48f006b0b9401ac2d9006b104c01ac6ef006b2b5c4144027804e00d600a80358d9200d60318035842200d617b801e804f0004013c2d1004f2f54013c015004f00d4013c6c9004f018c013c397004f2f4c013c003004f0844013c02700a30c34028c04f00a302c4028c05100d70a4c035c68900d719fc035c67b00d71054035ca8b00d71314035cb8900d71cf4035c74700d71ef4035cadf00d724d4035c78100d710e441e40638002018e168806397aa018e0018063802a018e36480638422018e391806389c2018e27680638a56018e37980638c16018e5f9806380c601ae035806f97d201be037807997a601e60508079827e01e603c807b88f601ee079807b832201ee345807b87ba107203cc9c1043901be364806f800201be001806f842201be006806f891e0872035c06300d72f54035c00100d71384035c01500d71c8c035c60b00d72fcc035c52b00d713b4035c2d100d7000c035c6c900d70844035c48d00d701bc035c43d00d7215c035cbe700d7127c035c12d00d70d943bc406397aa018e00a80638002018e27080638e46018e37c806395fa018e379806395aa018e2dd80638e7a018e0d98be6806b00d4031c20500c70004031c2d100c7123c031c0e300c72f4c031c13700c70784031c07700c72f54031c01500c7018c035c04300d70bdc00f404397d2010e0068043924e010e37b8056806b2f5401ac015006b000401ac52b006b13b401ac137006b0b4401ac003006b00d4021c6f300871384021c20500870b44021c48f0087038c021cbd30087018c021cbe900872b2c021400d935e00364dd800d8c560032031c05f0d91) (ReplayFast.packedGroup 6 0x23601b808d97ae0236463808d938a2faa021c76700872f64021c4e100871c8c021c03700872f5c021c043011b2fcc046cbeb011b2714046c7fb011b2f7c046c613011b1a4c046c013011b1394046c369011b0954046c60d011b104415340438b52010e2708043806e010e5eb80438e46010e5f58043938a010e5be804397b2010e1f2804391d6010e103804387ba010e566804388b222ba009c01300870ad45ef4013806e004e5eb801397d6004e4e280138026010e09780438afe010e59c80438b522fca009c08d00272fcc009c01300872fa4021c2b500870b04021cbdf0087023c021c72300871384021c03700872f5c021cbeb00871c3c021c23700872f1c021c0930087273c021c4eb00871b24021cbe700872f74021c457008713f4021c8ad008714cc021c2070085023e391808f89c2023e01b808f97ae023e5f5808f8e1e023e11b808f978e023e0e7808f8126023e4e7808f8a52023e30a808f840e023e5ac88ac80fb2f5c03ec6230f7d019e10380678f8e1d5202ccbd700b3070402cc1c500b3194c445401380262faa01cc9cd0dcd004e0098039978e00e615a803997be00e643c808e8027004c01cc36900730bd401ccbeb00732f1c3b34013811a004e5f9801397ba004e27e80138072004e11f80138496004e270801384fa004e1b580138132004e5f58013840e004e0098059806e01665eb80598e4601664e28059978e01662bf8059844e01663498059846e01661f6805986b601660488059812a016602c806780ce01f63ef807c81330b0404ccbeb01332f1c1f2408d8e460236270808d975a023601b808d97ae023615a808d97be02363fd808d938a2faa03ec23700fb00dc03ecbd700fb1a5c03ec21700fb0f74475403989c200e601b803997ae00e63918039856a00e65ef8039807201f65d6807d8ff601f64e28bea8073139401cc03900fb01f4046c08d013306dc04cc1c701332fcc04cc09b01332f1404cc03701332f5c04ccacf11d500e615a803997be00e60e38039836e00e6046803980fa00e62728039813200e601c809d97e6026e2d4855e80732eb401c409989c2026601b809997ae02663918099978a02665be8099938a2faa046c08d01332f1c5f5408d811a026617a809986d21d9a046c4e5011b01f4046c115011b146c046c525011b1384046c723011b023404cc3ed01332eb404cc03701332f5c04cc2b501332f7c04cc7fb013327145f5408f85821d9a046c1550ee101f603e808d86d20236160808d8ece02365e38bea80fb040403ec4e500fb104403ec2c100fb01f4046c23f011b023c046cbdf011b023404ccbf301332eb42f74093806e024e5eb8093978a058a047cbdf011f21e4047c2c1011f1d9c047cbc717d5023647b8bdc8113081c044c6970331003e222800e810f01d4043c89b17a501ee2f986dc80f31fbc03ccbdd00f30b741b6406f849a01be0ef888a80db0f74036c92d099d01ae0ff884280c7123c16d403797d600de01b8063840e018e105815a806f2f5401bc001006f001c01bcbd9006f018c01bc03700d704dc035c2eb0321018e5ec806397aa018e0008063800e018e09b80638e560baa02dc4cf00b7134402dc11100b5017e3208bd880bb051402ec48908d9015e0248034807f00fc3b34035806a0642029c31b099101465ec8051827202a201ac0350335013e41f86a0808714ac30a400180022faa01ccb39083100d60c4810480631d445f9402d976600e2013cbcb0b75000e0248003808e000a011c20505f1007e210801f917e1d7200ac4d1002b0054267401790f21d9a00ac48b0a31000e1c58bd280030004001c003002b2eac5f9400380060056247801680072f64001c00100072ef4001cbc700072fc4001cbe100070b0c001cbd50007000c00ac397002b00545e940038002000e5e3800397c2000e1618003977a000e5f8800397b2000e5e180038422000e5ea80038006007e22c801f802e007e087801f803e008e14a802397a6008e0118027825a009e07980278a96009e052869a80472fc4011cbd900471164011c51900471344011cbf100472f64011c137004711fc011c72b00470944011c35102a5007e000801f978e007e001801f977a007e5f8801f97c2007e161801f97b2007e5e1801f8422007e185801f9932007e5ea801f97ce007e22c801f802e007e087801f8dd6007e34d801f814a007e079801f90ae007e5f4801f9112007e28c801f89a2007e273801f8e46007e085801f9756007e11b801f88fe007e128801f82a6007e27c801f803e008e2d080238d262dfa00fc405003f101c00fc3d5003f06e400fc2f307b5005e0008017977a005e5f88017978e005e5f080178586005e5e180179756005e5f980178006005e5ec801791f2005e3ec801788b2005e1088017894e005e24f80178b1e005e27f80178dc2005e09e80178092005e00b8778801b047c006c79d0d3500065ea800180020036168800d801a007e5f8801f89c2007e5ec801f872e007e5e9801597b2005600f8015826e00561028015878a00560528015848200562a5869a801b00345ec400f879e1402006c001001b0b44006c003001b0054006c027001b2f7c006c035001b003c006c02d001b0844006c00d00470c34011c02300630a24018c2f704b9008e5ea8023802a008e000802385a2008e01a8023801e)))) (q (q (q (ReplayFast.packedGroup 6 0x2e44020cb9700832f4c020cb83008304fc020405f825e017e016805f97e2017e2db83e480b700b402dc5a900b716b402dc83717e1013e5f5804f978e0342021c7230087004c25b402d805a010e1ee8043806e010e5eb804397d6010e5e388ea805b2f64016c02d00872fc4021c459008700dc021cbd700872f54021c01300872fac021c043009f04bc027c5a9009f16dc027cbf3009f1d9c027c0cd009f1834027c7c7009f2f4c027c13f009f061c027c7d3009f234412d4043805a010e5f880438026010e5ec80438fbe010e22c80438086013e01b804f97ae013e103804f9176013e048804f887a013e29c804f80b6013e23e804f8236013e024804f8fa6013e128804f91a20222016c043005b00dc016cbd7005b2f54016cbd9005b1f7c016c207005b00b4027c05f009f1a84027c69b009f0124027c05b009f116c027c697009f1174027cbe7009f205c027cbd3009f0314027c13f009f1c8c027c195009f02bc027c119009f1edc027cbbf009f03d4027cae1009f2b7c027c49d009f01fc027c25f009f2f74027c04f01c7210c071c65b0ecd031610380c58fbe031601680c580be03165ec80c58d36031602480c580b603165df84e8815f2f64057c45f015f076c057c3d9015f2ecc062405f825e017e016805f806e017e5eb805f8f9e017e103805f80be02be2da80af8b4a02be5f580af8ece02be5f980af8d3602be44680af8d4202be0b880af82d602be5ec80af8c4202be2bb80af97a602be13d80af827e1dfa02fc02d00bf04bc02fc03700bf2f5c02fcbeb00bf05ac02fc6a100bf1edc02fc0e90dad00b65ea802d806e00b65eb802d97b200b6052802d8cc200b632f802d8ca600b6331802d97a600b609f802d815e00b6071802d81ee00b6016803f825e00fe2da803f8b4a00fa016c043005b1f7c016c48d005b2f64016c207005b0244016c05f005b00b45f940f7844a03de01b80f797ae03de5ea80f780ce03de11080f7843603de0e180f797be03de5ee80f790f203de35b80f78ed203de28b80f78f3e03de0f786da815f2efc057cbd5015f2f64057c037015f2f5c057c207015f197c057cbd3015f04fc057c663015f03dc057c191015f0124057c4f7015f0634057c43b015f2f5c057cbeb015f02bc0c640f7977e03de5ea80f7806e03de5eb80f787b203de5f580f7831a03de0eb80f7815e019207acbbf01eb2f6407ac7df01eb081c07ac05f01eb2fcc07ac0f701eb0f6407ac0f509d103de3ef80f7840e03de21e80f7833203de10b80f7824603de08e80f78916094202fc4b300bf134c3454043806e010e5eb804397d2010e021805f93862faa021c05f008700dc021cbd700872fa4021c62900872f54021cbd90087081c021c7c700871b6c021cbd3008704fc021c53b00872f9c021c04301ef2fc427a4067844a019e10d80678442019e5ee8067918617f2021c03700872f5c021cbd50087004c021c6eb00872fac021c889008707dc021c73d0087010c06c405f806e017e5eb805f97d2017e5ea805f97b2017e5f5805f9386017e492805f8f8e017e5f3805f97a6017e09f806680b7016c0c8402d97aa00b65f8802d976600b615c802d806e00b65eb802d97b200b6103802d814a00b6330802d8cbe00b65e9802d827e00b641c802d8e4600b6276802d805a017e2be805f89d2017e5ee805f88f6017a020cae100831c8c020c0a100830294020c70d00832efc020c50d00830f6402040f595ee03d657080f595e603d657a80f5806e03d65eb80f595be03d656e80f581ea03de43f80f788ea03de59c80f78d6e03de3b180f797ba03de39180f78aea2f6207acae101eb2bdc07acbdd01eb2f6407ac72301eb15d45ef4089825a022612d808980fe0222078c58d01e103ce4078bf281e301dc078c62103c103be4e287ea81d32b7c074c9cd16f9039e56f80e7939a2e0a072cadf0a0d038e12d80e3988e098206fcc3d03cd03765f580dd937e184206dcb470a2d03665dc80c5818a2fca069c3f10b09034601b80d191d62f5a067c611019f180439e40cd806e060a065c83b0193188c37f40c597ba031609780c5818a032605e80c9977a2faa062c0c5019311645f840c787ee0912062cbbd17d503065eb80c1849a03064d9888a817b19345f840bb844a097a05cc149017301d42d140b7856a02de5ef80b7977e1b2205ac87f0ecd000e01b800380062f5a059c12106b1013e027875c80cb194c03240b197ae02c65ea80b18cc602c604780b1860602c634d80b18d4202c636e80b182ee02c60d38174815f2f5c057c1f5015f07dc057c283015f1edc28740ad88be0932055cbb304c5028e0518bd680af2f6402bcbd700af273c02bc6d900af01dc02bc0570d3502a60df8844814f023c45940a38d6e228a050c85f04ad02765eb809d884602764e7809d9002078a04ccc1104b902565eb8095939e1c0a049c2b50be9004e0098093978e2faa048c697042d023e5eb808f939a023e33186d8811b2f5c046c9b90a9d010e2b48bd480271c8c009c4e1002700dc009cbd70027004c021c08d00872df4021c2370087010c047c08f012316dc048cbd90123170c048c45907fd023e1058042811b27145f5401397b2004e009808d89c20236046808f8e46023e049808f97d2023e021808f8686023e0478091810e2f52047c037011f2f5c047c9c517d5) (ReplayFast.packedGroup 6 0x49e4e1812797d6049e5da8127873a1cf2092cbe7024b0f74092c39d024b1b0c1ac4123800e048e000812397ae048e05281238cbe2302080c101024703fc091c771024703e4091c48f0247082c04d411d97d604765e1818c82370b0408dcbe102372f1c36440e38092038e071869a822f082c18b411597c2045610180b985920c4a03fc23700ff124403fc80716f9018e01b806397ae018e297806380c601fe25b807f849a01fe0eb818c80c72f5c031c9b900c714bc031c0b900c72e0c031cb7d00c72fa4031c1ff00c708dc031c83b0db5016e02d806380c601fe08a807f806e01fe03f811797a6052208ac037022b2f5c08acbd5022b042461a406380b6018e5ea806382e6018e3ca8063806e018e5eb806397d6018e0c68063809e018e066806387ba018e0318115814a045600381158ca604563318115821204563dc8115895a04561828115816e0456009811597e60456284811597ba045612d81158b52045656c811589fa045610d811587de04563b8801480c71e54031c69b00c701ec395405b97e2016e5ec805b88b2016e3ca805b806e016e5eb805b826e016e5f5805b8322016e024805b831a016e027805b8d36016e001805b8e6a016e00d805b89ee016e1ee805b97ce016e21a805b80b6018e409806397e6018e0fa806380c61652088cbd50223001c088c6a1022300dc088caef0dad043e2268142821700dc085cbc50217042c087caef0fa9043604f8838821700dc085c76d17ad042600986e8820f1cf4083c1df082d0416003882e816b02d45f040fd902e2f5200bc01717c103de016850c81eb27145be400d822e0032011c02317b102be0578bea806b00d45ec409197760242013c02717e102fe05f8bea81db03ec07e405d889e0172072c03702d5038e02380e397a6038e32f8bd481b32f5406ccafd01b3019442140d18b7603462ef80d197ce03465ec80d1826e03460018318818b1aa412240c38e92030e16c86cc800f198400340b197ae02c64e286d880e301c4058c07501632f5c058c16317d1001e0038bd6815f249c057c9c10ae101465ec805184060142055c14f0e6d02465f580be81132f64044c19101d901fe5eb807f97d601fe4e2807f8db201fe34d807f8d4201fe36b807f8b9a039203dc04917b1019e5f0806785ba0c4a021c2c510b1007e56f87d4803706fc00dc1bd00372f5400dc0650d35001609b80058082001600d800597e2001622c8005803e00165ea8005806e00165eb80058026001634d800597d60016002804397a6010e03387c6800b0104002c01b000b2fc4002c459000b007c002cbd5000b00dc002cbd7000b004c002c69b000b2fac002c0050087010c03dc66f00cf152c033c9b300cf26fc033c5d300cf210c06c404397d6010e5e38043800a010e00d804397e2010e5ea8043806e010e020804388b2010e00f804397d6010e014804397d2010e0a380438026010e34d80438092010e29c80438a62010e06b8043805a010e28680439172010e2e9804386d2010e45f8043833a010e375804397be010e5f38043855a010e1e88043872a010e18e804397ce010e5ef804397ae010e0b5804387d6010e03b80438f4a010e06180438bc6010e12387d6800b006c002cbf1000b00dc002c041000b1164002c01f000b2fac002c029000b2fa4002c147000b004c002c539000b035c002c02d000b2f1c002c50d000b22e4002c5d3000b22fc002cbdf000b0ab4002c70d000b0284002c25f000b2f74002c09f000b0884002c60d000b220c002c00500872fcc021c84300870344021c0cd0087215c021c9230161007e5f8801f97aa007e01b801f97ae007e016801f814a007e330801f8cbe007e5e9801f8026007e09f801f97d6007e29c801f8142007e5ef801f917e007e5e388b8803704dc00dc01f00372f5400dc03700372f5c00dc041003700b400dc06700372efc00dc50d003722e400dc5d300370da400dcbeb0037010c00dc69b003700a400dc6a10037012400dc05f00372fa400dcb330037177c00dc421003720fc00dc4590037152c00dcbdd0037067400dcbd30037056400dc1650037051c00dc2510037271400dc8550035010e5ea804386d2010e01b804397ae010e05280438cc2010e3298043858a010e130804384ae010e37880438a2a010e306804389da010e021807b8a5601ee02f807b8bfe01ee5f9807b886601ee27b807b87ba01ee56a807b907e01ee0bf84d080cf007c033cb6d00cf007c033c02d00cf1434033c2c900cf1c8c033cbd500cf00dc033cbd700cf17cc033c6a100cf2de4033c07b00cf1d1c033cadf0871007e00f8bea80bf012402fc45b0321016e34d805b887613da00fc0cd003f00b400fc837003f084400fcbbf003f22e400fc041003f1d1c00fc05b003f1a4c00fc1f5003f017c00fcb91003f2b8400fc01f026d017e01b805f97ae013200fcbf3003f2f5400fc0cd003f2efc00fc037003f2f5c00fc747003f0da400fc723003f2b7c00fc7d5003f029400fc653003f028400fc25b003f12b400fcbdf003f019c00fc597003f166c00fc01f00bf146402fc48b0439016e01b805b97ae016e141800a808300b4020c12f0083016c020cbf300832f54020c03700831434020c05f008322e4020c0ab008316d4020c87f00832f74020cbeb00832f7c020c0cd00831d1c020c7c70083)) (q (ReplayFast.packedGroup 6 0x1fe24d807f83da01fe019807f96b601fe142807f852203da037c0010db1018e09b855a80bb000402ec05d00c72d6c031cb6100c71b64031c50700c701dc031c13700c7156c031c11700c7080c031c2c900c703c4031cbd300c701dc031c62900c72fa4031c49b00c70cbc031c1ed00c703b4031c73d00c7033c031c45900c70f74031cbe700c70dfc031c04700c705bc031c5e3033901764e68116809f001405c404d88b2026a01fc2c10a4d008e4548002802b045c00ac48f00fd004e1ee804e8007045c001c0010007004c001cbf100072fac001cbd90007000c00ac0d1002b001400ac2c1002b013400acadf002b0b9c3ea4003802a000e16080038026000e5f88003802a000e1678003856a000e5ef8003816e000e5ee80038006008e0008023822e008e5f58023938a008e02c80238026008e5f88023831a008e065802397b2008e0668023826e008e22d80238a56008e2ef80238eba008e3f38023803e008e56e802395be008e1de80238d6e008e037802397d2008e5c080238b7e008e0528023810e008e11b802397a6008e12d802383ce008e02e813280070004001c11700070ad4001cbdf000702d4001cbf300071434001c2cf0007013c001c3dd0007032c001cbd9000704dc001c1910007061c001c003004713dc011c69b0047006c011cbe70047204c011c09100471654011c2370e49005608b8015802600565f88015819600565ec8015819a005609b8015804600560c88015809200563e980158e6a005600d801587160056130801597a6005600a803f807e018a00ac117002b2f6400ac013002b2fc400acbeb002b04dc00ac0cb002b064400ac003002b2f9c00ac41d002b0f7400ac049002b1f4c00ac01501432714050c535014314bc050c69f16f9008e00080238026008e5f880238196008e5ec8023826e008e22d80238a56008e2ef80238eba008e09180238d36008e35080238092008e0ed8022802b032c00acbd9002b04dc00ac191002b012400ac41d002b000c00ac69b002b13dc00ac3dd002b2f9c00ac8130855004e06680138196004e5ec8013826e004e5f580138026005622c80158e5600560818015906a00560508015858200565ef80158a1a005600a810995b21072081cbd902071cac081c0490fa503f609b80fd906a03f605080fd858203f63648bde81f7040c07dc0fb01fb116442b40cd97b2033600380cd826e033606580cd819a03f639582ea819b2f64066c007019b0444066c137019b032c066c69b019b017c2ef40cb840e032e105850c806b032c08b402796ce1d8a011c0350231001608b800597b200162da800585920016013800596f2001609b8005841600165ea8005800a008e06680238322008e02480238006008e34d80238fa6008e5f38023916e008a066cbd9019b116c066c459019b177c066cbbf17e1009e08b8027804e033606680fd97b203f616480fd841603f65ea80fd8dd203f634d80fd80be04da013c117004f2f64013c723004f04dc013c0cd004f116c013c5b5004f0b24013c20b004f017c013c191004f000c013cbe7004f2f54013c005004f1a6c013c7d3004f001c011c109004705f4011c0270045033606680fd8e4603f600980fd97e203f65df85de819b0004066c117019b123c066cbd9019b0b24066c0cd01fb2f9c07ecbd501fb03f408dc00502372f4c08dc341023701dc08dc6e90db103365ec80cd8006033622e80cd841603360c880cd97b204da063c001018f095c063c1e1018f029440040338b0a00ce06980c6802b004c00ac835002b2f1c00ac0cd002b0b0400ac11b002b17bc00acbdd002b2fcc00ac033002b16a400ac01505c102065ec8081833602060408135888e1eca01ac0770069014608b805180a204d62bc8788822f00045eb407b808e0672036c2d5022d00de22c806c800304d4000c69b0003000401bc03700f72f8403dc07b0d190006000813988b22f62000c135000300dc000cbe10003000409ccbf102732fac09ccbbd02730d8409cc69b0273116c09cc07b0d1904d60008135800e2f52096c2ad025b17d4096cc110d1d03de5ef80f7800203de5eb80f78d6e03de44580f780ca03de05280f78be603de5a180f784b603de32d80f7844a207a068c0f717c102465eb8091831a024621d86d680fb2f8403ec2d900fb169c189405797aa007e391801f9942007e570801f95be007e048801f803e015e5f080578ece015e10280578002015e5eb8057939e015e03e805797a6015e09f80578ffa015e5f380578006015e22e80578f2e015e0ae8057833a015e02b80d1856a034605b80d197be03465ee80d190fe03462fc80d197e6034623f859480af000402bc1230fa9007e570801f8002007e650801f8e46007e160801f8246007a028c05100af03345f5405180ae01465e280518a1a0146160805181a201465e2805180ae014628680518416014601b80518212014636c8051908201465f3805180ee01465ec805180a204b609b812d97a604b6448812d81e22df202bc057025b03345f540df81be078202bcbd900af04dc02bc20700af2f1402bc12d00af0b3c02bc057026b042409ac65f026b16ec09acbd3026b2f9c09ac047026b0b2c2ef4057805a015e1038057806e015e36c805780ee015e0f080578936015e5f48056825b2f14096cb7d025b2b3419a412797d6) (ReplayFast.packedGroup 6 0x4dc019c077006707b4019c05d006500f601e8043805e010e5ef8043855e149a01ec01d007b00c45ea40238e92008e017802397be008e15780238a4e008e0118bd4805f045c017c001005f0074017c00d005f2fac017cbc3005f2714017c2c1005f00bc01ec6d9007b1b7401ec077007b217401ec343170100be000802f822e00be01e802f826e00be160802f803a00be006802f97d600be5e1802f938a00be101802f8db200be36e802f81ba00be03b802f97ce00be1a1802f88c600be1a2802f850600be0178043918e010e39f804397e6010e43180438b56010e05e80438a72010e5ee80438842010e34d80438c0e010e02482ba807b000401ec01d007b2fac01ecbc30fa900d608b8035800200d60e180a8801f1abc007c453001f0944007c539001d00ce2428be880632f14001401d8582007608b801d88b200762db801d8406007600e803197d200c6248803197d600c63008031938a00c62b8803197e600c6414803181f600c63d98088803b000400ec117003b273c00ec01d0063032436c401d97aa007608b801d80020076101801d939e007636c801d8846007603b801d812a00765e9801d8156007604e801d88b200762db801d80620076418801d803a00ce26880338f1e0662018c00300632f1c5f5401d8002007622c801d840600762db801d884600761e1801d97d6007600e8031862600c62968002803b000400ec117003b00ec00ec203003b273c00ec6d9003b108c00ec077003b025400ecbd3003b02ac00ec09d003b16dc00ec055003b0074018cbe700631bac34d401d97d600761ee801d97a600761c9801d808e007601a801d8b7a00760b4801d803a00c601580318f2e00c62b88031869600c65de8030801b080c006c2c9001b2f54006c037001b0034019c48f00671804019c033007b045c01ec48f007b2fac01ec03d008704ec021c12b00870134021cbf3008727142b8403d88b200f65ea803d806e00f6175819080670b24019cbd5006700dc019c48f00670014019c5b300670454019c7490067080c019c063006704dc019c04300670894019cbeb006700cc025403782461382006c00d09c100d6231807a801b0004006c117001b0014006c03d001b003401ac5b3006b045401ac749006b0b2401ac203006b014401ac6d9006b01dc01ac0c9006b00d401bc629006f017401bc03700c3125c030c48300c318fc030c5bd00c3018403cc1a500f301fc03ccbdf00f31d6403cc0790103049c5f94051822e01464e7803d800a00f62d9803d822a00f63a4803d859200f6101803d97d200f624d803d807a01460318051826e01460218051844a0146025805180662faa025c001009704dc025c4e100971b64025c04b00a3031c028c7ad0eb100f608b803d97d200f601e8051800a01462d98051822a01462708051810201463728051806e0146028808397ba020e16e808397e615c2028c11700a30004028c2c900a3080c028c49b00a31b64028c14d00a31b94028c6dd00a32f54028c08300a32bbc028c10500a30d0c028c7ef00a32e24028c05117bd020e08b80839086020e0fb811c810300cc5f5407f859201fe021807f80de01fe041805c807b2fac01ec92d007b2f9c01ec459007b045c01ec203007b038c01ec137032100ce4e28116801b045c006cbeb001b2714006c001001b045c006cbeb001b1384006c2c9001b2f54006c123001b111c006c5b3001b080c006c00d00672fcc019c101006713e4019c53900671b64019c69b006704dc019cbbd006703c4019c04900671844019c73d00672f4c019c19d00670484092400f823e0662006c117001b1384006c2c9001b2f54006c123001b111c006c5b3001b080c006cbeb001b15c4006c3dd001b1e6c006c42b001b2fa4006c92d001b126c006cbe7001b003c006c00d006720d4019c137006701bc019c043006703c4019c077006700f4019cbd3006700cc03fc5e500ff0384086400d89c20036164800d97aa0036091800d888e003607f800d81f20036101800d801a01fe5ee807f8bf201fe34d879c801b045c006cbeb001b15c4006c447001b16cc006c3dd001b10ac006c92d001b2f9c006cbb5001b1094006c79b001b2fa4006c4e1001b0b24006cbd5001b048c006c0ff001b080c006c2eb001b210c006c00d00ff14e403fc67300ff020403fc31f01650036270800d859200365ea800d82460036101800c80bb045c02ec07700bb18a40f5404b822e012e270804b826e012e41a804b84be012e052804b850a012e037804b80ee012e0f5804b83da012e3148670806f123c01bc001006f00dc025c13700970014025c2c90097080c025c07d00972fcc025c06300970174025c415009716cc025c1150097037c025c1ed009706a4025c1a100972d6c025c423009706c4025c45300972fa4025c0d7009700cc0254037800200de08b803797be00de02e80378db200de2d98037859200de1018037826e00de01b807f88362fa201bc117006f000401bc6d9006f04dc01bc0f1006f2f4c01bc88b006f0a4401bc415006f126c01bc0d3006f2d6c01bc09f006f1b3c01bcbeb006f0cd401bc03717cd018e08b806380ba018e20a8063800a018e2d98063822a018e16480638406018e2708063826e018e5b38063906a018e12f8063807a018e037806380ee018e031807f8c5201fe5f4807f97aa))) (q (q (ReplayFast.packedGroup 6 0x2fac022c04d008b0374022c0a7008b1cf4022c045012f000404bc077012f242c04bcbe9012f0b0404bc131012f0d0c5ec404597d601160268045812e011602380458086011602284b6812f0b0404bc09701630294058cbd50163001c058c03d01632f4c058c14901630984058c2250163149c058c0430163011c058cbeb01630134058cb8301631d24058c22f01631fa4058cbdd0163034c058c0450cb9025e0538097815a025e5f5809781ba025e02680978002025e03b80978e7a025e4858097812e2fa2056c5b7015b16b4056cbf3015b2fac056c04d015b10c408940a7814e02b606e8bea814f00b400540918252214a047c071014502365f0808d81be2faa01cc5ad00732fcc01ccbeb00732ce4054401f85821f6a00dcb7f003732845c04017802e006e5de8bea802f005c00dc01b003f002c01c401b97b2006e5ea801b802e006e108801b801a006e09b801b8582006e00f801b80ee006e046801b811e006e315801b8036024617386a0803f168c00fc1e1003f2fa400fc01f002900e65ec803997aa00e600b8039800600e601c809197e6024605380918162024602c8091970202465c48091812202b616280ad8e4602b656f80ad97a602b604c80ad8fb202b609180ad818602b2058c04d17d5029e05380b1809a2faa053cb43014f2f64053cbd5014f005c053c211014f04dc053c091014f2f4c053c53b014f2f9c053c0a701630b14058cb610163006c058c6eb016300dc34d401b896e006e2ef801b81b2006e02f801a814f032c053cb7d014f210c053c723014f02c4053c0a501f900e65ea8039974e00e605a8039967200e605e803988be00e634d80398d4200e601c80a7814e033604d80cd80ee033656f80cd8a0e033606680e9971203a62e680e9891e03a65e980e981ce002a05ecbd5017b2e9c05ec0470179039e105873081cb000c5ea40df978e037a071cbeb01c72f54071cbc70005037e10380df84160f92019c0330c69036e5ef80db8062036a016cbe1005b00b41f240d781ae0aa2058caef016302c406fc82101bd02c605880e397c2038e5e38bea81632b84058cbf1016300345ec40998e46026640c80998176026611280988003000405840d981b2045a00dc01b022d00e601c811681c314f408b40a78002029a06fc0010fa9030e061811681bb03d408b40d78d66045a032c065022d0276000809c81a70ed408b405980020162047c001011d033e06e8116819b039c08b40cb81d2045a051c00101450236000808c8183000406040c98356045a05fc5f3022d02f633581168053000401440b9916e045a05bc001042502ce0758116815f1b3408b40ab852e045a054c283022d0286000871481370004445409580021b62034c069022d024600087c681131ca408b40878dd2045a041c6b7022d020600085be80ff00042aa407b80021b7203cc4ab022d01c6314811680c7109408b4061937e045a02ec9b3022d014e4e1811680a326e408b404d938a045a025c623022d01263108116808f198c08b40438ca6045a01ec65f022d00ce369811680631ae408b402f80021782011c0010db5004e00086d8801f000436f400d97d60036160800d822e0036009800d8e920036006800f803a003e0078023826e008e05280238406008e5ea80238246008e00380238e46008e1308023844a008e3668023804600be08b802f97ba00be1da802f83261caa011c11700472364077401d822e0076007801d855e0076009801d85b200765f9801d97d600764e2801d975600765ea801d822e0076331801d8ca61ee2009c13700272fac009c11700270034009c52d0027080c009c01d00271c8c009c0f5002708dc009c02300272244009c5b70027170c009c3130025008e08b8023801a008e0078023938a008e2968023804600be5e9802f8e4600be07a802f846e00be038802f8c020cd2011c1170047197c5ea401d801e00760918bd4801f003c00ec02f003b2f7c00ec2af003b0074011c2030047008c018c315006300c45ea4023822e008e09b8023805e008e5ef8023855e008e00e8023801a008e5f580239786008e10180238e92008e011803381ca00ce2e8803380ee00ce0f58033912200ce142803381ea00ce08580338e46097a011c02f00472f7c011c00f00470abc418400f826e003e000800f822e003e006800f97d6003e4e2800f8dba003e011800f8346003e101800f805e003e5ef800f855e003e36c800f80ee003e00e800f9786003e448800f81ea003e391800f801e00ce05d803395de00ce5ea8033822e00ce5f58033978600ce4e28033806200ce18980338b5600ce3dc8bf2801f0004007c117001f0034007c01d001f2fac007cbc3001f2714007c6d9001f01dc007c02f001f2f7c007c2af001f080c007c891001f03d4007c723001f1b74007c023001f068c007c033001f0bec007c2d9001f2fcc007c841001f02bc007cbe7001f1ee4007cbe9001f1164007caef001f03a4007c053001d008e0008023822e008e1018023801a008e5f58023938a008e017802397be008e15780238db2008e0198023804600f603b803d803a00f65e1803d807a010e16c804385aa010e5f98043826e010e448804381ea010e14180438e46010e420804397ce010e05f8043823a010e231804397d2010e5c5804380a6010e303804382da0662019c1a90067) (ReplayFast.packedGroup 6 0x4e24d801383da004e14780138f1a004e18e80138e92004e0138013851a004e03080138e7a004e04a801387ba004e070801386fe004e0f2801382de004e0158013802600d6042803581aa00d63798035821e21b2013c083004f009c04d4033808a00ce0648033809a00ce56f80338fd200ce02c824c80531d24014cbbd00530b04014c1c5005306f4014c1c3005300a4019c04500670324019c22f006702642fe4029838600a60de8029838a00a65f4802980ea00a60a48029805e00a63a48029977a00a61608029893600a6007802993ba00a60eb802997e600a600d802985ba00a63fb8029817617f200cc00300332f8400ccbeb00332ef400cc2c100332a3c00cc0530033249c00cc02900330064019ca0d0067021c019c1d70067006c044403197d600c65de8031800600c65f08031806200ce54580388063000c018c5b517c100be52b802f863200be4308bd880072fac001cbbd0007000c5ea4019811e00660328018805b082c046401d8092028200dc723003713843ad401980e202da009c3f1002702cc062400f97d6003e3a3800f882e003e41585e4800b003c002c00500272f84009c00317a900161058005802600165ef8005803a00162da80048027006c009c0130033001c5ea401397d6004e02e8013837e004e0e1809a801f003c009cbc317d5003e097800f8026003e007801997d2006600e8019893600665f5801980ba00665de801997e20066071801997c200661648019841600660028019809e00665ef801985ba006603f801997e6006603b80199162006200ec01d005b2f84016c02d005f2f1c5f5402d803a00b65f0802d80062f5200ec02d003b2fc400ec5b7003b0074017cbdf005f00b4017cbf1005f0abc017c06d005f00bc018c2d50063016c293402f805a00be5f8802f803a00be5ef802f855e00be16a802f8a5a2faa016c01b005b00fc016cbbd17d5007600d801d806a00760038bd480272fac009c013003b00c400ec01b003b017400ec02d17a9004e00d801397aa004e00380138026007600e802f97e200be00d802f97aa00be003802f837e00be017803397d600ce01680338d4200ce5de8032805f01745f54013805e004a016c00700f500765ef801d805a007600e8bd8805b2f84016c02d00a32f1c5f5404b81720baa00dc0e300372f8400dc01b009704bc025c0630951006e00d804b8582012e0718be08037006c025cbf1009706fc025c1c900972fac025c05d00972ef4025c0e300972f84025c20b0097019c025cbf3009710d43a3401f83c2007e03b806e8037007c00dcbf30037006c025c72300971384025c04500972eac5f5401b81c6006e5f0801b8582006e0df801b8386006e028801b97d6006e025801b8626006e00d807997be01e60968079812601e610c807997a601e60da807981ae020200dc1bf0037070c00dc1c90037006c060404b80a2012e071804b97c2012e160804b85aa012e3a4804b97be012e057804b8062012e05d804b8292012e0408bd2803f038c00fcbe1003f0b7400f401b810e2f52002c00500370b5400dc2b30625003e5f5800f8386003e0e4800f80f2003e00d800f8096003e16a800f97be003e018800f85ba003e5f9800f968e003e0df800f886a003e3a1800f801e025e48280a28097038c5f0403f95c2011200dc0e300372f8400dc2c10037006c01fc20b0625006e071801b97c2006e160801b837e006e0e4801b8fb6006e2db801b97e6006e2898bf0801f00fc007c01b001f038c007cbe1001f0b3c007c1c3001f0724007c079001f082c007c48f001f16d4007c04f001f09b4007c067001f1d24007cbdf001f2fcc007c031001f012c007c00f012f025c5ea404b80ee012e02580a6812f025c058c225016100fe0e4803f837e00fe05a803f81c600fe05e803f818600fe5ef803f85aa00fe00f803f807e03365f980cd97e2144a061c2c10187030c066cbf3019b0b743ed40c38386030e0e480c380f2030e0df80c3818603365f880cd974e033602280cd8e46033604d80cd858203360438bd4818700c4061c2c1018700fc061c2df01870204061c03501872f4c061c0a50d7902f605e80c3800e2f5205ec0b5017b038c05ec0bd0187030c066cbdf019b070c066c1c9019b01e4066c1bf0135030e15780c385aa030e09780c384160c4a05ec0e3017b011405ecae1017b2fc405ec0bd01870b54061c2af0a4d02f65ef80bd97aa02f60038034816b038c5f0401b803602d60718be0803702d400dc1fd003707fc00dc0710037070c00dc1c9003701e400dc0bd003710dc00dca97003704bc00dc63700372dfc00dc01b01872f9c061c72301872fc4061c457018714e4061c4fd01872fcc061c36317d502f605a80bd806202f65ef80bd8b6a02f600280bd84da02f61088bd8816b01c405ac1c3016b072405ac0790045023e0e1808f8392023e0df808e8163038c058cbe101630194058c2d501b500de01e803797a600de0328037808600de0238037858a00de052803797b200de01b80b1827e02c65f880b184c202c62fe80b195ea02c613280b190361d6a056c0ad01630c4c058c00317a902b618980ad978e2faa01bc2c5006d00be0f8802e814f039c5e94097807a025e35a8097814a025e0038260808b011404bcbe1012f000c5ea4045808a025e0018bd4808b2f54022c0ad008b)) (q (ReplayFast.packedGroup 5 0x34009cbf1002704dc009c013002b2ef400ac211002b00fc00ac045002b013400ac723002b015c00ac7e1018d004e5ec8013826e004e003801397c2004e0078013855a004e00680138422004e03e801380222fca007c00f17bd00465f88011976200465ea801186aa0046305801180be00463918011817e1a6a007c00d001f005c5f8400d97b20036003800d801a2f82001cbab0005001e5f58007978e0392000c00117d5000e026800380160082000cbbd00030344000c00f0003001c000cbbd00030004001c02d00070b04001c0ad0007000c008c01d00231d24008cbd300230524008c01100272f64009c00d00270134009c013002b185400ac083002b116c00acadf0bbd004e0a480138046004e44780138f5a004e0048013844a004e145876880230114008c04d002314bc008cadf0023029404d400f800e003e5de800f801e00462da8011808a004601c8011809a004656f80118f8600460418022800f2ef4003c1c5000f06f4003c0070023003c008c5ad00232fcc008c04d0f71003e5f0800f80822f62003cbbd000f0344003cbbd000f0b04003c02d000f02b4003c749000f001c007c2dd001f005c5ee40078386001e0de8007838a001e5f98007967203ca001c1cb00070774001c49100070054001cbe9000714bc001c0a5013900065f5800180060006024800197aa000601e800080072f54001cbeb0007001c001c92d0007000c007cbe1001f2f4c007c149001f00bc007c02d001f2ef4007c2c1001f00c4007c30b001f02b4007c019001f2fa4007c075001f003c008c291002300a4008c0ab0023004c008c73900231d04008c3f500230244008c025002300ac008cbd90023066c008c0a50023027c008c0110037117c00dc01b004f01cc5ee401b97d2006e02a801b83da006e045801b86f2006e1bd801b80760d72009c1d500270134506400f97a6003e001800f97c2003e0a4800f805e003e00c800f97d2003e03a800f97d6003e003800f925a003e5de800f8582003e016800f8062003e056800f8e92003e019800f8936003e0f6800f8f1a003e147800f819e003e083800f80ca009a003c003000f2f84003cbd3000f0524003c02f000f00b4003cbeb000f2ef4003c2c1000f00c4003c0ad000f2f9c003cbd5000f0064003cbe9000f01d4003c029000f00cc003c49b000f003c003c1ed000f1e34003c28f000f004c003c0a5000f001c00dc0430037021c00dc04700371df400dc3bd0035004e5f58013977a004e001801397c2004e1608013805a004e0188013815a004e5e980138292004e017801397ce004e5ea80138032004e5f4801380ea004e01480138066) (ReplayFast.packedGroup 4 0x5f58001809a0006006800197e200065ec8001801600065ee8001800e00065f08001801e000616280018e2600065f980019762000600080038006001609b80058ab6001603b800580de0016002800980d22f4a001c00100072f64001c00700072f84001c2110007002c001cbdd00070034001cbf10007003c001c5b5000709b4001cbdf00070b14001c7130007000c5f9400597b2001609f8005801a00165f88005801600165ee8005800e00165f08005801e001616280058e2600165f980059762001610880058b6a001618980058e9200160028009814a00260048011844a00461328011832a00460258011806e2f52000cbd90003002c000cbdd0003001c000cbe100030034000cbf10003003c000c2c500030844000c5b5000309b4000cbdf000304dc000c48f00030b9c000c001003d003e5de800f807e003e022800f8e46003e2ba800f826e003e160800f97be003e000801480172f64005c00d00172fc4005c00700172f84005c00f00170ab4005c01300170044005c04d00172ef4005c00b002f011400bc0a9002f032c00bc2e7002f01ec035401197b2004609b8011801a00465ec8011800e00465f08011842200460078011855a004603e801180222fca009c00700272f84009c00f00270ab4009cbd90027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000001000000110001010000000000020001000000000120200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000001000000110001010000000000020001000000000120200001000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000001000000110001010000000000020001000000000120200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 53, 56, 96, 113, 160, 168, 184, 188, 216, 253] 0x2000000001000000110001010000000000020001000000000120200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j8.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 108 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 43 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

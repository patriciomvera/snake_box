import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x19a32462845)) (.fork (leaf 0xd219c31827) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1f21e434859) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1a624c29813)) (.fork (leaf 0x1622bc5588f) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1e234464851)) (.fork (leaf 0xfe1c43784f) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1ca2d452885) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x18a29444885) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb255d2b8)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1b63346584b)) (.fork (leaf 0xde1ac3184b) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d87d)) (.fork (leaf 0x1c230450899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee39c718c7)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1f23a43c869)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c236464899)) (.fork (leaf 0x1ea1f43a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xc3)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc58871)) (.fork (leaf 0x1962ac4788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1131c7)) (.fork (leaf 0xe21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xa213424845)) (.fork (leaf 0x1822c454891) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x129822))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023fc708c1)) (.fork (leaf 0x1d22a4538a5) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19226444887) (leaf 0x114621440))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xb7d68236)) (leaf 0x1fa3045e8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21b42682d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x15a29451885) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1fe3dc5f8b7)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x9211404805)) (.fork (leaf 0x1622b45588d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xc357f2fc)) (leaf 0x1822f450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 5 4 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023e4748d9)) (.fork (leaf 0x13225c4a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1c237450861)) (.fork (leaf 0xfe1f43d85b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x15229c14827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ba35469895)) (.fork (leaf 0xe21bc36869) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x16e2a453827) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12e23c43883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xb4d622c2)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f47a87d)) (.fork (leaf 0x1c629c51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1d239c648a9)) (.fork (leaf 0xfe1dc3785f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1d232454889)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1a625c4a893) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xc057923a)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 1 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 4 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1d21c434849) (leaf 0x123896))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17626c4581b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10817b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1aa34c2a853)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1b235c64899)) (.fork (leaf 0xfa1e43a855) (leaf 0x12a824))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x42004)) (.fork (leaf 0x1622a452829) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x19226444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x11c888)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1c43786b) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x12622c42883) (leaf 0x133836))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x2023fc788ef)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xf21dc3a869) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b45282d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x126645274))) (.fork (.fork (leaf 0xda19431825) (leaf 0xc6d8630a)) (leaf 0x400608be1782c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 6 4 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1aa33462885)) (.fork (leaf 0xee19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc74879)) (.fork (leaf 0x16e25c43817) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc21741081d)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1b634c49853)) (.fork (leaf 0x10416f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15229c51827) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3105208c11021441004) (leaf 0x134838))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11a884)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba334658c5)) (.fork (leaf 0xd618c2582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c62cc528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x105603262))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x19231444885)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f236464899)) (.fork (leaf 0x108175) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15422805) (leaf 0xf3)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23a458871)) (.fork (leaf 0x19a2b446885) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xbe57523a)) (leaf 0x1822fc5e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 4 1 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1d2364688c9)) (.fork (leaf 0xf21c434849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1da394718c5)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf21a42c849)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee35c69897)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x2023f4788c1)) (.fork (leaf 0x1d22a453889) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1922a444885) (leaf 0x115623444))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb956b2d4)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2a452885) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1e23a454869)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1a2334648c5)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3846e8db)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x9a11406805)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a25449885) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd219431845) (leaf 0xc4581300)) (leaf 0x20230458841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 2 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x1ae32463847)) (.fork (leaf 0x1d21e434867) (leaf 0x122814))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1b22844c895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d639471863)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfa1d41e835)) (.fork (leaf 0x1822c4568a9) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1b235c698c7)) (.fork (leaf 0xe21b434851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16e29c51827) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18e25c47887) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xb6d662ca)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1822f4588ad)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c698cb)) (.fork (leaf 0xf21dc2b837) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x109145) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1762ac5182b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a626c4b893) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11e88c)) (leaf 0x2023045f841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 1 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1b435863) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1181fb)) (.fork (leaf 0x1be2844f88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c718a7)) (.fork (leaf 0xfa1d43685d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ca38c32863)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ea1e43a835) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x5b036)) (.fork (leaf 0x1d22c454829) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x114a27)) (.fork (leaf 0x15623c45883) (leaf 0x13783e))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xbbd702de)) (leaf 0x1fe3045f89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1c437867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14621441803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb0559232)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1f21e43b859) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x15e23c1780f)) (.fork (leaf 0x1da2c45682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x16e27c4c897) (leaf 0x128649276))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x120810)) (leaf 0x400608be1782e0580a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 0 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ca32462885)) (.fork (leaf 0xde19c31847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1ae2644b817) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x116a2b)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1de2c45788f) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1b635c69853)) (.fork (leaf 0x1de1fc3886f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x10f1a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3105209411821441004) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xb355f2bc)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1d63346584b)) (.fork (leaf 0xf61ac3184b) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1c629c528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13225444885)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23846c859)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x6604c)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b474871)) (.fork (leaf 0x19a23445885) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x11d80a)) (leaf 0x1171bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1d2324638c5)) (.fork (leaf 0xf21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3605009912c25044018) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1d2394718a5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xc216428849)) (leaf 0x1e230458891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1d22c4548a7) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19226444885) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xb85692d0)) (leaf 0x1fa3045e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1da1c43682d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3745e87d)) (.fork (leaf 0x16a29451885) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23c474869)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0x1fa3ec5e8bb)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x3a05406805)) (.fork (leaf 0x1622b45582d) (leaf 0x173ee05be)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13225449885) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xc3d802fe)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 2 3 (by decide))⟩,(up h 94 [96, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433849) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1422644b889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x20238450861)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1da2b43682d)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ea35469895)) (.fork (leaf 0xe21bc34851) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x18e23c43883) (leaf 0x13583a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb5d642c6)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x12589a))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x2023f46e87d)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x107607262))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1622b4548a5)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x103145) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1d62b45582b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1a625449883) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xc157b2f4)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [22, 54, 86, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 1 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x14227c4b88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1fa1f43d875) (leaf 0x130830))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1b634c2d853)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1f23846c8d5)) (.fork (leaf 0xf21d432835) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x4e01c)) (.fork (leaf 0x1d22c454889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x13623c4688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xbb56f238)) (leaf 0x1822fc5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3582f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1ca2a452885) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1161e9)) (.fork (leaf 0x11621441803) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x119802)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1f21e43b875) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12223c0880f)) (.fork (leaf 0x1da2c45688d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16e2644b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xea19431825) (leaf 0xc7d8830e)) (leaf 0x400608be1782e058040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 3 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 0 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 6 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x19a31442845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xccd92242))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23d474879)) (.fork (leaf 0x114197) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c50861)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1c228430821)) (.fork (leaf 0x17e2bc5388f) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ba354698c5)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e2a453887) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xb4561234)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1c43686b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1c62ac538a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1ec3783f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x19a31446885)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b23244c859)) (.fork (leaf 0xfe1e43b857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x7f07e)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422444788d) (leaf 0x11e635468))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xbf57723a)) (leaf 0x1822fc5e841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1d21e438869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17626c4981b) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea394718a5)) (.fork (leaf 0x102a03) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xc21742884d)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x2023e4788c1)) (.fork (leaf 0x1622a452889) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1922a44c889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xba56d2d8)) (leaf 0x1822fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x15a2a452825) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1f23a464869)) (.fork (leaf 0x12621c42883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1fa3b46e8cd)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x106a0b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xd212414809)) (.fork (leaf 0x1622b45288d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa2644a885) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xc5d84306)) (leaf 0x400608bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 2 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 2 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x19231c43847)) (.fork (leaf 0xf21c434865) (leaf 0xd0599244))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe218428849) (leaf 0x820fc1e83b)) (.fork (leaf 0x1822c456891) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1b235c69897)) (.fork (leaf 0x1e21c436851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10113f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13222443885) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x11b886)) (leaf 0x1fa2f45d83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1c43684d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x15229451885) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f23a472869)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2fc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1dc33857) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10a20c02803)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xc257d23c)) (leaf 0x1822f458841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 5 2 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac3182b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822844f899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1de39c718c7)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1d638c35863)) (leaf 0x16e2cc51833)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d432835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x60040)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23bc74871)) (.fork (leaf 0x15626c4788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1ca2b452885) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1f63bc758e3)) (.fork (leaf 0x113183) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb155b2b4)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1f21e43a869) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3a06c0a813)) (.fork (leaf 0x1da2b45282d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1161f7)) (.fork (leaf 0x16e2644b887) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xc958b240)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1aa32462885)) (.fork (leaf 0xee1bc33863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16e2644b817) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe37c6785f)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622bc5388f) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1c43782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3483905a0ac15029451024) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3105209411822042804) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1d63346588b)) (.fork (leaf 0xde1ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1822844c821) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x131832))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1fe3bc3f86f)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23846c899)) (.fork (leaf 0xea1942a835) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13422805) (leaf 0x64048)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4748b1)) (.fork (leaf 0x15a23445885) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc216428821) (leaf 0xbdd742e6)) (leaf 0x37c3f85f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 114, 18] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [55, 63, 119, 127] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 3 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1151c7)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d2394718c5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe218428811) (leaf 0x19231c24847)) (leaf 0x1e2304588a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1be35c69897)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1622a453889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15226444885) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xb8569236)) (leaf 0x1fa3045e8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1de33c6588f)) (.fork (leaf 0x1da1c43684d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x15a29451825) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1822fc5e8bb)) (leaf 0x1ee2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xce12423807) (leaf 0x11221404805)) (.fork (leaf 0x1da2c4568ab) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a62cc49883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xc3d8023c)) (leaf 0x2023045e841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 5 5 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x19e32463847)) (.fork (leaf 0xe21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1b22644b895) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c234450861)) (.fork (leaf 0xfe1f43d83b) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xc214426849) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc36851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1ce2a453827) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14e23c43883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xb55632c4)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0x12581a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f47687d)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1f23c4748e5)) (.fork (leaf 0xfe1dc3783f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1c236450899)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21dc33857) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x102145) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762b45582b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1a626c4a893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc0d7a2f2)) (leaf 0x1822fc58841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 1 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x360680c918c31044048)) (.fork (leaf 0xf21a424829) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1de3a4738e3)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ae34c2b853)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1e43a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x4c018)) (.fork (leaf 0x1d22a452829) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3c4778af)) (.fork (leaf 0x11e23445883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xbad6e238)) (leaf 0x1fe3045f8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1a233464891)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16a2a452825) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1101e9)) (.fork (leaf 0x14622c42883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023fc7c8f7)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3846e85d)) (.fork (leaf 0xf21dc3a859) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2c45682d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1aa2d44a885) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea19431845) (leaf 0xc758730c)) (leaf 0x400608be1782e050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 3 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 6 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ca33462885)) (.fork (leaf 0xce18c23827) (leaf 0x121892))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23d4748d9)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1c237c6c861)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x18228420821)) (.fork (leaf 0x1de2bc5588f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x10616f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb3d60234)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004804) (leaf 0x1da344668c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x1c629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfe1ec3785f) (leaf 0x105603404))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x15a29446885)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f236464859)) (.fork (leaf 0xfe1e43b867) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x7c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e234458871)) (.fork (leaf 0x19e23c4580f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xbed7623a)) (leaf 0x1822fc5e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [16, 32, 80, 96] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [2, 8, 12, 20, 36, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 4 2 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf21c434829) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17627c4d81b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1da394718a5)) (.fork (leaf 0x10117b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x19a32c2684b)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x2023f4708c1)) (.fork (leaf 0x1d22a453829) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b45686d)) (.fork (leaf 0x15226448889) (leaf 0x13683c))) (.fork (.fork (leaf 0x10c15f) (leaf 0xb9d6c2d6)) (leaf 0x1fe3045f8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1942682d) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1f23a4648a9)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1f23a46c8c9)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x105177) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x19216424809) (leaf 0x11e21c07807)) (.fork (leaf 0x17a2b45582d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2644a885) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc4d82302)) (leaf 0x20230450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 2 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1ce32463887)) (.fork (leaf 0xd219c24829) (leaf 0x122894))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1b22844c889) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e21c436869) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x18e29c47887) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x11b806)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43282d) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d47687d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x108609264))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1fa3b45e8ad)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ee1e43b837) (leaf 0x12c828))) (.fork (.fork (leaf 0x10c145) (leaf 0x1201c02803)) (.fork (leaf 0x1762ac4582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x139842))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc1d7c23c)) (leaf 0x1822f4588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 5 1 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x19e3346584b)) (.fork (leaf 0xf61b435863) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ce38c33863)) (leaf 0x16e2cc51893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235464899)) (.fork (leaf 0xfa1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5d03a)) (.fork (leaf 0x1d22a444829) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23bc748b1)) (.fork (leaf 0x19623c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xbc571238)) (leaf 0x1fe3045f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1c234466851)) (.fork (leaf 0xe21bc3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x16a2b452825) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3043085109211421841802) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xf21d434859) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x19e23c2780f)) (.fork (leaf 0x15a2944682d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1141f7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x120890)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 3 4 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x19231442845)) (.fork (leaf 0xde19c31827) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1f23dc748d9)) (.fork (leaf 0x16e27c4b817) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x820f41081d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ae34c49853)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d638c658ab)) (.fork (leaf 0x3105209411021441004) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11a804)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x19a32c4584b)) (.fork (leaf 0xf61ac3182b) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1f23c4748e7)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x104e02262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x15229444885)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1c23644c859)) (.fork (leaf 0x102175) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x73)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23a4688b1)) (.fork (leaf 0x19a2b44688b) (leaf 0x138840))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x11d88a)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1d2364648c5)) (.fork (leaf 0xd219424829) (leaf 0xd259d244))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe21a428849)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1622a453829) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13222442809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xb8d6a2d2)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b43284d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x2023f4608bd)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee19c2b837) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5a09406805)) (.fork (leaf 0x1da2b4558a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fe3e47b877)) (.fork (leaf 0x16a2644a893) (leaf 0x13a844))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xc458123c)) (leaf 0x1822c450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(prev h 2 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [94, 96, 126, 128] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 5 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1ae32463887)) (.fork (leaf 0xf21a433829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22844c897) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1e2304588af) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e21c437851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16e29c51887) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14e25c47887) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xb65652c8)) (leaf 0x1fa3045e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1c436865) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1c62cc51883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1e23a4588a9)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ee1e43b867) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x107145) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x11e80c)) (leaf 0x1822fc50841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 1 6 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a424829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1d239c718c7)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1f23643c859)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d42a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x54028)) (.fork (leaf 0x1622a444829) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15623c4688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xbbd70238)) (leaf 0x1fe3045f8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e2384688cd)) (.fork (leaf 0x1de1c43786b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16a2b452885) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x14624c42883) (leaf 0x10c611420))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x119882)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1fa3746685d)) (.fork (leaf 0xf21dc34859) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1622b44682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13225c49817) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc8589310)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(inc h 3 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 0 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21c434867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23d46c879)) (.fork (leaf 0x1422644b895) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237468861)) (.fork (leaf 0xfe1f43d86b) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1c628c31823)) (.fork (leaf 0x1de2bc5388f) (leaf 0x158900))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x10a16f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12e23c44887) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb45612c0)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104109) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43584d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x106605262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1b23244c889)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1e43b837) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1762b45588b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1a22844888f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xbfd7823a)) (leaf 0x1822fc588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 1 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 1 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 4 4 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21a424829) (leaf 0x123816))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x104a07) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xe21b42884d)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1e43a865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x2023c4708c1)) (.fork (leaf 0x1d22c4548a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x15226444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x11c808)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1c2344668c9)) (.fork (leaf 0x1da1f43682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x16a2a452885) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a454869)) (.fork (leaf 0x14621c42883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023e4788e9)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x10c177) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11e22c0780b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23dc5b877)) (.fork (leaf 0x13225442815) (leaf 0x125e44274))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc6585308)) (leaf 0x400608be1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xe21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214424811) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1e2304588ad) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e21c434851) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023fc788c1)) (.fork (leaf 0x1622a4538a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3c47686d)) (.fork (leaf 0x15226444887) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xb7567236)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1c43682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1d2394648a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1fa3d45e8b5)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1dc33837) (leaf 0xf35df258))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x5209404805)) (.fork (leaf 0x1622b4558a5) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc2d7e23c)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 2 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1b63346588b)) (.fork (leaf 0xf61bc35863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1822844c891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1de39c718a7)) (.fork (leaf 0x1fa1f43685d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf21d434865)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18a19424845) (leaf 0x43)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e23bc688b1)) (.fork (leaf 0x19626c4788b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e2384688c9)) (.fork (leaf 0x1de1c437867) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x15a29442825) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x115183) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1f21e43a859) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x6a0cc0a813)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1181f7)) (.fork (leaf 0x13225c43817) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xc9d8c240)) (leaf 0x19a32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [9, 10, 25, 26] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x4360868d2680230414008cc650023004409f4105818a0416082814680230414008c011187d03160a680c5818a3082082c0c5020b0414612414d9832053660d809d956a027604e814d956205362f78ab2828f30ec0a3cc4518990316062814782863042062c0c5028f042460040c580ca03160628bf080cb0514032c06517bd05165eb814597b201de03b8ab4801f0504007c00f195d050665081418222328a007c00f028300440a0c105028332740a0cc8f028331140a0c141028b313c0a2cc3d028b30fc0a2cc31028b308c0a2cc1b028b183c559414182160506007814180ca050606281418212050608281418286050664e8141988a050664f814199120506635814198f205066318141828205165ef814597e205160a281479802051e6088c24828b01940a2c0c5028b04240a2c143028b32340a2cc63028b31940a2cc53028b31340a2cc3b028b05040a2cbdf028b2fc40a2cc01028b30440a2cc21028b30640a2c0c1156905066298141991a05065eb814181862ad2007c10b001f003c645410b98fa042e0858c7e801f003c0a0cc6b18f504fe6228c4e80230414008c01118510416082813f8286304a082c105027f04246014105818a041609f8bf2801f019400740c580ca03160828be080cb0194062c1071799019603280c5802a031609e80c5976e03165dc80c5975e03165d880c5974203165c680c5970e03165718b88801f003c062c105018b04fc062c011018b050c062c109018b31a4062cc45018b313c062cc67018b314c062cbe1018b2fcc062cc03018b304c062cc29018b30fc062cc23018b3094062cc19018b3044062cc01018b2fc4062cbdf018b2f5c062c0c515690046008814182863052008c011028304246024011827e00460088bf4827f041409fc14717c90416082813f820e2f3a082c065020b05145de4065802a01960a08ba2802b2e6c00ac1051739003e0078015988a3142007c015001f051c007c011001f050c007c109001f041c007c141001f3104007cc43001f30bc007cc31001f0194007cbcf001f2f94007cbf5001f3014007cc15001f309c007cc29001f306c007cc13001f300c007cbf3001f2f84007cbcd001f003c09fcba3027f2edc09fcbb1027f1844559400f9736003e0078b9c80cb0514032c14100cb2eec032cbbd00cb2ec4032cba300cb01945ce4015827e00560a18015821200560088015828e00560838015828a00560a08015827a00566158015985a005660c8015982a0056602801597ea00565f1801597ca00565eb8015979e00565dd8015977a00565d78015974a005600a814d970e2e320a3c107028f05345e84107978a041e0838bc6827f050c09fc13f182d050e60481438006302a09fc109027f04fc603410997f204260848bfa827f004409fc13f17ed00460a88011829a00465f3801197d200465eb801197a200465e2801180222f1a09fc13f028705445f5413f828604fe09f8bd48287051c0a1c1431785051e0a78147828e2eb20a7c159029f053c5cc41599e3e056678e8b8482a304fc0a8c14d17a504fe0a1813f827e2f020a1c1470287050c5d54147829e051e0a38b96829f3c740a7cf1b1705053609f814d828a2efa09fc143027f04fc5d44143828e050e0a18b94828f3c6c0a3cf191701051609f814582822e9a09fc143027f04fc5c941439e32050e78b8b7e828304fc0a0c13d172104fe78b813f9e2a2df209ecf15027b3c4c5bd41399dd204e65638ee68017002c6f241358016378a093c00b1bc104960058dde82433774005cabf1bb50026004800b967a002a08fc009023f2cec00540078012001e59c800a800b0014003cb35000d0476002811d9666001a08bc005022f2cc4003411180120446587800a80070014001cb01000d0006000800395f6000a086c001021b2be4001410b8002042e57b800282130004084caf50005041e000810795de000a082c001020b2bac00141039592040e5608ad882032b1c080cabf15ad03fe56080ff95922b5207ecabf01fb2b1c56940fb9306002a07cc981001503de4bf800a81d725f400540e992f6002a073c979001503964bb800a81c7250c00540e19282002a06fc93f0015037649d800a81b724d400540b99266002a058c92b001502be494800a815b249c00540ab923e002a052c8db000d028646a8006812722a40034091914e001a047c8a5000d023642f800281171c3400140898ca2002a043c64f00150216326800a810718ec00140818bba001a03fc5db000d01f62eb800680f7175400340798ba6001a036c5d1000d01ae2cc800280d3165c00140678b22000a032c58f0005018e223800880c3110c004405f887e002202ec43d0011016e205800880b3101c0044057880a002202ac4030011014e200800880a30ffc004404f87f60022026c3f70011012e1fa800880930fb4004404787d60022021c3e9001101061f38008807f0dc4002403d86de001201dc369000900e61a78004806f0d2c002403586920012019c343000900c61a08004805f0cfc002402d866a0012015c00500570cbc0034029800a00a61968006804f0014013c32b000d009600280258652001a011c00500470c9c00340218616000200fc1b90001007607e8008803703ec004401981f2002200bc0910009004e04480048023016c000400f806a0002006c02b0001) (q (ReplayFast.packedGroup 6 0x2ad418cce8906330e1474343119d5e0c460038eb0861f3b04187c2f11d7d0c36763830d80123b22184cefd06133bfc184c309061728bc55d43099dfe0c261318efc860f3bac183c9d51dd90c161c18305870a29aa181c1010607082c181c4130945023e50a808f811e20ba14fc5e501fd033e10581a6808f1284023c4a5008f011c067c113053d00b655a802d81a600b6067802d95fa00b61e5802d879e00b6017802d805a0c0e01f80fc86032adc180c719052900ae6f3802b900237a2014c265019d009655a8025805600960148025804a0c0612882d4849f093c0d842ff8ee22ae2098c00501fd045608a81318262082a17ecf091e150bee77882fb83663bca155cacd055708f4155c2e505572af4155c7c1055509161228aba85f3188455942c395620b0e2c682c38c420b0e03f82c285cb0b9456642f7985e0bde3018c3085eb000c07f404f894a013e02784a085e7330c179c69119890bc621882f192da2b0a176cac505db2154176cb6910a50bae1bb82eb86fa03f2174c39705a50b9e2c18ab085cb279416f42e394020b7a170c10702890aee55a82bb80de0aea16fca8b15990b761b083ca83bf20240ef42db9bce0b6e4068de885b30c7416cc39705b30d4c1e942d5956a0b5614982d485af2ad416bc35905af0adc16ac0fd05ab025c06a42d386a60f32157c3cf055f0f2c157c359052d0ab615782ac85a30c74168c2b707950b3e55d82cf85260b3e07e82cf839a08fa166c19d09490b2e04b82cb813e0a5a164cab5059308dc164c0d30593027c14942c58bea0b0e30080fe857f279454742bd80e20aee04c8236856f0d4c15bc35905250ad65468acc8563278c50c42af958a0abe5a6885a855b215456242a9950e2b32151c2370547026455840b5956a02d604b80b5816a0352147c61f15650a36147828c85431294150c4a10543017c14fc04f02010a7625c829d896629b214dc96f0537258c25442998f560a663d9829995760a660e18ab8852f0e3414bc39301f90a5655b82958b5a0a564b586bc836310a40d8c1b115850a4e0598293817603f2148c8c3052306cc50c413b829204ee09d810082cb2af40b2c1650fe50a3e145828f8f5a2aea142c285051f0a54147cabd051b1ed455c428780ea033a141c8b1050722ec07f4281957a0a06078828184b60a9a13dc79304eb1eac3f94273957609ce129824284db0be4562426982ae0402133cab304cf16b4133c8c90c39098e51382638a462b32130c5ad0d7d0976566825d8f5609765188a8a84b306cc12cc4cf1435036606c8ab484af189c559421f843e2ae2127c667156d092e1218aba84832adc120c12b048304bc120cab10483168c35e423d959a08f654e823d93ca08f63d98a8a84730adc17c4237819e2ad211ac27d046b09c411ac27f046b2b3411acabb046b28945454233959a08ce51282338f5608ce54b8a8a843b087455c4231936a08c64db8102837b1a1c0de422f8e3e1fb2116c7ff0b0508ae18a84a08453117c250422793a6089e5528a12844b2a6c0a842239586088e3ff82238b52088e4b5822390de20aa10bc2171cd9088610b8e6e8437085c7384215842a3af210bce69042f047473542159d6e085608f8eb883b71b440ed41f983f23a02109c1f91d0508460fc8e84841f3a44107c39f1d25083676b820d890a3b62105c479041711c408042078f561fd2102c78b1575080e1118ab883d72b340f5c56103d707ac101c4790201080618b83ce83ff2af40ffca9d03ff1ecc3fa4159954e05620aac69102ab055455c41fb91d207ee47780fe83f339f40fcc0051cfd07de55b81f78b4607de32e86c483eb19043f641ed84fa0aca0f5c56103d7017c2b241e98f4a07a63d081e98f2e07a60fe81e983862aea0f1c8f103c3269c53341df93a2077e47a889683bb2a2456641db8d96040a0ecc8c303af23240ebc8cf03af2b0c0eac31d0795029656680a5950a02960528a8a83a7016408041bb915606ea0dfc429037d06ee56681bb952206ee45a81ba83a326a40e8c463158903ce0798ab4838f12a40e3cb2f0945070647c80fe837f0c7425141bd8d1e040a0ddc0ff037723e40dcca23151106de4a781b792b6040a0dac271036b0a2c0b141b393de06ce4f381b3957206ce2728acc836310ac0d8c42d03632adc0d8c5ad0d7906be33581af8cb2040a0d6c515035b28cc56641a982f206a60c08100834f159c56641a386b6068e1aa80fc833717ac30e4199957a06660b287ec81eb03c407ac0f5032f1fb455e41919e223c82000c0011c95063e0008e48831b0004723418b80023912086c10d1a6506260868d30830f04346974185821a34b20bec10d1a55003e0078cc082830504656417b828232aa0bbc141195105d60a08ca68217042c64441738216321a0b8c10b190905be0858c828023004463c4105820a3182062c0c5187105360a68c1e8287050c607410982122ffa032c06517dd05160a28bdc820f041c5e54015802a2e8209ec13d171d05b609e8b8c82d73c4c5bc4169959227e20b3cac1103d05963218ab282c71fd455e416184422ae20aec31d02bb117c250415b813a056e04c815b8c3a056e2d28ab082b3274c509415193ca2852017c3cb005f00bc1e7414f8d12053e3498102828f274c0a3c9d503f904fe23b813f88fe0402000ce4100030004721410d9a4a) (ReplayFast.packedGroup 6 0x8b61168ab081b7284c06dc0db14310d3e173834f8ffe2b121a3c31d158508b62d2822c840724041a340398072080a1a6cab7069b168c199434b87a20d2e59283ce840f081c55d4349802e0d260098218868f23fc07f43459c3e0d164208e1c863f0c7418fc42f09410c6628783198a320c6656683198f562aea16ec3170059026e18e82dc808b011404dc3991561025604a809b813603f2188cdeb1bf106166f58dfc824b06140924121830a048210bcd5d042d04260848d4883af338467d4173996e3322083c10702e5019646181d6802b005403240c5802a0312185c01506150c3e3e389fe861b2414411410593722082062c0c502090c2e0628c5c80cb019462c4307860e3c1209ccedd0271085610a8ed48423084418540019c56000217dce071c35002e0058df284f30bec13c43099aaa35b2086cd0b021905f6685817c801f003c6794171801e33c2082c10502e101960328c488427084c184430b84263a720fcc1f91d290c260fc8e9880cb019461a40c580ca0312183cefb061104e67718138842b3aa410a42119cae0842000ce3d0001063e71c818e831b38d40c6418b9c66062a005cdd9001504d66ea8134824f373c09341259b9a0492090cdc9024109e66d3827884ab368c12a41899b3e06220c3cd9b030d06166cc818485f736141b242e19b020d9a110cd7d06d1086e6bc8372842f35d41ba410d9a4204320becd23021905ee68f817c829b346c0a641439a2a050a084cd11021105de64c817a82eb325c0bb4173992605d20b8cc7702e505be63a8170820f31bc0b740c5818a041a00ac01505c10646786819082730bec09cc139060d08561868215861e085610a82179d5a0c42108c2110691084e109834a83f307e418c421184360842109c221042507e610b81f88437086c73d4221844239e210bc2171ced086e1a2821a84430c7c11042178616085a1a2ce5d06990c7e72d834e8617396418f427986b60d1212ac35d06a106261af8356830f0dc41b7418584aa09e2086c10d068d05f60c4836a829b061c1b64143830a0de2084c17d06f501960a6806582860196032810884c7098c185433586c60cd619a8ac285870b0c55942d786a60b5a194c329156d09ee22e837e8483046412041df84f62af208bc11703bd0596078816483eb07d455e4247848e2aea10cc21915710f762b08acc87b71fcc55e43d98fde2af2177c2ef15850f5e5428acc87a71db455c43c78f1a2aea1e2c77315710f0e4178ac28783158c566423f847e2aea1dfc56915990ef6003893082d306cc0b443b78d862ada153c2a715790ed635f8ab687671b1455b43af8d7a2ada1d6c6c1156d0eae2c68ab08753162455840d381a62ad21d3c61d1565035606a8ab481af035c55a433d822e0cf2068c0d115690e963118ab2874720b456143a190562b0a1cfc1c9073f1ce455c408595760216042839f810e1e321cec1f715650dfe1bf854087370c5c25043998b4e2aca1cac9e1142906b613181ad835a2aea1c7c117112d0e2e138838b84fa0e2e55d838b944a2b321c3c3170795005600a8bb486f734d469c43799a6a34ea1bacd891b150dce6c48d8c84ab09546d7437184aa36c213cc2791b790dbe13c8dbe863f0c7c731431986323a2a1b6cd351a790dae69a8d3e86d336246c743679b1236421b2cd891b250d7e12a8db286bb09546da435b84aa36da1abc2791b810d4613c8dc2869f0c7c732434d863e399a1a5c3191d190d2618c8e8e86230c4475a430f861e3b12186c30d1d990d1e69a8d40868b09e46e2430986123c02008c011197d0c1e1838eee85f70bec77a400f801e33621a1c6d506871b340814341821e0d060918100867f230c50c433b8ae60cee2b78ad084870a4c121433989820ce62598a12826719bc099cab102650cde04f81fc866b23345594333956e0cce4b183338e461af2151cab5054701dc151c5c905450cc62d18ab0865f16ac197c59f15a10cb60de832d82060cb632e86c081bf037c081432b92c60cae4b784a086531af4194c6c50653253c194c0850205075607881d4864f03e4081407d80fa0812191c09701f909fe0958ab082db161c558416b84fe05ae3e08ab8828b2ae40a2c103028b06f40a2c73b0ee502fe47880bf952a29aa05acab5016b02d405fc0d5017f02fc07e4141838605060e78141957205064f2813d837a1dca085c2971599041e6228c4a801f003c008c14100230044083c0c5020f0534083c143020f0424083c065020f0514083c10702170054085cbb502172ec4085c10b027b2adc09ec13d02d72ac40b5c045175d04f6008813d818a04f60a6813d828604f6084813d80ca04f60a2813d820e04f600a813d976a04f65d8813d956604f62d38bae82170044085c0c502170534085c14302170424085c06502170514085c10702170054085cbb502172ec4085cbaf021716bc55940118022042e082810b988a312a008c0110217326c085c173021731ac63b4015802a042e09e810b82d6042e5bb810b96ea042e0b6810b970e042e56e8b888023042c008cc6b0021095612a832395760c8e6d583238f3a36b212acdab04ab09546d64279864609e655d8279864e09e655e82799b7609e613c8db886470c8c194cacd065336ec194c7bf1b710c9e6dd8327851a36e2191cdbb06470a146dc431f9cbe0c7e08b8e608633))) (q (q (ReplayFast.packedGroup 6 0x3a623280e9959a03a60a880e986de03a655b811881572acc055c4650157096c055c2a7015702ac074c7e701d30464074cab701d30dbc12040ab84b602ae15380ab83b202ae55980ab823202ae13880ab957602ae3cb80ab871602ae05580e982d603a623280e9825603a655880e984b603a655b80e98b4603a61b780e986d203a650980e993aa03a609780e9839203a61d680e9878e03a607480de83b311940eccab303b3076418dc28706372b0c46442ab87020e1a143c429046b0c7425041d9866a076655981d984b607660ec8235918608d64648235870608d61c08235958608d65628235863a08d621a8235934608d62508235879a08d61788235883e08d62ad8235959a08d602b8235850e08d655c8235846a0a9a143cacd050f2794143c2ab050f290c50d423584e208d61c58235846a0a1e55d828794060a1e3cb8a6c800f1194003c007050f268c143cac5050f044c143c31b050f082c25240b1956602c655b80b186d202c623280b186de02c609580b1956202c62d180b184b602c615380b1957602c655c80b18f2e02c6058828794b60a1e1c48287850e0dca058cab70163168c058cabb01632ae4058c3ef016302b4058c0b1086f287c21bca6d086f0eb421bc9ed086f28b421bc769086f0a7c3144435894a10d659384a8884f2aec213c797084f02ac213cab7084f168c213c36f084f0da4213ca13084f051c213ca43084f0e7c213c12f084f0f1c213c42707590f7e56683df81020f7a219cab108670a7c219c117086705b4219c57701fd108e088820a80ab0d0402ac05502c10fee4d283fb93220fee21183fa8813262c204c12f081110c6150854088130fdc204c3b30813102455c41c9839210c63a481fc885b19a4558442382d6108e4c880de881305ac204c98b01bd0a1e12d828793460a1e1438ac481cf0394073c0e705550e264c78389958a0e261c4842282d70a140b543ef95720fbe55d83ef956e0fbe1f78409948610260a38409873e10261e38409884e10221f7cab907df2adc1f7ca6d07df039c1f7c1bd07df0dcc1f7ca0907df10b40db4373956e0dce0de8373943e0dce1d6837393d60fba055c0ab06e510b639a83c4884f03a40de44258b520e82211c075046d0a1e1c48286884327ac50a418188aa06060c081aa883704b420cc1130415105e228810087330e6455c4415809e10562528415883a0fe2209c11307f11036250840d8946103622d840d88a20dc2205c6750817202c1de4409940a0f12203c95b0805101618a840588c2128206fc38b01bf09c406f405780ae04fa201c9e50807273c50f44019bee10065918df4858f379c163c2c71bd1037e06f8401810a100611a840181c6040a1ffcde707ff201c6f440dd8552037606e81dc843f136410f43fd80ee0ff61f4823687f706f455c43f980c204021fbcab707ef0ecc1fbc3af07ef255c0de43f587d20fd647883f5850e2b121daca2b076b28841da43f384ee2b3206fc08501bd0fc632d875a87df197408143ed959a0fb6172814087d7299c1f5cb6514e10fa647b83e9956a0fa61c08ac485cb2b34172ca2105c90f9e51283e794420f9e0a08aba80b7053c02dc00900b50f964f58a1a845710bc11543e38f360f8e5128a6e87c3253c50a43df815207720b5c16b15990c3e3e2830f861e05a21e9c035043d0ede56683b795720ede4f283b794320ede50d83b783760ede48483b7929e0ede4ad83b783ba05165108144876b2b341dac27715750eae23d83ab88e604021ccc27115750b9607282e483972adc0e5c3b703972d1c1da4179957605e60e5817982f209121bfc461158902061e9808181020f1215ccde705730ae46f4418399ee060e0c18cf486f728ac1bdc98f14dd0d1e4b5834686b728541adc0e106b72b0c1adc35b06f72da41e14379956a0de614980d486eb1eac1bac29906eb2aec1bac28b02c108f6105823d827e08f21b9c0ad142501ce5628073862a01ca177c285159901165d78045808a2ec2134c45f04d30c74027414b998a052e0a58cc284632ac4118c077046301d4118c2e70463203456241c18bd607062d283a6815323ec0e040a38152028e05180fc82ab2adc0aac6690699016e0aa826880a72adc029c15700a7014c02dc05b04630ed4118c5af05dd015e0888230801b05fc006c179001b2b3c006c101001b0164006c057001b0864006c00d05dd0db6089836d86da0dc602a810086bf04ac1afc11306bf04b41afcab106bf0a841afc31d06bd0dbe4b5836f868e0caa1b6c11306db074c0b04073958a01ce039823886d72adc1b5c94f06d728541b5c0e3076d0da604e836981320da619883a6817b315405ec0bd18a50d9e70f8367908e387211cc23915890d761ae812e86cb021c1e9435d86ba0d963218365956a0d961c1836585760d965588365869a04620b6cab102db05b41b2cb4d07550d8e4f282fe86bf0c941afc31706bf2b141afcac306bf16941afc7ff07410d76321835d956a0d761c1835d86ba0d7e15d8ab086bb117c1aec11906bb190c1aecab506bb0e0c1aec1d906bb2adc1aec5a306bb0d741afc32506bf0c5c1afc31d06bf2b141afcac306bf1ffc1afc96b07410d76252835d80be011a14fc5ed053d0d6e561835b929a0d6e50a835b81c20e8a1abc86915a10d462078351883a04021a7c077069f01d41a7c06f069d) (ReplayFast.packedGroup 6 0xf6131803d849600f6553803d956a00f6103803d93a600f64ea803d828e00f619b803d818e00f215cc7a305732a9c15ccab505732b3415cc2070573274415cc9a705730ae415eca21057b288c15eca25057b2aec15ec2ff057b051c15ec2bd05930264164c5c915610af64e782bd828e0af604c82bd95620af633f82bd8dfe0af608c82bd86520af62d18ab685731e8c15ccaa705732ad415ccacd0573081c15cc9d30573274415cc9d50573269c15cc305057329ac15cc8eb05730ae415ec1dd057b280412042b9956a0ae610182b980060ae604f82b981aa0ae60fe82b982e20ae617f82b9840a0ae63168aba845f1c64117cab7023102c656180b18c8202c655a80b18c8602c2001c397000508561b18ab880070e44001c2030007000c07e4211956a084612882c8841f288c07f41ff857a2ad201ecab5007b081c01ec163007b07fc01ec387007b1eac01ec299007b00f455d420784b6081e1288206807b07e401ec2d5007b0a4c01ec03d049507e601b83d2825319b4094cab70251063e556822e8027004c07e418d952e0f8a0c5c99d03170ae4057410d933a02ba000c001021b389c086c18f021b3954086ce23021b0634086ce53021b0844086ce21021b062c086ce51021b04340fcc21503f33a940fcc20f03f105d60ba838e858f33dc163c6d319e90ae655382b985022ad2124c8ab049322d407f4055821e0156091805580c201561af8054843f09241d0420d858e083615c8ab080db0e9c036c06d051d028e051821e81bb0374106c327055104e67708139841a04e21dec95f077b27741de41318bee04c21d0c271056506960d284a0869f01bc1a7cab1069f19bc1a7431b863603621cfc355073f0e4c1e6439993a60c2a1c4c381046d0c6e1be82928627117c21841318c0a04c609880a2861725ac185c8c9142507161c283ca80332ae400cc1c5003300640b042ed83560bb600d8388850b0744250427d958a09f62fe827d8bf209f6162827d95a209f6475827d8b8a09f641f82ec84270bc4109c4fd1425070614281c184fa0f6a0bec71902fb10ac55b417783822aca086c31b0425003e007810c808b003c0be4015808a0052062c0c502ed0b9e022830a84230c6c1084215862608520b9c2e702e507e618d81f8871f0b9c65d438b85ce32f2008c01119ad0e161c2838b8706299a1c4c41509410bfe0b882ff83860bfe14c82ff95720bfe4f282ff858a0bfa094c67f025304a45584387850a0e1e56683878f660e1e3d5838795720e1e0da8aba86e3017c1b8437f95860dfe3ff842486e72b341b9c9e507ad0d7e03081d283372acc0cdc5a303350cfe3fd838e839f28b4535407386fe01ca0b8c1cf02e30e7c55d400f8022003e0b8800f99ba003e66d800f801e0cfe661833f96223312062c045018b31ac062431b9ce60c6e19a8e7486273b44189c1d11d9d004600882e7825e32ca022cab3008b2ec4022cbaf008b0114173c5af156d003e66a800e85730ae4173c3ff15850b0602182c1933a02be02180af934e02be56280af815e0b0617882c183a20b0618b84a0853b01dc11b427b8b5a0e9a06fcab701bf168c06f40af808602be4d380af958a02be00380af84b602be55980af84f602be0e880af854e02be15980af815e0a76215829d862e128213dc3e904f7295c13dc0651425037e33483ae80872acc021c0df008509863d587f884bb278c50a424393ca0cfa021c0070087096c021c46500870fa4021cb6d00872b14021c317008701d4021c4a10087013c021c4a5008709b4021c1ab0087010c2094239918608e646780b080e301c456241d99bce07661608de88393090c55d40e78ed6039e02d816080e301c411c40cf819e2b32072c5a304fd01ee1d4807b80f60b9a003cab3000f001c06fc25b01bf0a9c06fc2b301bf265406fc98b01bf046406fc12b01bf04bc06fcab701bf2ac406fc5a301bf1c8c06fc40901bf0fdc06fc797073102c618980b187020f2a057c9a7015f2b14057c9ab015f2d6c057cab7015f1c64057c3fb015f0c5c057c287015f1284057cac3015f0bc4130400784b6001e00382b2815b0e0c03240ab809e02ae1fc84a4800f0464003c0ad000f2ae4003cab3000f1194003c12b000f2ac4003c0ab000f0a1c003cac3000f1694003c1d9000f2adc003c36f000f02c4003c0af000f100c003c3a1000f001c56640b188ca02c655b80b186de02c605680b1957202c655980b1825602c655880b1815602c614380b1958602c62d280b184b602c615380b183b202c60b580b1848202c63f380b18162037e1b480df84ee037e1f680df81ce037e0a38372815b0464056c0ab015b1194056c38b015b096c056c2a7015b09c4056cabb015b1e5c056c29d015b2acc056c12b015b2ac4056c287015b2b0c056c5a5015b0764056cab7015b0dbc056c0df015b02b4072c9a301cb29b4072cac501cb0d7c13d40df956e037e12d80df83da037e55980df81be03961b480e58fce039614a812e81bf09c406fcabb01bf1e5c06fc38b01bf05ac06fc12f01bf0eb406fc0df01cb03940e4c389039309740e4ca0514d903a625280e988e2011a055c0ab01d32ae4074cab301d30764074c16b01d3096c074c2a701d303a40e4c277039304640e4c465039304ac0e4cab10393096c0e4cab70393109c0e4c36f03931f9c12040e99572)) (q (ReplayFast.packedGroup 6 0x3ac0ee42139402084e35283c4803f007c156420790ee081e19080aa803f21dc00fc321003f082c00fc4a3003f10d400fc411082d003600f800c802300446774149802233b2062c0c5071503ce32180f381e62af2029c14900a5023e457808e81cf06cc073404b80960db2102c5a3156508063d98374831f063c55e41ff8b462aca0d1c6710345076e4ea821283ab28540eac769075906d64f28a1e82bb0bc40aec96302b906be1318a70834b289410240b39c1a02ce70780b38166382a0d1c9a303471ff41de402b841a00ae0158ac4831705dc56140b181622ad20b1c9d502c714d40b1c26314dd055655e81558c82053e55e814f8f4e0f6a09bc96b1425043632083a681f3043402140df957a037e3d983da81af350c06bc1711a8902e609180b9821e02e610580b9860602e622784a481673824059c401062102c6128837881430e7c050c2eb01430f2c050c3cf01430e340d1407d878601f65b483a280f32ad403cc38100f3099403bcab500ef01d416e403d957200f64f2803d86ca0852014c029007901c603c807c807b00f4038cab7023100f6336803d86020462014c6410053190c014cac3005300f4014c8cf00530d84014cb2500530d4c014c359005300a4038cacd00e301c403bc11900ef2adc03bc71900ef035c03bc077014302e40504077956a01de55d8077852601de38c8077954e01de3d1807793a201de0588077840e01de175807781fa01de1bc807781a601de0028077813a01de04c807780ee02ce17f80b3956202ce33680b38b4602ce16180b381f202ce55c80b3836a091a050cab701431c64050cab501432a9c050c7a301430634050ca2501431eac050c9cf01430c14050c20701430284059cac5016707fc059cab101670554059c0df01670bc405940a183b6028655a80a18576028621680a081732b3405ccaa70173278405cca15017302e411940d7954e035e3d180d794de035e50c80d7831a035e13180d794f2035e4f280d79572035e55a80d79576035e14980d782c6035e0da80d7849a035e0e1824a80e300f4038cac300e32674038c9ab00e3269c038cac500e3190c038c35300e300a4038cacd00e32ad4038c38100e304dc038c7a300e32a9c038cab500e3269c038cac500e3062c038c16300e31eac038cabb00e301d41084029958600a63208029807a00a65928029956a00a63218029805201c64d28071933a01c64d58071932201c64d38071958a01c61c08071840201c6157807180e2035e55880d7826e035e11580d7956a035e04b80d7956e035e2d180d78cd2035e1d980d7894a035e03a80d7829e035e0de80d78aa2035e2ad80d78692035a09bc719026f08ac55b4029958600a63208029807a00a6321802980520462059cab501670694059c1630167096c0164029964a00a61b08029919e00a655a8029954e00a63d18029956e00a601480b3870a02ce53380b394de02ce06d80b3942602ce4ad80b3855e02ce0598137804a2aea059caa701671e8c059c38501672adc059c719016728ac059c1db01670754059c1af01671bfc059c26507f900a655b802986a600a6592802986c200a64678029956a00a655380298f4600a64e78029816600a655d8029805204de1c08137860a04de5628137845e04de3348137826e2ac2117ca2b045f2adc117c719045f2a9c117c7a3045f0dac1174029956e00a638c8029956a00a60ea8029805208c60aa8231956208c61188ab480532c94014cab5005300a413fcab10463099415d4029956a00a606f802985e200a60d2802883ab0b2c1a540b3956a02ce05880b385d60aba058cab501630944058c097016500f6561803d8c8200f6321803d816200f6562803d807a07560ea8231939e08c6118827f8c8209fe18e827f956a09fe321827f954e09fe3d1827f84fe0a8e38c82a385460ad655b82b588f20ad6238834084ff269c13fc12f04ff0ad413fc6ff04ff172413f42b5934e0ad618e82b587960ad618282b584c60ad61be82b5879a0ad61c982b5871a0ad615a82b983b60ae61a182b995760ae612882ce856b046415acab7056b253c120422f820608be0ed822f845e0ad60958ab0816702cc55a42a38e320a8e25182a3885e2ada118c23105472ac409540b381660a8e0cf80d88463055408c422f8b9208be33086fe83ab269c0eacab503ab2a9c0eac7a303ab0e140eac31d0795028637f80a184ca0a8a01ecac3007b0c7401ec03d0143190c050c641079900f6058803d958a00f6561803d807a028632080a18c86028605081d58e32075655b81188253278c094c8b31431028655380a18f4602864d380a1956a02861c280a1959a02860c680a19576028653780a194ce0286050812991ea04a617f812984c604a65618129825207561c381d583aa058a094cab502532aec094c25102530b4412540f996261bfa01ecacd007b269c01ec641007b2ad401ec643007b2a9c01ec7a3007b275401ec9d1007b273c01ec22f007b081c01ec2b9007b0e1c01ec7d7007b1eac01ec299007b2aec01ec129007b00f407cc30501f329ac07cc2a301f323ac07cc6ff01f30aec07cc11901f32ac407ccab701f3037c07cc5a301f3280407cc32901f303e4118c2b504630b64118c9010463000c118c21104630a7c118c09f046308c419e403d956a00f63d1803d954e00f6103803d8c86) (ReplayFast.packedGroup 6 0x20e14680838106022e04580d480871e5c021c3eb008707d4021c1e30085039e55c80e781ce05d60ba817b81e206620bac26502eb2aec0bac1c3028d039e55980e79186039e07980e7956e039e55c80e78592039e50c80e792b6039e0ba80e79576039e0e180e7825e039e09580e7825a039e55880e78b46039e1d980e7865a039e0ec80e682eb03c40cc40d581aa05d647c8175862205d648b8175866e0cea0b7c0c302df091c0b7c19506dd0046008816e818b03146744125824a0c9a09ac135055d05be0bd82d2829b053418d406182de05d2006c06100190cde43c833680bf1ecc02f432d84e20cf2136c32d156d02d61368aba804f02d455a40238046009a117c22f1599012e0f3804a86870d0c55a4231917608c21afca91080d043e2f6810e816f02dc55d40d181a22ad2151c28d054509265668249957209263d98249876e092612483d882e722d40b9424993ca09261528249943609260dd82498d4a02020a2c311028b29c40a2c14504910d26511834883ef07dc55b408f958a023e03a808f88c2023a0fbc68703ed0d264758a70822f0fa4538410f917a045a051cab30147043c051c3a7014722dc1624027804e028e14680a38f66028e14c80a381462ae2130c79704c10d0e03a8388867f1e5c07d40eb959a03ae4f280eb81d60dca104c12f041304641d641b9959a06e62fa81b9858a06e605481b8808b05c4022c2090089016e55c805b825e016e096805b867e016e02d83ac868327841f0433f95720cfe04f833f83ca0cfe098821c807b288c01eca210079083655e820d805208363d180de821f0be4087cb5304ad00f6162803d807a040a02fc12300bf043c02fc29900bf2ae402fc28d00bf015402fc24500bf0dc402f415b9192056a02ecab900bb091402ec1c900bb017410641ff83fe2ac212ec8b304b903761e380dd810a037219ec1c301cd0a761f4829c830b07440c2c19d030b0c1411b40bf8e4202fe38a80bf851a02fe3dc80bf8f9202fe12280bf830a02fe13180bf939e02fe05f833d931e0cf619b833d836e0cf61ca8102861f273c1874197957a065e3d181968677263c19dc9a3020506be0d581af848a06be0e881ae82ff1e5c12740b784a602de05b817f82fe091a158c0ff05630924158433795620cde4258337909e0cde435833786760ea2003ca6d000f001c535426d835209b61368100861f256c187c9a3081509b628f82448403044c10740d5861e1f0a047c31504d900fe50a803f958600fe1e1803f811e00fe0708168807700ec01fc03f01a9066655e819981e606660cc820196c60f6209dc94d0841017e100805f80be04ea0e7c8e9039d0c2612f83f482e707ec0b9c30901fd041e0838172865303cc194c641054d065e0cb8abc862323a4188ca2314e10c265118a6c82a7054c10c42618c820982108c211157909865508260858f11841cd4127824e0b1a108c6410421078e55281e2832f1c640cbcabd032f2a9c0cbc029032d0b3e47882ce8287050c194424f952e093e51282d0830b2a440c2417d885605f60be824e81a30364068cb0901a10b762f582dd956204aa107c1a9041f0404107c451035506160948185841e0b4208ac1d1022b12a408a407d958601f6147807d812201f2059c963059100ae01580b282eb0c440ba400185ba0002083c311020d002e015800a821300ac0c240d781ae0422007c00f0613035c184432981ae3532193c02b1bd900460088d088637035c6a742d381ae3542163c02b1bdd0abe0158df0818b0314668401d863608da00dc01b003b0074122420d827600e209bc137117d076614683d8807300e40b0414b917a0b120a4c075035504f609e814985d60aba09ec39305a5001e52b8006808b04f455c400f8022003e022800f8292003e55d800f801e052e1638d0c829300440a4c18300890046062801180220526668814983b2052655c81498292052e0a58cda83b303140ecc01103b333440ecc14903b30bcc66e402b8056076656181d9841a07660ec8ac4808b341c0224275957a09d63cb8274864703c4191cabd06471e8c191c71901e90c860d58321803602aa062c0c50623323c188c0f319190b6e55982db81fe0b6e16282db915a0a3a0ecc2db03b30764558430385e20c0e4b1840480e70fa4039c8f100e503ee5158a6a81ef03ec07bc0f705bd0bb623082ed862e0bb203bc38100ed0c060898301825a0c06080830184160c0620784a885df027c19142dd9c9e0b761928e4c82d70a9c0b5c2b302d71c640b5c16b0ff10b660db842085ab275416ac4b307d50b4653682d196da29ba167caab14cd0b2655282c39186284a15ec335057b0f5415ec31d057b2b0c15ec8c915650aee4a783e4806f117c21a4013807e004e01b801283bf0a8c0efc1df05dd0ae615983da856b0e4c1e842a593ca0a9654e8a18851705e406741e187d207861c081e1870607860f08ac483bf0a940efc0f303bf2a740efc1df05170a8c145cabb05171f04145c28b15710a8e07982a3854a0f6a086cab3021b230c086427f93da2852126c8c91565092e555824b91e229aa119c07d158508c62f8833e845f082c117c0cf045f00d41e0422b86c208ae561822b8b5a2aca10acab3042b0b141d242119556065a0d2c247034b018c12540b585d60842058c0b1016b02d40d2c1a5157503ce0798ab281d7)))) (q (q (q (ReplayFast.packedGroup 6 0x6083800182860006717800185f600060eb80019ac2000606b80018436000610b8001830e000609280018242000670080018212000670b80019c26000601580018002012e70f804b9c3a012e1b3804b868a012e41d804b858a012e197828e804b090c012c2c9004b0a44012c043004b2b14012c8f1004b0dbc012c1d1004b116c012ca71004b098c14540079566001e012800784ca001e02580078f2e001e55b80078046001e32080079186001e0aa800786d2001e078800680971e5c025c02300971e9c025c7f900970ca4559402595760096012804b958a012e128804b956e012e03a804b88c2012e02580638e32018e08980638356018e0968063862e02aa025cab70097010c025cab30481010e4b5804386062b0a012cab3004b2adc012c043004b23c4012cabb004b0944012c1c3004b008c012c641004b230c012c369004b0094025c1470485009655b80258c820096461802586d20096012804b8e32012e55d804b84a2012e0e1804b959a012e144804b828e012e164804b86de012e0b7804b832606ba021c8f100872acc021c0230087012c021c7b300872aec021c6410087010c031c27107b1012e55d804b959a012e144804b9566010e55d804384a2010e0e18043956e010e32080439186010e1b480438482010e0a3804386de010e0ce80438326010e0d081ae80472adc011c0230087010c025cab300971904025c04b00c70da4461404b8e32012e55c804b84ca012e089804b825a012e320804b9186012e02580638f2e018e09580639562018e031806d80da022e02b8ac480db1eac036ca2500db1e5c036c24f00db0394036ca0500db082c036c13f05bd018e13280638226018e0968063959a018e0368063899e018e0e08063958a018e067806388c2018e0a4806380c60c02025c8c300972ae4025c2650097044c025c12d00971904025cabb0097070c025c1fd009704ac025c4b7009713f4025c4f500972ac4025c5a30097022c025cac50097043c025c04b0445022e132805680972ae4025c28f009704c4025c1bf009708d4025c21d009711440e94043956e010e021804b813a012e04c804b9566012e198810c80872adc021c02300872ae4021c04b0087010c045cab3000f1c64003c797000f04ac003cab1000f0994003c3f5000f1904003c8c3000f04b4003c113000f015c003cac5000f01b4003ca25000f001c13a406d959a01b60e080e680af0c5c05f40438096010e55b80438046010e55c80439566009638c80259576009610f802583860096132802587ea00963208025918600960958025956200960968025822600962d18025821a009603680258bda009601280438152010e1a18043922e010e5628043864a010e18780438446010e02180578116015e06a8057851a015e144805780ae02d606d83da804b044c012c12d004b2aec012c1c3004b2b34012c289004b02d4012c20b004b137c012c3dd004b0eec012c393004b0ec4012c2cd004b0094013404b956e012e011804b809604de55981378e3204de3cb8137825604de558813781e604de09b815781e209d209bc113026f04b409bc8c3026f0a8c09bc265026f2ae409bc0e7026f2b1409bc3c9017d039e56680e78416039e11180e781ca039e21a80e784c6039e22880e7834e039e26f810081cb088c072c24b01cb074421a404b956e012e011804b9566012e55c804b9576012e0e1804b8e32012e132804b828e012e09b804b9586012e095804b9562012e0fe804b8226012e461804b8592012e148804b83b6012e181804b958a012e478804b8096039609b80e59586039616480e58606039656280e5821e03962d180e59186039607980e580da03961e48042809704b4025cab900972aec025c1c300970994025cacd00970a24025c16f0097012c072c0cf01cb08ec0d740db948e0aa205fc075017f1184190408b8152022e097808b9562022e461808b9576022e38c808b91e2022e111808b922e022e04580bf81aa02fe09f80bf817e036e0c98206817f02a405fcab1017f168c05fc8c3017f02fc06dc24501b7098c15440d58946035616680d58822083a021c2c900870ac4021c2f10085022e105808b816a020e20884a280870a141884023956e008e0118043813a010e04c80439566010e55880438b460432011c04300472acc011cab900470994011c02301071e5c041c083011703c41084023956e008e07280239572008e13280238226008e55d80238386008e0fe80238046022e078821e804704bc011c3b3004704bc011c1b100471904011c4b7004704b4011cab900472aec011c1c300470994011c3d900470a34011c08b0047012c011cacd00470a4c011c02301ab230c147404b9572012e55d804b8386012e123804b834a012e0c9804b809612a2045cab9011702d4045c4cf0117055c0b0404384ca010e55c804381ce010e021808b81062aca021c26500872ae4021c04301172aec045c1c3028d020e3cb808384c2020e0fa808383da2b32021cab70087010c041cab3010704dc041cac301070c0c16440439566010e55b804381ce010e132804387ea010e56280438086020e55d80838592020e4ad80839186020e50c808381b6020e32080839572020e09780838256020e09680839562020e2d18083874e020e14780838766020e0498083865a020e14f808387b2) (ReplayFast.packedGroup 6 0xb6a003c119000f2acc003cab7000f001c00dc5a300372ac40954007800e006e140801b825e0cca003c0070231005655d801584a200560fe8015896a005625b80158036005611781c8800f0a04003400f8bca028a003c007001f230c55940078046001e00a8007956e001e0008007804a001e003800f8056003e3d9800f86be003e4f2800f9576003e128800f8226003e096800f807a003e007801f943e007e0a3801f8282007e1f3801f8012007e11e801f86a2007e1e484a2801f2aec007c01f001f04b4007c113001f1ecc007c9e5001f1ad4007c6af001f010c007cac5001f003c025c13f009708f4025c0a500970dcc025ca21009723ec025c1b7009704ac025c433156500f655d803d805600f600f803d825a00f6128803d822600f63d9803d86be00f64f2803d87ea00f601e804b943e012e0a3804b8256012e0a0804b87ce012e558804b8012012e172804b81ee012e11e804b86a2012e251804b838e012e19282ac807b2aec01ec01f007b04b401ec113007b1ecc01ec9e5007b1ad401ec6af007b010c01ec00f007b2b1401ec13f007b08f401ec0a5007b0dcc01eca21007b23ec01ec1b7007b04ac01ec4331565001e0118007804a001e00a80078f66001e00080079576001e1ec800781e2001e55b80078046001e3d9800787b2001e015800786be001e4f2800784a2001e1fa8007815e001e1598007800e00f6538803d876a00f6095803d943e00f60db803d837a00f61ce8ab0804b190455940158002005655b8015957600565668015802a007e38c801f803e0096562802582260096012803d844600f6558812a803f094400fc075003f118400fc1810601005600a801f9566090200acab7002b2b3400ac96b002b2b0c00ac1130049001e55b8007941a001e0958007825e001e0ff83ae8003001c000cab70003008c000c001002b00f400ac01f002b0054025c04b009b230c559404b944a012e3cb804b8f4e012e1a0804b844a012e021804b8426012e562804b8e6a012e19d824a803f007c025c6411565007e00f804b91862aca00fc001003f1e5c00fcab7003f008c00fc14f003f012c00fc9d1003f273c00fcacd003f00f400fc719003f1e9c00fc04d003f2b0c00fc96b003f285400fc27f003f06cc00fc12d003f018400fc01f00af23a402bca4500af07ec02bc0710429007e55b801f8002007e01e801f8046007e3cb801f8e32007e566801f8096007e4e7801f809a007e096801f9586007e4b5801f942a007e0d9801f8276007e0a7801f803e015e0898056803f2adc00fc96b003f273c00fc797003f0a8c00fc2c1003f04ac00fc0fb003f007c5584061959a018613b80618226015a026c265009b0184026c3e9009b23c4026cac5009b023c026c315009b013405f4061863a0186074806183a20186228806188b6018607d806180160186088806185b2040a025cab700970004025c7970097012c030c8c31565012e030804b9426012e478804b80862b1201ec797007b008c01ec7a7007b1fe401ec6411565007e2d4826c8003001c000cab70003008c000c001003f012c00fc9e5003f1ecc00fc015003f273c00fc01f007b00f4031c1bb00c70204031c1bd00c7242c075403d93a200f64e7803d93ca00f61a0803d844a00f6352803d87be00f601e8ab2803f007c031c8c31565007e112801f92d6007e089801f804a2b0a00ac7b3002b279400ac2a5002b286c00ac8b5002b22ac00ac6a5002b256c00ac081002b0ac400ac173002b07ec00ac0a9002b0c4400ac7dd002b007c00a406194ce0186509806183a20dba025cab70095015e3ee8057959a015e105805783d6015e067805784c6015e02b806183a20186230806184962b1202bc3bb0949012e025805791862aca025cacd0097044c025c04b00af082c096404b959a012e089804b804a012e025805788c2015e56280578446015e558812a809704ac025c4a500972ac4025c22300970c5c5624025804a012e228804b88b6012e18e800a80570da45594025886a009620c8025883e009618e84a080030004559401f8f66007e4f2801f8576007e124801f828a007e242801f94960afa00ac1d105350046228800a801f0bc4007c96b001f128c007c31d1585000655b80018c820006461800184ca00060118001848200060218001958a0006478800186de000622d800183a200064b580019586000608980018002003e007801193a200465008011825600460978011956200460fb80118b4600460db8011851e00461d98011858a00463b28011907a004600f81b8801f2aec007c243001f0fcc0124001957600060c1800199b6000655b8001804600061798001817a0006173800185ee00066228001802a00060308001999a0006672800199fe0006320800184ca0006120800180860006562800186de000622d80019b2e00061ec8001851a00063d98001804a00064e880008017082c005c0830201000656680019dee000678180018322000617e8001860e000609c8001800e00066b880019ab2000666d8001956e0006011800185e6000606280019a06000600880019ad20006170800184aa00060a680019aca000611080018312000609a8001918600063208001801e000613c8001801600066e3800187b200060cb8001824e000663580018f5e00063d880019a1a000602b80019c0a)) (q (ReplayFast.packedGroup 6 0x44c00ac12d002b07a400aca4b002b2ae400ac23d002b06f400ac4a3002b0bc4104400b800201e2003c281000f002c003c4fd000f12dc003c4b5000f13d4003c9d5000f2a9c003cab3000f013c003c0f3000f03c4003c01b000f1e8c003c323000f0114003c2a3000f0f6c003cab7000f07bc003c1e7000f00e4003cac5000f269c003c019000f058c003c015000f08340034039862e00e605c8039838e00e61428039959a00e60c6805e8037000400dc04f00372c2400dc0f1003703cc00dcab300372a9c00dc00b003713f400dc4ff003712dc00dc4b5003713d400dc9d5003707bc00dc1e70037010400dc1190037044c00dc12b00372adc00dcab10037015400dcac50037006400dc10f0037012c00dcabb00370f5400dc4a30037106c00dc13f00372b3400dc00300370a1400dc4a100370d2400dc4510037067400dc1010037016400dc01b00732b0c01cc0d10073004c01cc0390099006e2d1801b9192006e4b5801b84ce006e147801b8036287a02ac317017d013e559804f954e013e005804f93aa013e000804f809e01563d18055805201560f0805581360156561805582b6015611b819e809f0004027c00b009f13fc027c2ab009f2b14027cab3009f2a9c027c4fd009f12dc027c4b5009f13d4027c9d5009f07bc027c1e7009f0104027c119009f044c027c12b009f2adc027cab1009f012c027c10f009f0f2c027c3cd009f128c027c3e9009f106c027c13f009f2b34027c17f009f000c027c4a1009f1144027c19d009f064c027c101009f0344027c1af009f0164027c013009f0a34026c3730439012e192804b863a012e1a3804b86fe012e4648ac280930a640a040458f46063a021c0f1008703cc021c19900870f64021cabb00870a64021c1cd021501060978041823201060958041869a2ac2015c1b51599002e140800b8056002e559800b8082002e079800b954e002e024800b83a2002e4ea800b825e002e08c800b956e002e185800b9586002e18e800b88a2002e230800b8226002e095800b958a002e558800b821e002e2d1800b869a002e0058043959a010e09480438692010e07f8043853e010e0b6804380fe095a020cab300832a9c020c02b00830124020c1d100832754020c45100831184020cac5008304bc020c1190083044c020c12b00832adc020c10100832ac4020c30b0083047c020c5a30083043c020c30f00830d34020cac300830c74020c00b00832b34020c12900830d24020c0ff00830a7c020c16d008301fc020c57700830be4020c10300830194020ca21022d00f6553803d8f2e00f60bf803d86f600f6566803d884606da015c9d5005700ac01ec281007b2a9c01ecab3007b00f4020c30b00831c8c020c36f00831c64020cac30083284c020ca1b00830c74020c235008306cc020c04f00830104021c0bf00870c84021cac50087010c022c0f1008b030c022c045003303cc00cc797003305fc00cc2d100330a8c00cc14f0033098c00cc019019d010e18e8043846a010e0208043817e010e56280438642010e02780439166010e45e80438502010e553804393aa010e03280438192010e021804595760116089804583520116150804583ce08fa021c00100871e5c021c17f00870b44021cacd008728b4021c2f5027900f655b8118805700ac01ecaa7050100e61468039800200e615b8039852600e61ea8039872600e65668039853200e63d981f880572754015cab3005700ac01cc30b00732b0c01cc31d00730cac120402b956e0462011c17f00470d24007c2ff15750006000800f95560a02000c001001f008c007c119001f2adc007c71905010006000800f84d6003e08c800f956e003e559800f801e00ae461802b88be00ae095802b956200ae01c802b958a00ae111802b805600f618e803d845200f620f803d822600f6150803d87061502015c02300570464015c02b156d00e608c8039956e00e6000803984d600e6011803988be00e603a8039825a00e618b8039864200ae391828080470004011c45f0045009626e83be80472acc011c11900472adc011c36f0481007e55d801f82f2007e122800d87560032007cab3001f0464007cab7001f0004007c4b3001f2754007c00f003f2b0c00fc8c3003f057419c400f92d60b0a003c123000f0174003c245000f0724003c055000f00e4003c15f0951000608c8001956600060038001956e000600780018002007e391801f92c60902007cabd001f03c4007cabd001f096c1534007956e001e003800f801e007e140801f8f2e007e011801f8e46007e00f802583ea2aca00fc007003f2adc00fc00f003f2ae400fc281003f008c00fc25b003f1c8c00fcab3003f098400fcacd003f03c40f6401b81260a7a007c007001f0a04007c797001f003c00dcab30037001c00dc155003703c407c400f9566003e095800f9562003e55b800f8502003e132800f800e003e3d3800f8f2e003e0aa800f8c82003e0e7800f801e006e15c801b8b46006e097801b8036007e461801f8056007e184801f83fa007e1f5801f867e007e00f802593b60096162828e803f2adc00fc1bd003f011400fca090759003e559800f8b46003e079800f801e007e2f680a2801f2acc007c5a3001d006e095801b9562006e12d801b85aa006e0f7801b91d2006e477801b87ea003e079800f801e) (ReplayFast.packedGroup 6 0xce200ac12d002b04bc00ac113002b0ccc1894011956e0462003c119000f001c008cab10255001e55b8007863a001e1a38007864a001e1bf800680170d742a0400384ca000a002c4a3000b00142504009835208fa003c3171589001622d820a80070a04001c003000b2a9c002c005000f0c8c003cab70231001655980058006001601480058f46001655380058232001655b800582d6065a001c28100072acc001c00100072a9c001c005000703cc001c0f100072c24001c0070007027c001c0c10007056c001cac300070c74001c1e500070464001c12d0007044c001c04100072adc001c02d00070da4001c8bd00070af4001c2cb00072b34001c2750007000c004cabb0013091c004c23f00130a34004c26300130aa4004c13f01a9001e002800781e2001e0798007802a001e5598007954e001e003800982560026558800983fa002608c8009825a002608980098082002655b8009808a00265628009821e002618780098096002600d80098016002614c8009801e002613a800987b6002655d800983d200260248009957200260048011847a004608080118946004606a8011881e0046561801191920542005c5a300170824005c12d0017044c005cacd0017106c005c011001703a4005c4a300172b0c005c45100170d44005c8c900171ffc005c10100170d6c005ca1500170a3c005c07d00170dfc005c23300170144005c769001701a4005c869001700fc005c167001704144fd4005802a00165598005954e001609580059562001600080058016001604e8005812e001601c8005958a00160878005825e00160f28005823200160968005822600160208005956e00162d18005861e0016025800582da001600b8005804600160128005800a00be1f4802f818e00be175802f806200be1a9802f85d200be3cb802f879a00be01a802f805a00be11f802f848e00be131802f851a00be538802f83ba00be501802f940200be4f2802f80b60be2016c1930155001608c8005956e00162d18005813a00160008005805e0016032800581360016177800585f20016002802d80fe00b6016803381fe00ce0ce803386de0972018c12d00630794018c0cd0063031c018c3050063098c018ca25006308fc018c1930641009604e80259562009655b80258b4600960b6802595860096464802582b600964b58025852a0096116802585f2009631e80258c7e00961bf80258e2a00962e2802580ce0d5a011c11900472adc011c12f0047025c011c09d00470004011c41b00470b2c011c0a10047128c011c3cf00470f34011c2f100470bac011c335004700cc011c2f90047075402d4017956e005e2d18017958a005e0878017812e005e04e8017954e005e0008017959a005e1658017827a005e0508017879e005e1e680179586005e1758017866a005e018801782b6005e4b58017823a005e17c80178c7e005e1bf8017942a005e119801786b6005e434801780d6005e0b38017861a005e4fe801782d2005e3b4801784fa005e38a81ca80170054005cab300172a9c005c007001704ac005cab1001707f4005c119001704b4005c11300170104005c17100172adc005c00b002f2b1400bc10f002f012c00bc01700470044011cacd00470a64011c00f0047008c012c797004b07a4012cabb004b2ae4012c23d01a9008e0008023860a008e1e58023805e008e1ac80b080230044074401b8082006e089801b825a006e553801b85e2006e251801b8836006e09f801b959a006e011801b8532006e00782e2802f2acc00bc007002f04ac00bcab1002f046400bcab7002f2b1400bc04b002f0c3c00bc10f002f168c00bc12f002f07f400bcac3002f232400bc295002f25ac00bc7ff002f08cc00bc721002f1c5400bc209002f0dfc00bc08d002f005c00dc1e900371f6c00dcab9003709f414740179562005e087801782e2005e0208017825e005e55380178002005e00b801b8532006e007801b830a006e535801b860a006e252801b853a006e475801b879e006e20d801b80f6006e17f801b8406037200bc113002f04b400bcacd002f106c00bc2cd002f129400bc237002f036400bc451002f061400bc377002f0df400bc0170037040400dc263003703f400dc2970049003e511800f944a003a00acab3002b001c00ac1d1002b006c00ac0f3002b010400ac015009b032c026c15b009b2b0c026c31d009b04b4190401580820056078801581e600560e88015954e00560958015956200560fe80158232005655b80158b4600560228015958a00564c78015934600560258015802a01361ed804d894a013614c804d88362b32022c12d00a9006e0e8801b9566006e553801b800e006e095801b9562006e000801b8036011604e80458072011656280459336011608c8045956e01162d18045809601160978045825a01160b68045865601162508045894a011619080458412011620d8045819a01160448045959a011603280458796011619d80458a020d0201cc00100f1006e553801b83a2006e095801b9562006e0fe801b8232006e096801b8226006e020801b956e006e2d1801b8016006e562801b8096006e4c7801b9346006e00a801b8656006e252801b8412006e20d801b827e006e0de801b959a006e55c801b8532006e1f3801b8386006e042801b85be0066071833a802b))) (q (q (ReplayFast.packedGroup 6 0x2b14002c021000b23d4002c005001f005c007cacd001f1eac007c00f002b02dc00a40178022005e5618017863a005e251841a800b1ecc002c113000b00145664015800200564e980158f4200565538015802200565598015850a0056537801584c600565618015880a0056562801589460056151801581e60056132801585ba005600a80178226005e206801e802b2ae400ac7ab002b1df400ac03d002b2b3400ac75b002b096400ac20b002b120c00ac6ad002b2b3c00ac257002b029c0a940138012004e0098015956e0462009caa700270004009c33500270564009c7a10027000c006c001001b2acc006c2dd001b03cc006c0f5001b1ad41d34009954e0026004800d956e0462004c01900130004004cab300130044004c7a100130034004c01300132aec004c01b0013005c004cac50013002400ac001002b2acc00ac2dd002b1e8400ac0f3002b03c400ac0df002b099c00acacd002b00745614009802a002618e8009868e0026025800995860026558800991920026004802a80270034009c01900270004009cab300270b74009c7a100271c9c009c7a700271d6c009c0170027196c009c67100272b14009c2d100270dec009ca2d002706dc009c103002706f4009c9eb00271ddc009c14b143d0036000800d8f42003600c800d95660036009800d9576003600d800d802e0036562800d85a20036131800d957200360e1800d84ca003616e800d80220036011800d81e60036151800d81da0036077800d82260036133800d848a0036561800d863a0036143800d837e0036206800d88b60032011c01100470004011c7a100470054011c04b00472ac40954015850a0712009cab900270064009c26500270004009c7a10027004c00ac017002b2b1400ac24f002b2b3400ac4cf002b14340f940138002004e559801385ba004e3d08013866a004e1b08013802600561158015802a008e561802381e6008e4b5802380ee008e50f8023958a008e049802385a2008e1bd80238346008e00380238466008e516802381c2008e07f80238206008e39883f0803b004400ec31d003b044c002401b84ca006e000801b9566006e16e801b86aa006e1b0801b8026006e115801b9586006e079801b869e006e013801b812e007200cc00113a5002608a8009801200661c282b4802f0044163400984a600260378008802b0cd400ac22b05f1004e19a801384560e9a008cab300810026004801186ee004605d80d2801301bc004c0950039001e47a823080070004001c1f10007000c003cabd000f097c15340038006001e000800793a6001e55380079566001e0038009802a002600b800987320026561800980120046032801182b2004617880118002004655380118f4200464e9801184ca004600980118696004618e80118796004611a801188be004622d801188c200462518011958a004601e801180760042004caa700130c740044017956e046200ac007002b000400acab3002b074400ac119002b2adc00ac065002b0dbc0ac4007954e001e00080078f42001e4e98007870a001e5598007954e001e00080078232001e55b80078732001e561800793a6001e3d0800783a2001e16e8007802a001e11c8007958a001e09580078266001e1b780079562001e3ad80079436001e2d18006802b000400acab7002b0dbc0ac401387ea004e533801394e6004e22f8013835a1502004c0b30013258c004c3cb00130cd45094007875a001e0438018800707cc000c0030003001c000c00100132dac004cac300130c74004c2f10013117c004c4a100130004004c96300132adc08c4001801200060098001800e00060008015800600561c18015857a0056135801588be005600a80178772005e5598016802b000c00ac007002b02b455940098006002629a80098026002600180098706002613580098012005622f85408027001c009c00300270e0c009cabd002703c4009c0651565002600180098966002625e800993aa00260038009800200261c18009857a0026009800984d6002600a8009959a002654e800980360026079800981e200261dc8009849a00265618009943600264f280099572002601180098e320026391800988be002613480098642002613a80098186002655d800983860022011cab70231006e001801b800e006e0568ab2802b000c00ac007002b004c00ac24d002b2b0c00ac01500371c8c00dc0370835005655b81188027001c009c01500272acc009c8c900272b0c009c0f10027000c009c383002709ac009c31d0027004c00dcabd0037117c00b40138006004e29a80138006004e1c1801384d6004e009801b88be1502009c003002712cc009c4bf002712f4009c9d50027001c009c00100270054009cab300272324009cac300270c74009c38300270af4009c0f100272af4009c0f300270cd4009c26b00272a9c009c3d900270664009ca1b0027010c009c28d00272aec009c273002706cc009c24500270a2c009c013003706a400dc7b30037086400dc053157100560038015800600560568ab280230b5c55d4007800e0046001801184d6004655e801181e20a9a003c0070023004400ac1190029005e2a080178082005e096801782260a8200ac017002b000c00ac26b002b0e0c00ac12b002b2ac400ac2050029005e0018017954e005e29d801786de) (ReplayFast.packedGroup 5 0x260e8828680070044001c0090007117c001c01300072adc001c11b00072ac4001c00500072acc001c64100070004001c003002b230c00ac2870315004e0048013800a004e55980138c82004e000801385ba004e00580139586004e008801388be004e143800280130024007cab702310026004800f800a003e559800f8c82003e000800f85ba003e005800f9586003e002800f8002003e008800f8f42003e001800f8852003e202800f958a003e167800f83a20a1a005cab30017230413d40098002274a003c00113a500160008005800e0016002800987060026008800980060026137800988be002607980098016002655b80098012003e0f9854080172acc005c0010017046c005c31f00172ac4005cac3001723240bb4009800200263d08009800e00265538009802200260028009800600260b280098632002622f8009956600261cc80099586002618e8046800f0044003c005000f0004003cab3000f12cc003c26f000f0e0c003c45f000f002c003c287000f2b0c003c009000f2adc003c11b000f001c5584009850e0026561800980020026559800985ba099a003cab3000f002c003c177119100160008005800a001e1788007800e002655b8009885600262178009958600264e98009954e0026509800991922aca003c005000f0bc4003c001000f1e84003c00700131c64004c009001f0564007c9d3001f2a9c007c1e1001f03d4007c06515650026003800980020026002800982fa2aca003c001000f0014003c2f1000f0044003c7a1000f001c004c00300130564004c9d300132a9c004c1df00132c24004c1650013286c004cab300130af4004c1b300130b74004c39900130ee4004cac300130994004c41f001302fc004cac500130b44004c263001329e4004c28b00131df4004c1330eb5001e0088007800a001e21480079586001e00080079566001e16e80078b5a001e1a7800784ca001e003800985da2b12003caa7000f0014003cab3000f0024003cabb000f10a4003c2f1000d00261328009885200265618009800200262d6800985ba00261a78009883a00262078200800f0004003cac3000f2acc003c5ad000f0b74003c7a1000f003c003c00700130b44004c00900271d6c097400f8002274a004cab300132b0c004c731001328b4004c283001303fc004c2f9001302441194005800a002655b8118800b0044002c009000b2a9c002cab3000b0004002c399000b2b0c002c31d000b004c002c9d3000b1e84002c003000b0a8c002c165000b03d4002cb09000b03b4002c0ef000b08d4002c285000b128c002c405000b0f54002c45b000b299c002ca6f000b)) (q (ReplayFast.packedGroup 2 0xe3d08003801a000a003c00f000f0014003cab3000f230c003c011000f0014003c001000f2acc003c2dd000f1904003c00b000f2b0c003c0070013117c1434007800a001e55980078c82001e00080078336001e558800785ba001e00880078016001e5618007800e002655580098f420026039800994ce) (ReplayFast.packedGroup 1 0xab500030004001cabd0007097c001c0f100070a9c000c00100072adc08c40018002000e5598003800a000e00380039186000e5558003844e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000000000000010000001000000100020002000000000121202001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000000000000010000001000000100020002000000000121202001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000000000000010000001000000100020002000000000121202001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 37, 45, 48, 53, 56, 97, 113, 128, 156, 184, 249, 253] 0x2200000000000000010000001000000100020002000000000121202001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 18 ≠ false
    have hv : Q7.OrbitH7.ext p d 18 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 17) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

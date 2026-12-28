import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x15687c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11b886))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x11318d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23846c8c9)) (.fork (leaf 0x102a03) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1161a5) (leaf 0x139e6c4d6))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1b63346588b)) (.fork (leaf 0x108a0f) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1c23746c861)) (.fork (leaf 0x3043085109211421841802) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x820e418829)) (.fork (leaf 0x1e230458891) (leaf 0x157ea854e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1ca32462885)) (.fork (leaf 0xf21a432829) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23bc748d1)) (.fork (leaf 0x115197) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1d62ec5582b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e234464891)) (.fork (leaf 0x1f21e43b869) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13222442809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x1b23244c889)) (.fork (leaf 0x17e2dc53897) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 104 [100, 120, 72] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x2b9)) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbc571238))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1e23bc758af)) (.fork (leaf 0x13225c49817) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12a824))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x4e01c)) (.fork (leaf 0x1d22a452889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc33837) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1ea394718a5)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1d232462849)) (.fork (leaf 0xfa1b43582d) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3e47a875)) (.fork (leaf 0x13a26c4988b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1021fc3c861) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc5588f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x10e1e9)) (.fork (leaf 0x1962ac4788b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xb155b2b4)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(start h 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x18c7112ae)) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1c61ac31823) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1f23644c859)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3346588d)) (.fork (leaf 0x102175) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1d639c71863)) (.fork (leaf 0x14a23444885) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1021fc2083f)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae32463887)) (.fork (leaf 0xda1ac3182b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xea15429845) (leaf 0x9211404805)) (.fork (leaf 0x1622b45288d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b634c49853)) (.fork (leaf 0x1f22043c869) (leaf 0x12681c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c629451883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23c4748c9)) (.fork (leaf 0x115189) (leaf 0x108609264))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x1e23a4688c9)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1766e52a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x400608be1782e058040)) (.fork (leaf 0xee19c31847) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x16e2644b817) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1c23746d89d)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x6604c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e2344678cd)) (.fork (leaf 0x106a0b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23a46c879)) (.fork (leaf 0x1c22844e899) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1de39c718c7)) (.fork (leaf 0x14e25c47887) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1ce38c33863)) (.fork (leaf 0x17e2dc59897) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1de1fc3786b) (leaf 0x121892))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1ea3545a875)) (.fork (leaf 0x17626c4988b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x14621c42883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2a452885) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x15a2744888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xb4561234)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x188f0a2ac)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1c61ac32863) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1622844888f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23644c859)) (.fork (leaf 0x1021f43d875) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x16e29c51827) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19a32c4584b)) (.fork (leaf 0xf21d432855) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x113183) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x820fc1c837)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1ca33462885)) (.fork (leaf 0x1d21a424829) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1b22844c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1ba3546689d)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1622b45582d) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1b635469853)) (.fork (leaf 0x1f21e43a869) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1141a1) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1922a44c889) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1e23b4588ad)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x63e)) (leaf 0x1822c450841)) (.fork (leaf 0xd219c31827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2644b887) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1f636c6989b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x60040)) (.fork (leaf 0x1d22a444829) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1dc33837) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1822844f899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14e23c44887) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1f23643c859)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1d236464849)) (.fork (leaf 0xda1942682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1021f43c841) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x15e23c1780f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1f43d86b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd216424845) (leaf 0x1fa3d47687d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19a23445885) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xb355f2bc)) (.fork (leaf 0x1f62ec5989b) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(finish h)⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 100 [108, 116, 36] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082101201401802003) (leaf 0x18ff182b0)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xea1b432863) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1622a453829) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1e43b857) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1141f7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d2394718a5)) (.fork (leaf 0x18a29442805) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xf21a42c849)) (.fork (leaf 0x1762dc59893) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19231c43847)) (.fork (leaf 0xf61ac3184b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x13e2744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x10f1dd)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x9a11406805)) (.fork (leaf 0x15a2944682d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f21e42c839) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x10f1fb)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23a464869)) (.fork (leaf 0x13623c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x119802)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 33, 65] (by decide)),(inc h 63 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 66 [82, 98, 2] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x114a27)) (.fork (leaf 0x16e25c43817) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x7c078)) (.fork (leaf 0x1762bc5582b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e2384688cd)) (.fork (leaf 0x1f21e43b875) (leaf 0x12581a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1c22844e821) (leaf 0x12ee5627a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19226444887) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1de1fc3784f) (leaf 0xce595242))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1151df)) (.fork (leaf 0x14624c42883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1c628c31823)) (.fork (leaf 0x1e22c456891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f23846c8d5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1ca2d452885) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d638c658ab)) (.fork (leaf 0x13a2344280d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xb5d642c6)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 1 5 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1887092ac)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16224447889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23846c899)) (.fork (leaf 0x104a07) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1e43a855) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237450861)) (.fork (leaf 0x110a1f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x15a2ac1682b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x15aeae55a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a424829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1b22844c897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fa3846e85d)) (.fork (leaf 0xfe1dc3785f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x790da1ac35061092)) (.fork (leaf 0x10d1ab) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1e238468851)) (.fork (leaf 0x1f21e43b859) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x102145) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1101a1) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15226448889) (leaf 0x106605408))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1c236450899)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1706d95b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x2bd)) (leaf 0x1822fc58841)) (.fork (leaf 0xee1a433863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f636c698cb)) (.fork (leaf 0x1fa1f43685d) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x5b036)) (.fork (leaf 0x1d22a452829) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1de3446788f)) (.fork (leaf 0xf21dc2b837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11e22443883) (leaf 0x130830))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1b634c2d853)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1d2364688c9)) (.fork (leaf 0xfa1b43284d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a26c4981b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1021fc30841) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x12223c0880f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424845) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x15a29451885) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1111e9)) (.fork (leaf 0x13a23445885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc217428821) (leaf 0xb255d2b8)) (.fork (leaf 0x1f62ec598ab) (leaf 0x17d6f32a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(start h 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x158880)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xea1a432863) (leaf 0x11c888))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b45686d)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1141d9)) (.fork (leaf 0xfa1ec3685d) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15229c52829) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1a23346288d)) (.fork (leaf 0x10a175) (leaf 0x123816))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d638c51863)) (.fork (leaf 0x18a29446885) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x19231c24847)) (.fork (leaf 0x1762d459833) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ce32463887)) (.fork (leaf 0xde1ac3184b) (leaf 0xc6585308))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xea15429815) (leaf 0x3a05406805)) (.fork (leaf 0x1622b45282d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b2354698c5)) (.fork (leaf 0x1f21e434859) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1c62cc538a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23c474869)) (.fork (leaf 0x13623c4688b) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x1e23b4688cd)) (.fork (leaf 0x17e2ec598ab) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xce18c23827) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e25c49817) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc214424811) (leaf 0x73)) (.fork (leaf 0x1d62b45588b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc3a869) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1c23045089d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13222443885) (leaf 0x131832))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1021f43c875)) (.fork (leaf 0x17e2dc59837) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfe1bc3382f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x10e1f5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1fe37c6785f)) (.fork (leaf 0x14622c42883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c64899)) (.fork (leaf 0x1f61f43d83b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15a27446885) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xb4d622c2)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x181efc5f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(prev h 1 3 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x15787e)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1c61ac33863) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1a626c4b893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f236464859)) (.fork (leaf 0x1021f43d85d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1ce2dc53887) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba344668cb)) (.fork (leaf 0xfa1d432855) (leaf 0xd259d244))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d639471863)) (.fork (leaf 0x14a23442883) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xfe1dc1f837)) (.fork (leaf 0x16e2d459893) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf61b435863) (leaf 0xc458123c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1fa3746689d)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf35df258))) (.fork (.fork (leaf 0xb215429815) (leaf 0x10a20c02803)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1b635c69853)) (.fork (leaf 0x1f21e43a839) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3103205409011221842008) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x1a2334648c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 66 [65, 70, 82] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x400608be1702c050040)) (.fork (leaf 0xde19c31847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x13225c43817) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc3)) (.fork (leaf 0x1762b4558a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de37c6788f)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23d474879)) (.fork (leaf 0x1422744c891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d239c718a7)) (.fork (leaf 0x12e23c43883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1021fc3085f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1da1f43682d) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1762744d81b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1021e430841) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x3a06c0a813)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x135e6427e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19a2744688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11a884)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x2b5)) (leaf 0x1101bf)) (.fork (leaf 0xda19431825) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13225c49887) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1fa2043e86d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x42004)) (.fork (leaf 0x1622a452889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1181f7)) (.fork (leaf 0x17e2844f88f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da394718a5)) (.fork (leaf 0x3105209411821441004) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xc21742884d)) (.fork (leaf 0x10f1b3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1ae31c43847)) (.fork (leaf 0xd618c2582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3e861) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd212414809)) (.fork (leaf 0x1da2b44682d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ea354698c5)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c62cc51883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23a4648a9)) (.fork (leaf 0x19623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xb0559232)) (.fork (leaf 0x17e2ec5589b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(start h 2 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x19a32462845)) (.fork (leaf 0xd219c24829) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23bc768d1)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1ec3783f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x106151) (leaf 0x7f07e)) (.fork (leaf 0x1d62ec5588b) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0x1f22043c877) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xca15422805) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1c230450899) (leaf 0x12f6574ac)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f23c4748e7)) (.fork (leaf 0x15226444885) (leaf 0x105603404))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x19231444885)) (.fork (leaf 0x16e2cc4b837) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x19e3346584b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x10d19b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c237c6c861)) (.fork (leaf 0x14621441803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x720dc14827)) (.fork (leaf 0x1e2304588a9) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235464899)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1111a5) (leaf 0x13966b280)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xb6d662ca)) (.fork (leaf 0x1822fc5d8af) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(filled h 62 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 39 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 1 7 (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1568fc)) (leaf 0x1822fc5d83f)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xb7567236))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c236464899)) (.fork (leaf 0x10317b) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b63346584b)) (.fork (leaf 0xfa1e43a865) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422744d81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c237468861)) (.fork (leaf 0x10ea1b) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf21a41c829)) (.fork (leaf 0x1e230458831) (leaf 0x15a6ad558)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19231442845)) (.fork (leaf 0xd219424829) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1422644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e234464851)) (.fork (leaf 0xf21dc2c839) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1922a444885) (leaf 0x106605262))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 60 [59, 44, 28] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x2bb)) (leaf 0x1822fc588a1)) (.fork (leaf 0xde1a433863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e23bc7586f)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1be36c6989b)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x5a034)) (.fork (leaf 0x15229444829) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ee1e43b867) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc7a879)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19231444849)) (.fork (leaf 0xda1ac2682d) (leaf 0xc958b240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762744d893) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1021fc3c841) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xda1341680d)) (.fork (leaf 0x17e2c45788f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235c698c7)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x1101e9)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1762cc5589b) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(start h 5 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [98, 68, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x18c711620)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1a432863) (leaf 0x11c808))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a626c49883) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x3b03e0700d91ac35064058)) (.fork (leaf 0x1fa1f43d875) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1622a4538a5) (leaf 0x13d6734e4))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ba344668c5)) (.fork (leaf 0x108175) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18220420821) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce38c51863)) (.fork (leaf 0x18a29444885) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xa213424845)) (.fork (leaf 0x1762d459893) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ae32463847)) (.fork (leaf 0xf61bc35863) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3605009912c25044018) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1fa3744e85d)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11221404805)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1f22043c839) (leaf 0x12689c))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13265d27c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23c4748a9)) (.fork (leaf 0x11e23445883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 62 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(low h 108 [107, 106, 112, 100, 124, 44] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 37 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee19c31827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e23bc6786f)) (.fork (leaf 0x1ae2644b817) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x78070)) (.fork (leaf 0x1762b45582b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43b875) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1422744c821) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1de39c718a7)) (.fork (leaf 0x3185309611021c41006) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1d638c35863)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfe1bc3384f) (leaf 0xccd92242))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x17626c4981b) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x12622c42883) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xc21741081d)) (.fork (leaf 0x1e2304588af) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x16a2b452885) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19a2744888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1c220430851) (leaf 0xb45612c0)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(prev h 1 2 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x188f0a612)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1c619431823) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x340580a012223044010) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1f236464899)) (.fork (leaf 0x1021f43d86d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x16e2bc53827) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ea1e43a855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ce39471863)) (.fork (leaf 0x114a27) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf21dc1c837)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x19a31442845)) (.fork (leaf 0xde1b435863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4688b1)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2a04c02803)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1aa34c49853)) (.fork (leaf 0x1f21e43a859) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c629c528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 61 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [60, 42, 122] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 9 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xee1bc33863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1ae2644b887) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x43)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x124818))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1c22844f899) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1d239c718c7)) (.fork (leaf 0x18e23c44887) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1021f43085d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1d232444849)) (.fork (leaf 0xfa1b42682d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f430841) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x19e23c2780f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x15369f53c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12781e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x16a2a452885) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15a2744688b) (leaf 0x10be10266))) (.fork (.fork (leaf 0xc216428821) (leaf 0x11a804)) (.fork (leaf 0x1f62ec5983b) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x2b3)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xda19431845) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021f43a86d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x15229c44829) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1e43b837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1161f7)) (.fork (leaf 0x14227c4d88f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3105209411822042804) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x19a32c2684b)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ce35c63847)) (.fork (leaf 0xf61ac3182b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0xd20e414827) (leaf 0x1121dd)) (.fork (leaf 0x1021fc3e879) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11e21c07807)) (.fork (leaf 0x1da2b45282d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x110a1f)) (.fork (leaf 0x1c62ac51883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23a454869)) (.fork (leaf 0x15623c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1c22043085f) (leaf 0x119882)) (.fork (leaf 0x17e2ec5983b) (leaf 0x179eec2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(start h 1 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 52] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 112] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x19a32462885)) (.fork (leaf 0xf21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x104151) (leaf 0x7e07c)) (.fork (leaf 0x1762ac5182b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e234466891)) (.fork (leaf 0x1021e43b869) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1822844c891) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13224444885) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1ee2dc59897) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1de1fc3782f) (leaf 0xced96242))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x116a2b)) (.fork (leaf 0x12621441803) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0x620b414825)) (.fork (leaf 0x1e22c456831) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x128820))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b446885) (leaf 0x10de14426))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xb65652c8)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1847012aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(filled h 61 (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 60 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x188709610)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c619c32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1a224447889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1f23846c859)) (.fork (leaf 0x10817b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc778df)) (.fork (leaf 0x16e2a453827) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1d63346584b)) (.fork (leaf 0x1ea1f43c875) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1422744681d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c234450861)) (.fork (leaf 0x112a23) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1131b1) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1aa33462885)) (.fork (leaf 0x1d21e434829) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1b22644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1131ab) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d434859) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x105145) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1121a1) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23c4748e5)) (.fork (leaf 0x19226448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 61 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2bf)) (leaf 0x1822fc50841)) (.fork (leaf 0xd219c31847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e2644b817) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x5d03a)) (.fork (leaf 0x1622a444829) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ee1e43b837) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23dc74879)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x12e23c44887) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1021e430859)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b234464849)) (.fork (leaf 0xfa1b43282d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d45a875)) (.fork (leaf 0x1762744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1021f43c861) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x152e9e53a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c69897)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x16a29451885) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x1131e9)) (.fork (leaf 0x15a23445885) (leaf 0x133836))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1762cc5583b) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x158900)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xd219431825) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1622a453889) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1e43b867) (leaf 0x123896))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10d1f7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x14a23442805) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc216428849)) (.fork (leaf 0x16a2cc51893) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ce32463847)) (.fork (leaf 0xde1ac3182b) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x10e1dd)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5a09406805)) (.fork (leaf 0x1da2b45288d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1f21e434839) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce12423807) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1c629c51883) (leaf 0x132e5e4ba)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23a4648a9)) (.fork (leaf 0x15623c4688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x17e2ec5989b) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 66 [70, 82, 2] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc057923a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x16e27c4b817) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xf3)) (.fork (leaf 0x1d62ec578ab) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc3a839) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e821) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x15226444887) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x1021fc3c877)) (.fork (leaf 0x16e2cc53897) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1fc37867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x10113f) (leaf 0x10f1f5)) (.fork (leaf 0x17626c4581b) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x11621441803) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x10218420821)) (.fork (leaf 0x1e2304588ad) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1ca2b452885) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19a27446885) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1c220430821) (leaf 0xb55632c4)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(prev h 1 4 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1578fe)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1c619c31823) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1a625c49883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b23244c859)) (.fork (leaf 0x1fa2043e87b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x16e29c43827) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ba334658c5)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ca38c51863)) (.fork (leaf 0x18a29442883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1021e420839)) (.fork (leaf 0x16e2d459833) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x19e32463847)) (.fork (leaf 0xda1ac3184b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fa3746685d)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xba15429815) (leaf 0x5209404805)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae34c49853)) (.fork (leaf 0x1021e434839) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x113189) (leaf 0x132834))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1c2364688c9)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x400608be1782e050040)) (.fork (leaf 0xde19c31827) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1fa3846e8db)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214426849) (leaf 0x64048)) (.fork (leaf 0x15a2ac5188b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x101177) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23d46c879)) (.fork (leaf 0x1822844e899) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14e23c43883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1ca38c32863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1da1b42682d) (leaf 0x121812))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x12621c42883) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1a624c29813)) (.fork (leaf 0x1e22c4578ad) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae34c63897)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1921a428849) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x16a2a452825) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10c611420))) (.fork (.fork (leaf 0x1c220430859) (leaf 0xb3d60234)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x180efa2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 1 1 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2b7)) (leaf 0x1171bf)) (.fork (leaf 0xea19431845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2644b893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1be36c698cb)) (.fork (leaf 0xfa1d43685d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x4c018)) (.fork (leaf 0x1622a452829) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc33857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1be2844f88f) (leaf 0x12b64f278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea394718c5)) (.fork (leaf 0x3105209411021441004) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1141b3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1021fc3e841) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11e22c0780b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x15626c4788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(start h 3 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1aa32462885)) (.fork (leaf 0xf21a432849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23bc768b1)) (.fork (leaf 0x114197) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x107151) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1762ac4582b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e2384688c9)) (.fork (leaf 0xf21dc34859) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1822844c821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19226444885) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x19a31446885)) (.fork (leaf 0x1ee2dc59837) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1d636c668cb)) (.fork (leaf 0x10716f) (leaf 0x122814))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1422744d88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746c8d1)) (.fork (leaf 0x14624c45883) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x15229c14827)) (.fork (leaf 0x1e22c454891) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23646a899)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1131a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11b806)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 65 [69, 73, 81] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd96019836599ce0d96674836599a20d96669836599020d966448365994a0d961b0836599960d8e65c836396e232ea1b0ccab196900ce1ae80338066323a1aec35d06c30d6c63c435d86ba0d861aa8c6886bb0d641aec35d18b1007e1a9801e86b30d4c1acc359188d0d4e1a9836186be30ca1a9c35306c30d441b0c34f06c330741b0cc1f06c3304c1b0cc1506c330141b0cbf106c32fac1b0cb5317d9007e00f836186b20d861ae836180660d861ad836186aa0d86667836199560d8665a8361988e0d8662c836198d20d8663c8361991e0d86652836199023222019c03306c30d6c63d403380660d861aa8c6a80670d74019c03318b50d761ac835d86ba312a1acc35906c30d7c61a435986a60d661ac8c2286a70d441a9c353180d0d465ff8351863a300200fc01f06a332ac65b401f803e0d461ae835180660d461ad835186aa0d461af8351994e0d466548351992e0d461a88361986a0d86625836198b60d86635836198f60d866408c8c86a30d641a8c35306a330841a8cc2306a330541a8cc0706a30544600401f86a2007e1ad801f86aa007e019801f86ba007e1af801f86b2007e1a9801f869e007e648801f9926007e63f801f98f6007e635801f98b6007e624801f9896007e61e801f986a007e610801f9846007e609801f9812007e00f836197d62fc21aec35f06bb0d7461b435f98560d7e18f8c2c86a30d6c1a8c35118f90d6e637835b800631c21a8c35506a30d44636435598be0d561908c6086a300cc1a8c35118b900ce1b0803386ba00ce6268033989e00ce61e8033986e00ce6158033806630b21a8c35106ab0d84628435186aa0d461a88c3a86ab0d6c1aac35518510d6e1af835b86b630421afc36306bf0d7c5fe4363a04e0d8e8128be886c30d441b0c35d18710d461aa835186a2309a1aac35b06ab0d54607435b86be0d6e1ad8bfa86bf40941afd02317cd0d761a8835d86b230921a8c35506a30d44606435586b60d561aa8bf886b7408c1add02117c90d661a8835986a6302a1a8c35506a30d445fb4355a0420d5680f8be286a70d441a9c34f17e90d4680f8351a03a2f821a7d01d069f406c5ef434d9faa0d3659a8fce8017002c736434b801639aa1a4c00b1cd10d1e0058e66868b002c73243439cc6002e5958e6080130024005cbb300150d0600483419762002a003c009000f2ebc0054005800a001e5d28006867f001419fcba3000d0ca600283299742001a193c009064f2de40054003800a000e5b7800680030004001cb6b00050c96000832596d2000a191c00106472d9c001432180020c865b28002863f000418fcb5f00050c76000831d96b6000a18bcb37062f2cb45a4430f966a0c3e5958b4686172cb4185cb3716890c065958301966a2d0a17dc9f900150be64fb800a85db27d400542eb93e6002a174c9f100150b964f6800a85c727a400542e1936e002a16fc9b500150b764d9800a85b326c400542d7935e002a16ac9ab00150b464d4800a859b268c00542c99342002a162c99d00150b0e4cd800a857f266400542b9932e002a156c00b055b2654004429f80160a7e4c880088533002c14cc98d00110a36005828d93160022140c929000d09fe493800684fb248c003427b9242001a13cc91f000d09de48e800684eb246c00342739232001a138c917000d09b6478800684d323bc003426791d6001a12ec8e9000d096e4738006849f2394003424d91c6001a124c8e1000d08ee46d800684632364003422d91ae001a115c8d3000d089e0038227919e0012112c007044b23340024201800e0806465800483f7001c0fdc8c9000907e600381f9918e00120fbc8a5000507d63b5800283e71da400141f18ec6000a0f3c7610005076e36e800a83b31b6400541d78daa002a0eac6d300150716367800a83871b3400541bf8d46000a0d8c6a1000506be34f8002835b1a7400141ab8c2e001a0d2c615000d068e309800683431844003419f8c1e001a0cdc60d000d063e30480028317181c00141758c06000a0b9c5df000505ae2ec800282cb175c00141638baa000a0b0c5d30005056e2d8800282b316b400141518b4e000a0a6c45d0011052e22d800882871164004414188ae002209dc453001104de22880088243113c004411f889a002208ec44b0011046e21a8008823310cc0044117885e002208ac42900110406212800881ff107400440fd8836002207dc419001103e620b800881cf104c00440e580120396208800a81c70024071c40d0015038600480e18812002a06fc00901bf101c00540cb87120012064c3830009031e1c08004817f0d8c00240b786c20012054c35f0009029e1ae8004814b0d6c002409986b2001204bc355000902461a98004811f0d44002408d869e0012045c34d0009022600280898692001a043c005010f0d1c0034085800a02161a1800681070c9400040818646000203fc31f000101ee0ec800080f3075c00040778242002203ac11f0011019608c800880c30454004405f8202000202ec0ff0001016e07e800080b303e40004057811e001202ac08d0009014e045800480870224002403f810e001201ec085000900ee0408004807301fc002403780f6000201ac05d000100ce02b800080630154000402b80a60002012c03d0001008e01c8000802f00d4000401180660002006c0310001) (ReplayFast.packedGroup 6 0x175e23585d78bae293227dc4f509f713ec59e44f5958a13d656a84f5967613d627a8b268c0f2cec303cabf0c0f27f457b431386262cc2302cb3d0c0b2004302cad1162d129e2538b3881eb03d459046038caa2c7a300c2150c031e54300c1ed164d17fe2d885ff8b2e11622f9c3b10be70fec2f9c5f30bf322f459845f386660fea2f7c8090bdf20042f7cb270bdf07b410a45e987862c9a2f1c9db0bc3137459c45df807a177e01c82148bbb1e242eec78f0bb7090c59344b989722cea1b8c12b06e117663bb85d98f06176609581c68baf22e459845d58eee20d2243c4871671174e59885d3865e174615383108b9f2cf42e7c2570b9f126c22845cd838e17360e885cd80ca173609b830e8b8b03b4590406182ee018609680608b87095c2e1c24b0b8709642e1cb3d0b872c9c2e1cac3162d16ee59e85bb958616ee4008b1685e70bcc59745b9964216e634985b997861a5a2dbc569052916ce235852a8b6328942d8ca1d062d16be24387a28b5b196c2d6c667168116ae2f585ab8be22d022d4cb290b4f1ddc41545a5963a16962fb85a19076166a2ccc52f0b332e7c29645979456165e51183168b2b2cec2cac38d0b2b13ac2cac55d0a5916463c48b268b1b04bc3d145318a622cea2bac5751e6516062ba8f348af315d479b45718ae23e6a2bacf2b0aeb0cfc79645719f2615c61a08f948abf2cec2afc4f30a59130639884c08a8f095c2a344d789ae3d3a2adc4d71ea1155e26b8f528a9b3d8c2a6c3bd1ec9152e3fd854b9002152e401854b967a151e24d82108a8707942a1c77d030115060f081808843001c210453d900220c2294c7f3164d0e964a983a592a20e9659d83a5874a2cc228fc3290a3f12141ab40c38cda030e0618b268a372ca428dc6af105514662938b3a8a2713b429542f785ee2cba286c7fb1061142640488308a0314b459d44ff8a522cea27ec6af105513e60ca84f988c60722277c00709df11a421044d9925e136649d830a89af3d1c26bc0051e9113565368b2288af1cec22b44d3887e1082268c2570541133e08e84cf8282073a266c11f099b052c0e7413b8aa204ee09d855485c7293c171ca4d05c70b5c171c2e3062d132e09787a2899324d4264c9490615049e09384c982720602262c26d098b099c262c25709872c5459e44c18e5a0c5a25ec0691639023659d808d811a12e6242852684f72cf413dcb1104f709ec58b406182ee01860bc806180c2045e08b830e896f17dc44d44af949e2cca086c10d095f1acc59044ad84ce0c2a255c95f061512a609787a2893b092c24ec265079112562d08b1c89270e74249c39909272c84249c5fd1661124637a84918dc60c5a247caf7167504d609a81c688f713bc23dcad5167911e60e78473831a11ce0ca830e88cb0354232c22303a11176590845d928a117649f845d81e2116e0388b3088b3155c59e44578e82115e0c88457862e11561a0830e88a70dcc229c36d0601014658f805180a2192a228c5551679113e110844f888e1372226cb23089b1bac3d1444b8216112e087844990562ca217ec2fd165d10f680c902886d30da477b443786d23bd221ac3691de510ce1b48ef086c30d846d1443186c23682217c3611b3d10b61b08d9c88570d846cd442986c2366200fc01f1a610d9e1b38d1c884f0d9c68d442586ce3462211c3671a2d107e1b38d1486cb0d9467b441d86ca33d220dc36519e510661b28cf0882f0d9467740338066339220ac03319c50d761ae8cc888270d74663435986b23282208c359193d103e6408c84881b3204641435b86b631d2205c35b18e50d561aa8c6488130d54631435386a63152039c0731885101e0398c4086bf0d7c618440586be30ba1a8c35118090fd61a88c02869f0d3c5f943f3869e2fc21f7d01b17b90fb659b8a9487cb2cdc53943e1966e1e6a1efcb2d0b010f6e59a84fe87af2cd427e42c196560b0200ccb2b00310f3e35f8b1e879320c459443c5805e2c721e1c49b07831e241e0c795042d0ece59183a38dd21e8a1c4cb1f071317243254387942229521c2c8b3070b28b452b43838b720e0e315838390a216ca1c0c5bf163902661fc809981320ff21bfcb2f06ff0a9c1bfc32f05e50dee5618af286e307840e343699dd20da60008eea86c336541b0c3251b2d00ce1ae8033999a00ce019836086bb0d641aec35d06d100ce1ae8033806632921accc8106b30d64643435d86b20d761ae8c8a86d3328c1b4ccab19650d661ac836986b631da1acc35906d30d54633435986a60d661ac8c5686a701cc1a9c353188901ce61e8073987e01be039806f964201be2fc806f80de2c7200fc367003f007c68f43679a220d9e1938d12803f00cc00fc35d003f32ac00fc01f06cf32d41b3cca506cf3204644401f86ca007e00f836786a60d9e1ac836786aa0d9e1ae836786b60d9e686836799560d9e687836799ee0d9e1b5836799c60d9e665836786ce0da6622836998ae0da61b4837198ce0dc663b8c8a86d733f41b5ccfb06d733441b5cb7519a50da61a9836986b20da61aa836986b60da66658369999a0da6659836999460da61b38369988a0da662b836998ce0da663b83699902321a1b3ccbb06cf32e41b3ccfd06cf33ec1b3cc3d06cf30fc1b3c0d106cf19fc590401f86ca007e00f8cf886cb33ac1b2c32319d9007e00f836586ba)) (q (ReplayFast.packedGroup 6 0x136c10f41af848a2c9a0b2c67f02cb1b040b2c1af02cb09740b2c4a702cb1b0c0b2c91302cb0c2c0b2c3ed02cb1e340b2c61f02cb1eb40b2c5930c9d053e3278b1e819b1dec066c777019b2ce400ecb29003b15b436d40199646006617d801985ca006659980198666006659d80198d2a006617580198d2200663a4801983ca006600e8019873a0066087801994ae00665e3801985a6006634c801985f2006614f8019853200660a78019965200664118019967200662b380198032033606280cd80de033603880cd8d56033634e80cd966203364ef80cd914203364f180cd846203362c280cd92b203364aa80cd84ee033613880cd8a52033633f80cd89da03362fc852c818b0744062c12f0f590076344801d8d06007634e801d88d6072a00ccb3b00332ce400cc56700330bac00cc2e500332ccc00cc33300331a4400cc1e500331d2400cc69500330e7400cc2fb0033006400ecb97003b2cbc00ec6ab003b074400ec5c5003b03c400ec12f003b2db400ec5af003b114c00ec0cb0a59006659d8019967200662b3801985d6006617280199666006619980198d2200660f280198e92006634a8019873a006652b801985a6006617d801985f20066004801987fe006600c801d965e0076355801d839600760e8801d88ce0076097801d824a0076187801d8b5e0076296801d89ca007629a801b89461b0200ccb3b00330e7400ccb390033159c00cc3ff003301fc00cc2eb00330b9400ccb3300330ccc00cc6910033079400cc74900331a5400cca5700332f1c00cc2d30033079c00cc2fb0033002400cc2ad00330a6400cc32f00330cd400ccb310033006400dc86100371aac00dc8a10037072c00dc1d10037059400dc467003704bc00dc1250037006c00ec30f003b29d400ec5af003b160c00ec52d003b139400ec745003b14d400ec4a3003b18143a140199662006659d8019873a006659c80198ace00661ff80198d2a0066172801985d6006617d801985f2006614f8019853200664ef801993c600662c2801992b2006653b8019803600660e8801980de006634e801991420066118801992aa0066002801984ee006613880198cfe006634380198fce00663c480198f2a006200dc12f003704ac00dcb1d00371a5c00dcb3900372cec00dc4a9003716bc00dc23b07c900661dd8019967600662ae8019873a00660048019855a00660e7801983a20066233801980d2006603180198cc2006658e801982fa00660228019967e0066135801983ba006623a80198a7600662a28019861e00662968019841e00660918019890e006602180198f46006633880198b1e006604b80198032006e079801b80360076062801d803a0332343cb270d0f2cec343c4ed0d0f2c9c343c2630d0f07b412246838d121a0e34386828bf3121c3d4414f821e053e414814f8ad6053e14a814f84422ce209ec13d029f053c1874333866617e219bc1e5066f0cdc34846df8d221b7e5e38a568dbb119c18746db84420a5236cc5670d7118c664a86318c62325a36bc00306151b5645b8a568da70744369cb63039d19d633a81ce8d5701c435546d185a61b12367cb5501e11b361c786cd872e0c022cdc59b16391b2e25386c0888f2be459d42f585ea111e5a882fc85970b2c59742d3888e2ce2165c0490597077c165c1e305970bd4165c2cb05a70b4c59f46c986be01ca362ca5516651b0658b8b3c8d730ddc1fc42db9cde0b6e4258e70859f3a04167ce83059f0b3c16dc2db167d1aae59886ab80de1aae03486a791421a9641d8b1c8c27184c59946a396421a8e59386a38cd21a8e07986a384821a8e12386a389e61a8e01e83008d430cdc34846978d2e1a0a19bc3370d432ccc350c613165d1a7e30f869f8c5e0c2a34cc2e50d330be434cc9850d331a64342469d80de1a7603886828d372c6459e46998d321a6e0f2869b85ca1a6e4c3869b85d61a4234cc2fb0d330b9434cc9850d33261c34cc6990d371a0c34dc46b0d371a5434dc2eb0d371a6c34ecb210d3b01c434ec1cb0d3b1d24348469b8d622c7a34cc9870d33261434cc2e50d330bec34cc74f0d331a5434cc6990d37079434dc06f0d37072c34dc1d10d3711ac34dc12b0d371a5c58e4699930e1a66172869985d61a4234bcb310d2f2efc45146958e821a560cb8b268d232944599468595e62cea341c89f166119fe5898b3c8c9b193458f467d8d5e2c8233dcaf5167519de5988677862a19de5ac831a8ceb2d5c0e54671875619c61d88300879f0f3c338c39d01e519a6058866981720c02333c8b70ccf26fc52c4661828e198609c830e8a5714ac59d44dd8936137232fc2210cbf191c58f465d965219761e7882e8cb707b43d6465984ca19664018b268cab2cc432ac2710cab09e445140518c96014602886558b962cba323cb290c8f1abc41746458d5e19161ce85c48c8701c40764565965215962b2864384ae0a5a320c8f50c8323f4185463b921e1372061c38b01870eac20140c18182030e06183008c73204431cc8090c7304e431bc1e9043118d609f8635828a2cfa314c801105d188e1218b268c2f2c7430bc5a30c2f2ef42ce461583da085a188c3111661184e52a861397a22942308c3a31645183e032860f831a183e1e08b2688bb250c22e460d8d2e2c82304c6af0c132c84304c0690c130e7407645d788da) (ReplayFast.packedGroup 6 0x3e607c830e8ec3170458f475791362cc223dc4fb08f711ec59347538652237a35bc24b0d6f095c35bcb270d6f2b0c59e46a796721a9e2b186a78936138216ec2dd0d4d0c9634683258c1a0c96115832584ee1ada0eec32503b91d463c48600869f0d3c60c46738ce636a23a7c6731b551d363398dac8e97380470247499c02381a3a3ce011c051d167148e2c8e8738a471747419c5238aa129c2531c791cfe1298e3e8e7b094c71d464f8c9e3c9230fc61f1eb91cee3398dae8e7319cc6d847379c02382239ace011c151cc67008e0c8e5f38a4718472d9c5238ca38ece291c691c6e1298e408e33094c72147178c9e3c9a38ac64f1e511c4e30f8f5e8e1f187c7b046058c0a3e422fcc5f91f49164e2c98fae8e1b19cc6d9458d84a639122c5c58d1ffd00ce0198d2e819b03347ef44778b163fa200fc01f1a910ef636083bd877a2c6a0a3c43b028f051c0bf447188e211de23b830e8e172844385ca0d0e17116c0e4470794221c1e506870788b6071a382c0690b991c0e038870388d6071a121c66904851c065998701941e1c063bb8a4c8dff1bac37fc6e90dff2c7437fc06902691bf659e86fd84921bf61278b1489c3138459c46fb8df21bee37383168def243c58f46f1949a2cca372c06f0dcb1b1c372c60d0dcb24dc35b46db926e1a7a359c94d0d651b1e03786c780e21a32361c2dd062d127e24f84e68d6f069418546b3941a2bea353c1d5062d1a765068b308d332c8c34cc78d0f591a5e37586978dd21a5e3778697963a1a5e03481c88d2b0bac18b4687967a1a1e2768b2687470e8c591468391e613622cfcb230b3f1e343d44539894e14e629c8b188aab066c2aac1a10a5114de3c487ac882b14dc20acb3d082b129c20ac25916290fce33183f38cd60c2a1b5cb3106d701b42e943678dda0d9e37085b086cb167c58e40539672014e1108053888a136a021c221167100be2ef802f963a00be029802f808600be10b802f82a600be0ae802e86bf0dcc1afcb3d06bf114c1afc67106bf13ac2aa435196720d4626d835185a62932013cb1d004f009c1a8cb4b005902f605e830080e732ac658401f803e00ce1b38033806601ce1ac8073881e01ce1ad807386aa01ce1a9807380e60d461af8351869e0d4660c8351982a0d461a88365963a0d960258c1286a300cc1a8c35906a3103c1a8c35b06a30d541a8c35306a301cc1a8c35f06a30d3c1a8cc1906a330541a8cb1f06a31704609403380660d461ae8351995632c2019c03306a3342c1a8c41d06a334241a8c36b19bd0d3e1a8834f869e0d961f7836597b60d965ec836587e60d965f58365969a2fb2019c365006700cc20ac413082b32ec20accb9082b1054341ccd10d072dc466946739b4a19ce0f28da684a719cc129cb2704a71a0c129cb2904a738e4129c2531c6d19ce3398687967a1a1e71c8687902e38da341ce390d07196471b46739c7219ce1378e368c9f3c74327c3291e3d187e30f864f9642193e7ab864f873e3d5230fcf570c3f0e947aa46059f1218160038f8a8bf33e7c2fcc2d31f39164e7d3859380123ea22c6c58d0b272c9c2c9c5930bf32cec2fccff90bf311ec7fb45939fee164e7fc85938b1a163e5668b268b1b3fe42c6c4fb1fed03367eb80cd819a163659d858d89aa3f622c5cfe10b173f8c2534587873a161e1cf868488eb121c23a40ed964203b607880ed81da161e5b6858787f2161e1fe85878132161e045858781920c022c2c21b0541160e7378583907a39c22a2ce810a8b3a0c2a2c8590a8b213c5a0453b8cc205e2293c0bf0a4f02dc10744a989ca12a65c584da89472c9c251c67309471e4c294447595d6149a0b2cb2702cb1fec0b24005800a0c2a1f6c21f07db138c1f6c49b0d950f96134830a866f2c8419bcb31066f03c419bc0f3066f01bc19bcb550d4d0bee3d68b2285f3403c80842e5843e0b9624d84e2848b02cc122c0bd08a505963c48528821f163459140ff822603fe35b8b28819b3f5c066c4871fb1006e59d801b929a1a1200ccb3900332c7c00cc01900372c8400dc2eb00370b9400dc6b300371abc00dc33700390066175801985ca0066599801986660066348801985f6006617c80198012006608780198032006e066801b8d2a006e0f2801b9672006e00e801b9046006e591801b82ca006e597801b8d56006e0e5801b83a2006e07f801b824a006e187801b9666006e199801b8d22006e0f2801b8396006e0f3801b9672006e00d824594ae09161698245848a0f965d383e589c6087a122cb33048b0ccc122ca57048b0b4c135418f84e20c2a0b2c2eb02cb0b940b2cb3302cb0ccc0b2c69102cb295c0b2c10f02cb03340b2cbc702cb07940b2cb3902cb00740b2c82302cb00640b2cb2302cb0b4c0b2c18f02cb00240b2cb9702cb0cbc0b2c165048b0494122c12d048b0c3c122c24504d50a7e54686c08037125c00d426b967209ae10f826b8942137a122ca6d0995059617d816585ca059634181659662059634a81658d320596175816585f2059614f8165853205960e7816583a20596037816580d2059635581658d3a05964508165963a05964ef8165926605964a3816593c205964f2816593ce05962c181658b0e05962c58165952e05963638165922a05960b281e794da079e290848e82cb2ce40b2c10f02cb05940f3c56103cf))) (q (q (ReplayFast.packedGroup 6 0x3a321a3c417068d094e12983548aeb105c1aa45059ba61c32207cdd3081d10162028dba87130e246b445039a9e35a2211cd4f1add10666938d3887eb349c69f435386a60fd21adc35b07e90d1630f834386860d161a2825384a6101e2c684078b12101e2c08407880e10662bc83898aea0e2628283898a060e261a9842286b31abc1c4435386b210621a7c34f06a510461a7841080e70d3c039464f869e1d3230fc34f0e750d0e1a78342868b0d3c1a24253869e094a2c6c34f0ce516261a7864e8b030d3c30f4407869e101a2bcc34f0b1915d61a785808a0b0d3c2bc4503869e15d2211c34f084510661a7841888ef0d3c23b4359869e0d62258ca390b11120656d879c88ff120423f42c789620b1a1aec5050a0501ce039835c8e9b01cc661441188221d3223bc477197d0d4e1a98cbe8e9b0d4c662435986a60d622c5c58b201103367e180cc8aaf155c7dc47478e8e3ee226bc4d70e991d163a2874c8f8f135c7b847c58e8a3dc21b4cecd06d11d0e76687428f873b2c3a147c19d323ac23ddce971d611ce674c8eb28017002c73f471b8e7239fa216c71b08591cc638d87308e331c6439847b99b96378a302cdcb1bc90d866bd83608ae335ec302401f803e358220ec01f1abd104e209841c86bb0d742b8447788ee32ba1a9c353195d1ede806901087df2fac1f7474f97da0fba1a6cbeb06991d265f6834c886310c43a4474d88623dca3a5c4311ed910be2178f688e9310bc7b7435386a6326a039c35300e511de1a984768b173fcc2c540cd9f9a03322abcf810aad1d1e7bf855689af3c4426b47459e1e135a1b4cee706d11d0e7728368886f3b8c21b47419dc210da21acedf08691cfe76e843488673b6c219473d9db210ca39dc73b1d110d0e1a18e768e770d0c739400b9cbe002a39cce5d00150d2e72c834a8693395c1a447379caa0d221a3ce53068d1cd67288346868b1cd41a243559c9a0d121a1c35506851cd61aa8e4e885b389c21647319c4a10b2215ce2308551cbe710842a8853387c214472d9c3a10a220fce1b083d1c7670c841e84a71c7412944179c2a094a1aac355082d1c761aa8e168e3737fc39847199bfa1cc238bcdfb0e691c566fc87348e2737dc39b470f9bea1cda386cdf30e911b266f887488ce719cc3a5440f9bda1d2a1aac355081d19ce6f7835586aa3742327cdd506ab0d546dc461f86aa36f21b0cd9106c118166c98360881b363c20645f99b1a1032205cd8b0815164e6c4840a8813361c204458f9b0a1022203c58f080d10166c0840686ab0d54202458f9b060d561aa8d668b1b35ac1aac3551a9916066a8835586aa34da2bccd3b06ab0d54692457586aa34a2213cd07084d10966828424884715d421143f59a02108a1aac35507e915d61aa8d02883b338420e457199be107220dccdd0835156e66d841a8833156c20c435b99ae10621aac35506b5156e66c835586aa32f21acc355198101ce1ac8072882310440394355995a0d561aa8c9888ef0d5464e434f869e1b2221ed01708790fbe5ec83ee869b2f6c1f740cd88ee03361a680cc8aaf164c2abc5f90aaf15c42abcf870c09135e26b870e886310c4389442f885e187a26bc5750aad10c6218855a885f10bc26b45758aea3d12218c4311e8510be2178f408aeb16342bc443188621602217c42f0ae9163678d871488633c6438b442f9e2e193a1a1ce4b068510b638e858c88571cb438c44298e5e1c6a20fc7430e7d094e3a28252882f1cf420bce130e81103e6f5874686c30d84386440d88621ce2205c42f0e751026216874c880f10ac3a744058ce610166bf842887eb33fc20f435b99aa105a1a9c353081d0d561aa840c86a70d4c1ad435587ea102a1a9c35306a90fd620483f598a60fd620383f5982e10121f7c3f507df0fbc5f744fb89f6163a1bcc3790f671bdc59747af890e2cea372c0710dc919163d48b2287db0fb459c435f974e0d7a304c6bf0c110f3e35f864487130f3c590405180a22c7a171c2e31665044e08983888e0f283c383465d8c522ca22f7c10b0cb916de32c85ee8a7316dc59444d3800e134a286c50d16510e161c28b32889f113c59c44a989522ce227ac4f50a7104ee09d8b3c848f091c593424184822c9a091c327024508f611e8b268aa3154459e47ad8fee2c9a3d5c82f16511e9e52b8b328f4b20b4594479f8fde2c9a3cdc7f1164d136e26d8b388f332c4459e46938d262c82016c02d163900a60148b1c8f1f1fd4593478d8f4e2c8a3c3c7a916451a3e3478b208f0b2bbc59d4619801227ea1c1c0030c310c7618e83828eff0d044dd432390e22cba081c3230205154e2a98b3c847f08fc59345598ab22cf23bdc8a116611dd64518b308ee321dc597459d800e2692190c59d163901f6190807c852f0a5c594429d853a2ca2272c4e51671137e26f8b3889c7138c59c4295852a2ca214dc29b165114be2978b3a8d1b1a3459045a38b462c72078c0f11641192e3258b1e8ca7194c58f476f8f4a2c8a3b6c7a3164503ce0798b20862b0c54598435786520d5a18dc31b16610c6618c8b3081df03bc59046518ca22c7a305c3210c151dae43a8b2e8ed321bc597476790e62cba175c86d165d0b7617582dc8ecb2c843b2c9430ec71ad43494457833a115a0eacb2703ab07543b1c1d70fe903e60e580f9838e03e60ca80f9831a) (ReplayFast.packedGroup 6 0x5ae1ff816b87f205ae199816b82d6121e24384bd904612f60f284bd948e12f651f84bd838e12f626684bd8d8212f63f784bd85be12f63b384bd888a17a2243cb3d090f159c243cb21090f0e74243c3f9090f0ccc243c46d090f1d6c243c12f090f0234243c455090f0f24243cb2f090f0784243c1c7090f1fbc243ca25090f26fc257416b818e05ae2b3816b88da05ae097816b964205ae1ce816b88f605ae276816b8f9e05ae3ce816b876205ae3ee816b8e1a05ae1e4816b965e05ae593816b8eb605ae162816b83ca05ae523816b8ee605ae25e816b838e05ae3b3816b88ae05ae037816b8fde05ae42a816b909a05ae3cd816b892a05ae0b58b4087032ccc1c0cb39070303141c0c46d07031d6c1c0c12f07031abc1c0cb210703121c1c0ca49070307941c0c3810c8b1334322c4450bd1121e5998487818a121e59c84878fe2121e59e84878d7a121e2b3848788da121e3ad8487825e121e35784879642121e1ce84878d7e121e0468487965e121e3ef848788aa121e1e4848783c2121e0e3848780d2121e3f78487963a121e4df876088ab11b422ac75b08ab04bc22acb2108ab1f6c22ac80108ab2c9c22ac21f08ab127422ac7eb08ab2cc422ac9ff08ab1154243c7d5090f051c23c408d967a02362b3808d88da0236162808d964202361ce808d88f602361bb808d8db20236197808d87fe0236199808d966202364ff808d941a023604684878a32121e24386458c8a1fd60e287f5862e1fd62d887f586821fd625787f585a21fd636087f58d361fd63ed87f590021fd61da87f5861e1fd659387f583d21fd624e87f5831a1fce33482468fe31af43f8c5670fe311b43f8c75b0fe304bc3f8c6af0fe32c843f8c39d0fe31afc3f8c7cf0fe32cbc3f8c7df0fe31e743f8c7dd0fe30f241c0cb2f070307941c0ca470703071c1c0c2eb070301a41c047dd84421f760f084d08f3b13b43cecb270f3b13a43cec4eb0f3b1a1c3cec26f0f3b087c3cec6610f3b126c3cec3c30f3b177c3cec4530f391f3e27687cf964e1f3e1bb87cf888a1f3e3e787dd8f121f723f7c0690fdf01c43f7cb310fdf2c743f7c9ff0df51156593845583921156034845581aa115658e8455848e115637d845583d211523f5cb210fd701c43f5c7030fd71f540e4444f9642113e1ce844f8ace113e1fc844f9666113e199844f87fe113e3f1844f9666113e378844f8d22113e1e4844f857e113e22787eb84421fae29a87eb89b61fae59e87eb890e1faa33cc6790f351fae2d887eb838a19123e3cead0f8f3aa43e3cec70f8f3b0c3e3c7410f8f1cfc3e3cf0b0f8f3c1c3e3c7c70fd71d2c3f5cf7b0e8d031606287eb8d7a1fae35787eb96421fae1ce87eb8d7e1fae59c87eb8ace1fae3f587ef85a61fbe22287ef96661fbe59787ef8de21f7e3ef8b208fd72ce43f5c0c50fd704bc3f5c6bd0fd71abc3f5cb210fd71afc3f5c7e30fd70f243f5c1e10fd717a43f5c4610fd7052c25e47dd96721f7610f87dd8ace1f7627587dd89d21f7624d87dd8cc21f762f087dd8fba114a3f3c23b06151f3e59c87cf8ace1f3e1ff87cf8a6a1f3e3e787868fc72ce43f1c5670fc704bc3f1c39d0fc71f6c3f1c6870fc7087c3f1c6610fc705ec3f1cb330fc71f8c3f3cb2f0fcf184c3f3c7e70fd72cf43f5c8010fd728743f5cb270fd713cc3f5c7eb0fdf28943f7c6fb16391fae59c87eb81261fae38687eb88a61fae25285e08fcf2ce43f3c5670fcf13ac3f3c49b0fcf09bc3f3c5e10fcf177c22947e396721f8e10f87e38ace1f8e1bb87e38db21f8e02487e38bc21f8e35087e3963a1f8e24d87e38dce1f8e37c87e08d0f1fec343c8090d0d1f862d88b3c830b061418747df86661f7e45b87df88b603b23eec03d0fbb00e410947db89d21f6e27887db967a1f6e4008b268fab069c3eac23501e11f463ac81c68f9320343e4c7fd0d0d1d36593874d8f121e3a25ec1cf097b074c25ec6f3097917a633085e9843e05fa062c12f018b1d54062c1e5018b1334062c6af018b2c84062c703018b1af4062c39d018b1afc062c47b018b2ccc062cb39018b159c062c74d018b0de4062c3ff018b0fe4062c07f018b031c062c333018b1f24062c7cb018b00dc062c21f018b051c062c17f018b1cec062c30f018b0b4c062c339018b0c9c062c7a7018b0cec062c35d018b03142f4c5e90fa32cf43e8c3d70fa316c43e8c18d0fa31be43e8c4bd03a117a627685e98a7e17a2062c327018b2ce4062c21f018b031c062c12f018b1d54062c1e5018b1334062cb21018b11ec062c79d018b2cf4062c3d7018b16c4062c18d018b1be4062c4bd01891e7659c879d8ace1e7624d879d8f3a13823e7c48709c91f2609787c9899a19823a6cb390e9b2ccc3a6c6af0e9b2c843a6c12f0e9b1d543a6c1e50e9b1c0c3a6cb310e9b1f243a6c7cb0e9b012c3a6c74d043d1f3627687cd967a1f362d886c08f9705f43e5cb8303011f2609787c98eaa1f260f287c9899a19823cec4870c891d862df82ea8e9b07943a6c17f0e9b1cec3a6c2d30e9b2cbc3a6c8b705d51cee0f2873b8a861cee5ae817e8097012c39dc76116391c36049870d812a0c02044c0890e1b021c386cb390e1b087c386c4530ce71294270461f8ce2163622983fe8b130df459c45819d423b022bccea11d75105e73a8e8686870d0c74643559cea)) (q (ReplayFast.packedGroup 6 0x2c7404cc6e70131113e35e844f8d5e113e590844f873a113e2b3844f8906113e233844f8882113e210844f8d7e113e381844f8566113e038844f8fd6113e3c1844f83c2113e1e7844f81e2113e593844f8792113e01d844f8196113e400844f8c3e2cf204cc567013311ec04cc099089f2c9c227c44f08ab2cf422ac5b108ab20041f6444f8ace0b921efc7e10b750cde499830a81332c7404cc84b01331af404cc6af01332c8404cc39d0133159c04cc5190133283404cc6bf013311ec04cc4ed013313cc04cc7eb01332cf404cc5b10133026419bc333066f0cdc1efcb2f07bf0f7c227c235089f073c227c7830c250f7e58e83df965e0f7e2df83df90960f7e2b383df8d5e0f7e59083df873a0f7e35f83df81e20f7e03783df8eae0f7e4a383df92660f7e25483df86f20f7e22983df8ed60f7e00183df86160f7e134814e866f0ddc19bc6a1066f139419bc8230d95026650680998ace02665908099873a026636c809987f2026604c833781da0cde597833786f20cde1b9833788a60cde334833780de0cde3ef83378b7e0cde0a7833780060cde19b83df8eae0f7e3b583df84e60f7e4a383e486bf02c41afc66906bf114c1acc3ff06b302dc272433d89460c2a160c3ff05832e5c1fe40ab8aba02ae2b580ab81562cf2107c8b7166106e635781b9964206e61ce81b98d7e06e63678358815720041e4408d811a02ae05581b98de606e63048b1c818b16c434840ab966602ae35e80ab967202ae2b380ab8d5e02ae59080ab873a02ae35f80ab811a02ae07980ab8b8a02ae06580ab825e02ae23d80ab8c1202ae03880ab80ce02ae58e80ab966202ae37380ab8df202ae05580c5866603160dc80c5899a03161af80c5843e031633080c58bd203160c080c585a6031622280c58096031659780c59076031617580c586f203161ff80c580fe031616080c58672031628f80c5867603161ae80c587ae0316062820f8a7e083e29a820e858f16c433f42c196620b0658e82c190960b0617382c185820b1e19c82c7858e0cf21afc56706bf032c1afc47b06bf13b41afc23506bf02c41afcb3d06bf073c1afc45306bf16c41afc51106bf11b41afc69106bf1e9c1afc82306bf0b4c1afc6cb09c906e635781b9964206e603881b9966206e635f81b98d7a06e606581b983c206e60f281b983720d7e1ef835f964e0d7e227835f86be115629e8b3c86bf087c1afc49b06bf0f241afc6bd06bf159c1afc6af06bf2c841afc39d06bf1afc1afc80106bf152c1afc26f06bf00fc1afc35f08ab187c22ac48509c1113e330844f8fb60f221efc56707bf032c1efc39d07bf13b41efc0b107bf2cf41efc5b107bf0f241efc69107bf02941efca0d07bf12e418040ab963a02ae37c80ab8dce02ae35780ab964202ae03880ab966202ae35e80ab8ace02ae03780ab873a02ae35f80ab8d5202ae36c80ab87f202ae04c80ab965e02ae1bc80ab86e602ae22980ab848a02ae45b80ab907602ae2df80ab829e02ae33480ab800602ae01f80ab80aa02ae0b280ab8ed602ae17580ab892a02ae13480ab82b202ae31e80ab937e02ae31f80ab8fde02ae18b80ab896202ae35580ab910a0f7a02ec05d015702ac2c6420f8166083e0b2820f80ae083e01f820e8467011459f40a792da0c2a012c025167d02963ed80a58d0e029640080a5964e029633080a5893a029611980a58a4e02961ff80a5814a029e053820e818b2ee4243408d825e0236357808d964202361ce808d8d7e023623d808d818a0236166808d96720236046844f8eaa113e411844f83ca113e381844f899a113e598844f889e11565978455888a17a2227cb21089f20ec227c837089f2c74227cb55089f03c4227c1d1089f032c227c235089f1c34227cb27089f128c227c33f089f115c227c67906150236357808d8d7a023635f808d818a023659c808d966602363ce808d967a02362b3808d859a0236590808d873a023623d808d811a113e597844f8fbe113e22d844f88aa113e309844f8de2113e2d8844f85a6113e0e2844f8386113e22787cf8fc61f3e3c787cf89e6114a22ac12f08ab2c8422ac75b08ab11b422ac4550f9f0f243e7c1e10f9f1c0c3e7c1c70f9f2cc43e7c0690d4902361bb808d888a0236046844e8f3b13ac3cec6af0f3b1af43cec6bf0f3b03143cecb390f3b159c3cec12f0f3b2c843cec39d0f3b1e743e7c7550f9f07943e7c7030f9f2cc43e7c7cf0fe32cbc3f8c45b0fe320ec3f8c61f0fe3025458e47cf8d7a1f3e35787cf96421f3e1ce87cf8d7e1f3a3cec4eb0f3b1abc3cec6bd0f3b1afc3cec0c50f3b2ce43cec5670f3b04bc3cecb210f3b0e743cec7f10f3b2cbc3cec45b0f3b187c3cec0950f3b2c743cec6f30f3b20ec3cecb310f3b1c0c3cec1e10f3b1e741e4445b9642116e049845b8076116e58e845b81e2116e41d845a8fe31abc3f8c6bd0fe31afc3f8cb390fe32c843f8c39d0f9d1f7611087dd83c20a823e3cb270f8f115c3c7476181160c02324c61d0615191602283bf87720efe1df8b3e8c5b3adc316c8831d6912f674a84bd9d2212f63e187c6890f19c41ff4381843613420b5c62d1681031609780c58d7a031635780c5964203161ce80c58d76031635f80c58d52031623d80c5818a05ae3ad816b88da05ae59c816b8ace05ae599816b870205ae1bc816b8c92) (q (ReplayFast.packedGroup 6 0x39bc154c2a91ce1065e6b28197832e358a30ac3c10c2b185459347e396421f8e33480f28fab0a9421045b785460d5a17ac2f5165d0dfe597837f8bea0dfe2fe837f963a0dfe598837f80920dfa2a8cb3d0aa309bc2a8453b8c0214ee2db853b84de2cf2098cb4f026304c429d47d180961f462de81788f9f0a3c2244625982618960258c148c3736d430dc1ed1b6d174675b85d19d6a17462e8861b9106186e30d86258c4a0c2a2e8ceb70ba33ad42e8c5d10f9f21f45a0479d9f7a1e762cb8fba8f072c743c1c5b50f07180c3c1c1590371052669a8149829234ca0bec17702fb2df40be46d9825e1db2367cb270d9f0634367c1e9048d19e658e867980de19e603886798b3619e64258b30891b123433cc2ab08410d660c983588cab16fc32544ab92c612aa31fc6510147028c31fc09d060118f619986f08c2f03bc304c1a7048d168659885a180da168205dccbb017702ec65c45d19d6e17464448eb48b4708542d1c119043116862e88b30811b0234591454b8b621b2a29ac1c50a6b070c3c7451f857e1bc21afc35f0d8912b60cd84ac86cb018c1b2c0b501e10d6603181c8867b198410841b9963a06e61b281b9977e168a052c06f0fa1026659780998b7e026641d82ea811b1af4046c6af011b2c84046c39d011b1afc046c33d011b142c046c511011b2ce4046c08d01332c7404cc1b9013301a404cc0cb01330f3c04cc03b01331c3404cc4530133029404cc3ff013302dc04ccb8309c1023619e808d96720236288808d8a16023604680998d5e0266590809981320d66304835989520d6622283598a962cba04cc6bd01332ccc04cc35901330ccc04cc33d013311b404ccb390133144404cc50b0133023404cc6af01332c8404cc39d01331afc04cc47b01330f3c04cc0f1013300ec04cc0cb0133114c04cc3ff01330bec04cc51f0133208c04cc5a101330b4c04ccb830133111404cc4e10133129c04cc5350133130c04cc0e7013311ac04cc0990c2f2cbc30bc5bf0c2f2cc430bc83b0c2f0d9430bc2eb0c2f195430bc1ab0c81168622984a88a3f12a428fc2d30de10d6619e835996720d662858359811a0d6635e83598d5e0d665908359873a0d6635f835987f20d66076835980d20d663048b1c814b0db41ac4099819602661ce809988f6026638680998126026604a80998132029630f80a5967a029626180a59046029222ac5b10f4d0cf6357833d96420cf62d0833d96660cf619e8455963a115603485d8867b1af419ec6af067b2c8419ec39d067b2ce419ec567067b168419ec08d067b1afc19ecb33067b1ddc19ec5af067b146419ec823067b11ec19ec76d067b29ac19ec609067b0ffc19ec4a9067b2e0c19ec445067b138419ecb2f067b129c19ec535067b16fc19ec4c3067b2cf419ec51f067b25cc19ec96d067b03c419ec455067918263578609964218261ce86098d7e18261bb8609965e18262df86098a3e18261e7860981e2182606586098076114a2d0cb330b431af42d0cb390b43159c2d0c08d0b431abc2d0cb210b430e742d0c6bf0b4316bc2d0c5190b431684304cb1d0c1306e4304c0690c131db4304c6090c2f025430bc0930c2f032c30bc0ed0c2f2ba430bc3010c2f114c30bc3330c2f0ffc30bc0b70c2f139430bc2d30de1168635e85a18d5e168659085a1873a168659c85a18ace168635f85a1811a168659985a18b5e168628c85a18b42185e59786178b7e185e28f861781e2185e0658617879e185e01d861788a6185e3ef86178eda185e57486178de2185e16984a88b4316bc2d0c5670b430ddc2d0c4450951163625085e08a0f3d8c283c0a71ec911fe23f85068a9716fc28fc06f0a3f01c428fc0690a3d149e59884b189622c7228fc59b0a3f20ec59844b18b7e1682053c973014d116e190845b9096116a243cfbd090f28c47dd445b8c2e116e2d1845b80960bca22ac0f108ab08d422ac1c9089f2dec0e5435f97aa12ba15ec6d9165d0266180809988a602661da83fe811b1af4046c6af011b2c84046c39d011b1afc046c08d01331bac04cc6e101331bb404ccb1d013306e404cc0690133182404cc0cb0133024c04cc09501332ce404cc567013303b404cc61f01332cf404cc099057b11b415ecb33057b1df415ec3330189026635780998d7e026635e8099811a02665908099873a026659c80998ace02663758099963a02663048099812602660dc80998196026604a80998c3e026659e80998e1a0266229809987fe02661da80998dda0266370809988f6026637f80998d2e02663ea8099964e02664008099858e2cca046c6bd011b1abc046cb21011b0e74046c6bf011b11ec046c12f011b023404cc00701332ce404cc5670133120c04cc44101332ccc04cc099057b1bcc15ec6e3057b1ddc15ecb1d057b06e415ec0cb057b0af41afc0fd06bf0d7c227cb27089f0b94227c44f16790d7e2b3835f873a0d7e058835f86be11562298455812a147a15ec0cb057b110415ec007057b108415ec2bd08ab0d7c22acb2708ab0b9422acb3d089f16c4227c801089f1b2c227c3c9089f08842714099811a026659c8099890602662b380998d5e026659080998132113e0dc844f8c12113e065844f8e1a022204cc12f0133023404ccb3901332ccc04cc44f01332cc404cc4410133120c04cc4670133108404cc0070133) (ReplayFast.packedGroup 6 0x1b761108b3889170e6c2e2446f872e19a2149c801052500163198005800a028a1bec33316650a4e59e86a6851f2004145c49b1679056e23086dc81872c8c061cb3901870a4c061c28f01870a2c061cb1f01871724061c8bb01870df4061cbcf0187042c061c8fd018723d4061cb210187180c061c8c5018720d4061cb3301870ccc061c8b701872304061c8b301872cc4061c15b018711ac061c46f01872cec061c61301871794061c69301870e94061c9370187100c061c30b0187000c061c1a101871e1c061c0c30917223417d40c39672030e061848b8762122e180848b89161a9a2f2c8f50bcb23f42f2c19b0bcb22d42f2c6410bcb0a0434241f391861a320adc86502b72c8c0adc8c702b71bbc0adc1bf02b72c840adc2fb02b71cac0adc32502b722a40adc15b03e707cc2f2c5e51639231e0df88c79642231e43288c79646231e37488c785f6231e39588c7864a231e59988c782b6231e0f988c78be2231e2f588c791662d02462c77d1665230e45a860c91772c7c45dc5c90c95228612c82a0822f019408b453184de14c612b87aa88bf2cec22fc4e908bf117c298489f9186227e45f83f88a5b14b459d486196762186274886188c214c232ac777166518960e886259176071a2b8c3ab07fd12f632a8b1e8863227c218c8a10979101e4508430868b21841a2c62506890d8643083618c4a101a00fc01f06c111de00f8570869f18941a744118c4a1042213c62508ed0fd643083f486a718941a9407380e6109a327c6250c9d1d164508744868721841a1c6250685135e45084d68aaf227c2ab441990c210623a3c89f0e8d1f1645087c48e9722843a5442f914210ba1c4c625071321841c442538c4a094e4308252917b2184695469d90c234b2019c0331a8d0e7e1cd839f8d3a0e7a45dc137117701d41874711917e1c421cfc39f11770e743c2471191861c4645b87118e220fe245ac19b116b09dc185437d86fa1eca458ca0f11630f5c0e348af84de22be59e88af900222be24e8b26801f003c59f4845966621165078844915b12ac456c30b115b2b4c2614031838e00c60e78031806222b603c8b3e902f205c456c801052d22ae59088ab87e61a4a454c06d06e1229e12c88a78d6e131241ec8b91665045e0a08116856301bc158c5fd038d06261588189907a2cba0c2c1890309229658f88a58256229632a8b1c91472cbc451c3c5114700a4451c04b114720f41754579824a15e6096830e883b20dc3a9441390ce15e21b1c93706c72b2c342401f8066007e20e801f9a96007e00f83639a660d8e5bf8d3480e71894039c07306c7334c1b1ccd106c70d8c20948679d9e219e4338ed091433ce4450c3791e75227e599889f9f66227e1eb8fb0806700cc430cd2110c304bc691401f9a8a007a209c64f08250aa6154886190c22cba44ec2750615226e2e4864a913305fc44ccb5d030121a60cb886990d22c9a448c8011069223e5cc84e2911b0d9c59e47df917e1f7a297cb3b0a5f11ec29747d59cde1f561588e708487090c593409b81361f5604f830080571714015c02b01e515de334824087df1fec41a434d869a0fbe2bb83ee8887110c3ea488b807e0852189c31311172e4c18a446d967611b61ce851887af11b41ebca1116750d76197835d87360fe20b0c1611681068e0d1835d835614a219dc3d706770d7419d44c189822c9a444c07103a51306260878e910f128410b48838f261e1a42ec44110b922062318881832a072a43fc4690b9921f63c5886290f3110443cc43b08f121de116887784b60fca238c47108b1163621c858c8fdf2c9c3f7c1e90fdd21d659088758bee1a320eac6b703ab092c0ea4873865a2cfa438c195035d21be741886f972a3a02436ce6f10db0aec738466d997619b63368cb890d736fc6eb48699aca21a622b8d628d870724361c4f90d87063418741d58d8607560ea88698b8621a61708316825303e4094c46302530c3c094c18d025304a40e846df8dbe2cca433ceb710cf2e6c75a46ef8dd61bbe3778867963a219e03681c690c72cf4431c31710c716c4431ca8b0d8115ee1a6857b8af60fba430ce6f10c3210c73848419666210618b88418b6221064df87a68b3b27242cec8410b390dee1bd8b3a90bb10ec18742d78cfe0b5e16b84c290b70aac2694859938221664e583168d1701bc345c82b0d1521567458ea48afb0d342bec57d07dd1a2e34585c490a301fc59f484f8b8a213e5b880f6909b03d4426cb6101e52126334823e908b16c4362483f80c620fe05a80f48c8720ac321c93f0c87250c321c643166120ce1288b3c8d8707543614831916e1c42184ceb706130c2475a45e58bca2d02417c32708e1030633780c0905b2cc4416c8b5101520ae1d2882b929e20ae590871187362cc2060c0c10e231994388c33f06150c667b1831992d23d92090c12106311c26388870890430cac2004807900e2cea2b9c57306150c1675b8305860a3ad2347c06f0d1f01c4347481f816e085240cc1a11033096c185480390060c5a40ac4570395204e69a8813827a34ca256c27d095920467b188119eca20461d68811876a0c02384c709062d202e41d8756900f2b0c33d480588d22cc2401c79b1007076429447f79f7a1fde2388fba8feb2cf43fac251164d1fc633787f18cca0c2a3f7c18d035d1fae066858a8553))))) (q (q (q (ReplayFast.packedGroup 6 0x177c3b048bf888a22fa4c3c3d7130f2b8c29748bf917e2cca4c2c77d1069260e2fb882a917f22fc5974981894e260616984e282430484188496f964225be346896f92de16e24bfcb3b12ff19ec4bfcbd7091d08ee346823b847607ca073c11501cf071c073c0e70b99172e2e58b1e92fb3a2c4bec73f12fb3aac761497b85a6136a3d7c7771069135626a87ae92f3258c597497788c225de278852a92e308644b8cb8d0425003e58e800f878a003e011800e92df25241f9496b8cc2085a014c3c500532d4401448dd91ba2c724b4c3d712d328342954967874a259e1ce88c892cb0e944b2c94d0a5500fe064803f817e00fa3e7c10d0f9f07943e749638cc22262457c1e5115f07843d247a3865a1e8e1d78400813f18d404fc217013f084c04fc25f013f027c59f42158c7e0852384c7a316450cce02488f8857b0ccc15ec8b9057b22dc15e413d8e1204f2141c283115f0794457c8af07912586141896183ca11224afc44512bb231c5974285821a0a1614287aa92b701bc4adc0710abd25662b08b3c92af01bc4abc0710d19255605e8b2e8b83170430149538bfa1a324a8c6af10691fae59c87eb888a17823dbcb3b0f6f283c2474487967a121e3db8487890e1faa189cb31062704dc189c14d0625253e1bb894f965e253e2e48b1e915b0f5c45643a78eda0e9e2d783a789aa2cea1d2c3a5074f0e9c590470980121c22260c4c1129f289436549458eee2cca49ec4c90d1903ae03780ea82e705cc306493b83ea2d0249cc1e51273078422440eb874a03ae075868c926311cc0e84493874a124e2498931873a1a32496c247125b052c2ed492b84d60c3a494ce9d125321bc74d492793ae2cba492c4fb0d09246648c8b2692471294491c36f09bd248659d8921925e24865608684923f247c59d491d923a2cea48fc46b123b0e6428c429b821a0a6e413829b84b20a6a48dc20302fd24665618919900214a2339cb390ce70db4339487389f6176a081c4010207040c43949178b7e245e2e08917965e23e6222817691df11cc0d7410d821a2c7a456c8650de120ae2358b3087af0f5c599469d96421a761d288aa806700cc6ae407380e61a7235fc1ed0edd0e9e41583a7874e2cea086c6bf021b0434594412980da04a222dc45b16391e0e4568b3c83ab09640ea405d8f062c7a02cc05900b91cee3be873a818b03145994325864a2c82467c8cf167923764708b209193237459044d18ac613422d3c5a7165121364648b1e86c70d8c59d467980d219e231ec3d70c791c2e507870a898b09642624847909a2c82052c12f01490d7e1af8b328afb15f458e40ff967203fe59880ff91f203fe07f884791de211e423891786f224561bb8913914a2cba486c1ed035d23e648688f991f2244e594891383c214e2488c4a50601241e1c689078a56241e06383fe91df04bc477c12b11df1114477cb1d11df2cbc477c8ef163d211e486884791f2211e59488478ad2211e59888479292211e5918847921e211e0958847963a211e4238907920e1d4a487ca7109b524361108b28921714440d74907845a043a482c4a1061d24063c8876e91ff045418748f9966223e64a488f9967623e659988f9941a23e659188f994d61e1247bca0d0f090f9675283e59d4e0f961f28e9c91e3200413748ef8b7e169218fc31f168123b659d88ed941a1a12475c76711d7093417548e989aa1382473cb1f11cf190444d48cf84c6233a2a9c55311cf2e342ac48e5888a23961bb84da91c72ca4471c77d089123862fb868c91bf04ac58e45838552160e2c18b3091bb1abc34648db8b9a236e07d81c691b312ac4c448d79652235e35e88d79652235e3fd87aa885f10bc7be48d583c2235636c8176905f20bc2cb426f967a09be137845091a72ca4469c8090f5523461bb8b2e919f126c22c488b9642222e03485c487f701c407643e59d360f96437841686470fec191c6cd0647233c191c3fd06470eac229419f833e0f9205ec323017b2f343b4405780ae222a059c0b3017910de21b88d189ae234678388d18e7e234621a88d190ce3afa467c401119f2eb41fc43b5970a1d7a1d6c3b5075b0eb4467c0a7119f000c18048cd964e2336561878e91972b0418547a38de61e8a40fc0bf103d2326357864a896f2cc425bc83b096d231e59988c78de2227e418889e807f00fc18042df85b20b7e16f86c0917b2cec45ec9430d09157e590855f8d6a22f21c8cb3b07230e442af48c389aa138a45ec9430d19004e58e80138e9e004e0098748884b109445e42bb85762c72399cd650e671ccc6b144d79e16135e26b88c38e96230a42bc8571d0523165078b3290af215c740438b871623161d583fc90db2c8c436c6f30ed90aa643682a985522c72461cf7b0e8d186e6da861b9b6e186e30d88c38f2a2c9a34ac6770d2b0c5434ac31b0d2b01bc34ac59b0d2b210c58e42d785ae1a5634a867e90a73a0c429c8531d0122ee1bb805290cb11ac432c20f1665030e0618b38800b188400240c3963e030e06188658d5e219608688658ada21964328b3291670874446c24b05412196590886590621f7a237c46f01e90fee1b683fb87620fea268c21d09a11bbe59c86ef86da1bbe24c85e08dbb198c36ec66b0c81030e06186dd8dde1b7636e88659672219641a88658ada219612c886583c20a82377c77d1665) (ReplayFast.packedGroup 6 0x17a2504cd65141306446b142b796620ade23482b7856e0c42421cb311087118c42149ed93da10da501cb271407280c12149fb8a0627ee39a89fb880a27ee4ec89fb881e27ee74889fb8aea27ea502c4a5140b0dbc2f04a0383d60c02500c3790bc101d6120807580ea176a446c21b111915de24b8577893215de23985768a270e7428949ff886203324fdceaf13f30d544fcceab13f30f944fbcec913ed005600a8b1c93ef0da421b473d8e7a27524fac737139926d659789b59d3626d62a289b493e71af422449f1967227c624d89f1843e230a059ccbb016702cc65c49b59d5226d24f7cb3b13df24fc3c2402380462c722c7c58f13b527b675289ed93b23a2a4f4c71d13cb1cdc4f2c73513cb27344f24131843e04c23d6c9e908a509be22b826f8f5a09be3cf826f89f609ba4f5cc9513d718cc64b49e9819227a6065826e815f126c057c21f0bc1016605780588c171cd44ec40bd861602f632080bc878b171c30540238082008e3e5802380460f124f3c473121903be07a80ef96e603ba4f2c9d90861278e6e789e38822278e2ad89e3884a278e03989e39aae278e4e989e39a7a278e6a989e39ae6278e20689e3939e278e6ef89e3803e278e38a89e3885a278e38d89e3964e278e70889e38176278e0cb89e38e5e278e1a789e38696278e1ad89e3938e278e20c89e38f820aa24f0c42313c3163c4f0c9db13c3375c4f0c6c913c310a44f0c73713c327344f0c43113c327644f0c73513bf1c744efc41f13bf383c4efc40f13bf065c4eec5030809262e10e898b8936230a014c029163922ee16986f090d722ec59c464d967219361bb87ea817b2cbc05ec64d017b09a405e47d593222cba3e2c2bf0f8b0b3447544d783ca135e09581d085530aa43ea43e585520f92212c86b08490d164c584d685b70b6c1a2c86b068b0aa41a2436185b60d86435836086a721ac1a9435b90d60d6a005c2a90015105e15484168e8b262c3a2434385b60d0e435834286ab0aa41aa47b993161f121c4c86b0711094e16d825390d6094a38dc2a90e35101616d8404803f007c3dcc2db0f71181616d8605803e18124edc2db1b7d27661548e7893ab262c7814033806635d2039c0731a85274e0198d7693a30b6c6e149cf85b6371a4e6c2a91cf5271e1548e7c938b262c78349c393163c2a4e0c0731a81223e7e3848690ab214c42a443f911e1382099c483026710fc099c2af0267119c099c133084126f62b38b3a933b2cf44cec0b1133911be23785c493770a3c4dcc473164d24264818909921226e60298b2e92fb14044bec0fb0a5510c64c584319d2a10c674884319d5e10c676384318e8210c61b4843189ae10c6218897d9e0e25f6494897c936f19643d2434d803e0d36039834d80660d36154834d90d60d3616d834d9aea0d362fc834d9b8e0d366ef834d8c9e0d362ad834d884a0d366a1834d9aae0d366b8834d8b260d366e1834d9bb60d3638b834d8e5e0d361a5834d9cfa0d3669e834d9aa60d366b6834d8b1e0d366df834d9bae0d36389834d8e5a0d3639b834d9cf60d36437834d8f720d36398834d80160d363e0834d963a0d361a7834d86b60d3620c834d8a060d36202834d8a0a0d3638e834d8e6a0d3673c834d9d220d36754834d9d920d361b4834d886e0d36752834d9d160d361aa834d8a8a0d362ba834d869a0d824dace8b136b3a9421bc98b086d186e03881ca8b0701cc2c1c86b0b070b6c2c1c2a90b07262c2c1cd410b07355c2c1cd710b07164c2c1cdc30b07376c2c1c70f0b0710442c1c55b0b0710942c1cd3d0b07354c2c1cd6d0b07163c2c1cdbf0b07375c2c1c6c90b0710a42c1c7370b0739ec2c1cb270b0738442c1c0bb0b071c742c1c34f0b071cd42c1c35b0b0739e42c1c4190b073a442c1c5030b073aa42c1c4050b073b242c1c40f0b070da42c1c5750b070d542c1cea5086f3b1421b4477964e11de05885da803f00cc00fc477003f160c00fcb27003f007c30dc7331af9160e0198583832e11da019c073006700cc2c1cd4102910b6e30d8b228553160c154cb2f05530aa416dc2db166111de6ba8476936705f44d9c12710b926c637b84e08c5318a459449af8e4e26be025817c924f0cbc493c9270c7926b63be844a8a272cec289c55d0a2526ae19589ab86622cfa09ac06d026901ce039886b99fa21ae0868cfa8fab262c3eacb230fab186c3eacdcf0fab35b43eac40b0fab370c3eacddb0fab1c3c3eac72d0fab1cdc3eace7b0fab10c43eace790fab1cd43eac71d0fab140c3eac6c90fab102443542db85b61f563ea8b1c93532c8c4d4c7890f0d269638689a4934f2d5407949a5873a03da4d1c25d06152686570852e85db0bb44d0c2e90d81063e12e818e8e9f2c9c3a7c7890e9f0fcc29440158e9e005600a8748933f0e6c2e2486f9d2a21be756886f9d5e21be74d886f90de3a3a4cec0b9133b19c44cec301133b1264228499b83ca12ba3facacb0feb2b043fa499988d211ca4cbc1cb132f052c2bc49958cc226562318995839a26560a58995828211624c7cb3b131f2ccc4c7c8b7131f28344c7c01b131f263c3d3459d94d2167637c859c932716fc42649919666264645b8991941a1bc24c7c4fb08e311c459e4843862a210e0a681cc8577210c15d498d85a621124a9cb2112a725344a9498b9df6262e1be8ef88ec3)) (q (ReplayFast.packedGroup 6 0x23442bb47d585a61f5622287d491e32cf4478c49b11e3173c47849dd87f227761ff89dd86fa277633886ef818a2cf22f9c6ef0be717cc45d4849964e21262508849894a2126239884891e323c41e444d183c21342316ca751679105e2088417869e105e20d84179a7a105e6a984179ada105e2c784179bae105e36484178e3a105e30584179d16105e75284179d7e105e2c084178c5a105e20b89dd861627762ba89dd8af62772447c069109d2136025884c85e3284459e42ef85de0bc61788176887b223c21e4487890e10f217cc2f9087929d65618a759002130a4eec40f13bb0d4c4ee44b7966212de4a684b68e0b1c1458e48a192a2228645084fc93b3207c12149d38e82274a4eac2db13ab0d0c4eacea713a73b1420949d19ae21032039cd3d00e5104e2c08412939f175c59949cd823227363e8864a893f0a3c1e4436f86de127a1f7c77707dd27163a5842e938324e44e0c467138311844b149b7899a133e267845887cb0d541f248a3963e228e35e8a748cab195450c47b996621ee618987b988c6072a3d9c6cf110d110e23484428e8f0df4348457785a6136a21ac24b136d10ce2bb8b26882710d4209c74508273dec209c40708271cf4209c413086516262c487b28aaf13542abc2d309c510be21785578f72155a3a2c7450e8d164e3dc8746886710cc4ea440d93a61032019c0330b2517e64e9859280e701cc6ac441980e6355a1fac9c11aad0d6e1ad83f486a70d4c20c4347868e276221ac43513890d261a489cc881b10344e745938bf2273a205c40b13a110962c989d08837106c21240e581c20392445c3a5111500a601488a289ef13dc5934131843e04c24acc6af12b1262e2b1898a920f241c59d448b89162c82542c5371645248e4918b38933f267c5904a418eee2902502ca05167102be0578b3889af1ddc26b49b189aa26c21d3c3a7164517062e08b1e92ef25dc59d49178b7a245a0f3c3d703cd132e26a84ca86730df419c4a6d94da2c7a52aca55164d144e2898b3a81df03bc5904a17942e2cea2ceca070b3926be0f289ae887f10fc59c45538aa62cf24bdc4d512f50a1632c828488eb0e9423a48f7967623de4a688f6833b35940cec19d1ac52a0e0c38b3e95031df4540c77715030794540c04b1503245c540c1771503150c540cb1d150301a40734a7f94da29fe3258a7f91f6001253ecb2714fb051c53ec17f14fb17a453ec4cd14fb11cc53ec5cd14fb035411f45d18c5a174253dcf6314f70eb47b24a798d5e29e65268b3094ef2cc453bc39b14ef2cc453bc07114ef0cbc1884a75963e29d65368a758c9629d647d869e84db09b426149db9d5a276e4378e9c881310244ed42c789560b1a245c0710915287e50f858293d31cb44f4c6c913d129ce0028212938f006c59849c38cf210823a0c74113850d2e1a589c694e328844f045d18c561742537c249029d27de75289f68af715ec58e49b3854a258a218c309086104c60938131936604c642e813094db053c536cbc50c05189e35e8626910f1984443c887061d299e319830a94cb141c2c14a63808a0bca4fdc35b13f7375c4fdc41913f71b244fd4a6189f6090a39bcc950e6f325c39bc9eb0e6f18841854627901220d22adce110ab700cc2adc5f90ab7273c2adcddf0ab72c9c2adc0bb0ab7193c2adc55b0c4f1094313c0730c4f34f4313cd590c4f35c4313c5930c4f2744313cddb0c4f1c5c313c72f0c4f0d2c313c9c70c4f1c3c313c72d0c4f1cdc313c9cd0c4f3a54313cead0c4f007c313c7310c4f1c6c313c7c10c4f0254313ccab0c4f284c2c144279956109a0b5cc9502d7325c0b5c62702d5297e278866090cf0b4c0bb47438eee28521b4c74306d30da4433c8671d8d0c1659883059da20c1252ec4a509bd192659986498b62184a2d4cb290b531af42d445098a122ca2315c62b0c91296e3fb8a5b864e1e724fdc71d13f5296627d8a598a1e123a52bc3570fc5295605a8a558326091a4cfc071133d13de23984f7861e13de27b81ae902b0f5c40a4889947a2222529c1e50c2504f669a813d827a34ca528c55b0849293e3b88a4f977a1da2182c305086127be59d89ef941a27ba526c07112b127b675a84308e6b1cd44f6c9ed0199291603485d890ab10dc42ac8550615290e193859690e313c44384a4180d2135a0bdc17902f72dec0bd4a3d88d228f623186609477104451dc55b1477109451dcd3d1477354c51dcd6d1477108c51dcd651477106451dc7ed14770d6c51dccbb069d28e60bc8a3982ee28e60968660946f10ec51bc441146b15e44984a3384d615e2518cb29146320243d54211842228c65c38212868b3b1c1a2cea9068b1d041a2cec3068b1cfc1a24a2f967a28be33f8a2f8f3228be5608a2f951a0c2a2b8c38f0ae128ae2398246945315d4514c9dd081d289e2128a278ab6289e20d8a2799a6288e336834e8e7f1cfc4e24a2186b61062486c90d164d2566086895987361712497ca1112b1111e59d8447925e111e560844690b32afc42c4a1f9d263ab250dcac10cf503260648a1b80ae0c0250cc8bf1175234e59488d38d7a234a4ffc9ff1651223e4478b32942f13fc50bcbb50a55285635e889093ff1af42d440e59da2039659880e581ca27fe18489ff8fee27fa509cc951427001464b49f393e62ca2508c53d1651282e2318a0b88d2) (q (ReplayFast.packedGroup 6 0xa21efcb2307bf03241efc22107bf13041efca0f07bf1ddc1efc3df07f722ec1fdc7d507f70df41fdc83107f72cc41fdc3fb0bbf016458f43df94d20f7e26a83df89c60f7e25383df85f60f7e3c883df93160f7a064c4c101931ddc064c3c901930a3c064c0c90bbf087c47440c98eee03261bb80c9965e032626080c98a1a032629e80c9967a03261e480c9851e032632c80c9941e032610f80c993e2032650c80c9917603263ea80c986fa032641880c986da03261b980c9966203261fe80c98646032658f80c98192177e2ef86ab89fa211a260c7770983112c260419f89aa067a30dc0690d3d1306260861b89aa186e30d86ab965e1aae22284a88d3f1644312c38f0c4b02e4078461b8eee186e260861b89aa186e507861b913e186e45d84a88b2301a42c8c70d08dd13063bb84c1889612de58f84b7964e0ba61bc82e985d212de50784b786ee12de1b684b786e612de59784b780aa12de33484b7844212de02c816485d32c7c174c77705d30ddc174cb2f05d31bdc174ca0f05d313f4174c36d05d30dcc174c05505d319a40b2419f8442067e029819f92f625720b2c0f502cb03c40b2c3a502cb20c40b2c39b02cb0e3c0b2c80b02cb1c3458e40a18bfe184a014cb3d00532b0c2604023963e008e59c8023965e008e01180298dee00a60148055965e0156037805580e2015603480559662015658e8055941a015645b80558b7e015641d80558d5601560a780558eae015624a80558ed601561398055928e067a014cb2f00530db4014c6f70053087c014c05900530284014c48b005303d4014c5c500530b4c014cb31005320c4014c6cd00530264014c05500532c74014c12b005102861b680a18dee02861b980a180b2028624580a181ea02862e280a19662028633480a1874a02861cf80a1873a028650680a1964e02861bd80a1967a27c202cc6af00b324e402cc64b00b3229402cca811141008e416802385a6008e5978023913e008e5918023963e008e011805980de0166038805980d201665988059963a01665068059896201662df8059907601663d380598d5601661748766804720b4011cb3900471104011c43b00472e0c011c2d300472cbc011c89f00472c8c011cb1f0047008c02cca7900b322ec02cc98900b3233402cc5c500b3213c02cc6af00b30164050ca8101430744050c64b0143180c050c473014323f4050c69f01432c9c050cacb02c901660978059914a016609580598b2201665e08a74804720b4011cb3900471104011c43b00472e0c011c2d300472cbc011c89f00472c7c011cb2300472334011c5c500471abc011c93900472284011c02300b329a402cc8e900b3129c02cc49b00b32cf402cc05901431e9c050c5b101430c9c050c85d0143186c050c4b701432c74050ca45014304dc5204059947e2a82011cb1f00472c8c011cb3900472cbc011c82d00472e0c011c44100472334011c5c500471abc011c93900472284011c77d004703dc011c43b00470b4c011c89f00471b64011ca9b00472a5c011c62500472a04011caa90047071c011c1d100471e9c011c64b0047180c011c13700470614011c0350047240c011c85d00470164011c3f900470ffc011c327004700dc011c07f00472cfc011c023014302843f0c59d0fc325c43f048cd874a23361cf88cd951e23361ce88cd872e233626a88cd91d2233627d88cd95ba233604488cd8936233636688cd967a23361bd88cd964e23360f58848905b2cbc416c89f105b2c7c416cb23105b2ce4416c8cd105b2ab4416c06f105b01c4416c063105b01a4416c067105b20b4558cb3115632c74558c4b115631674558c4b715631bac558c83b156304bc558c6e715631d5c558c3a5156303cc558c0591563087c558c3f915630ffc558c07f156318d4558c0af156305fc558cb3d156307940624aad96722ab6556821e955f1944557cbc10c052ab658f8aad965e2ab659c8aad95562ab636c8aad873e2ab62e28aad8d5e2ab649c8aad91422ab63be8aad95022ab60bf8aad8c962ab631d8aad952a136a466cb1f119b2ce4466c8cd043d29e65918a79941a29e65988a7980e229e64ac8a79927229e62c88706919b2834466ca7911992aae26a84da919b2c8c466c939119b1c1c466c4cb09b5164609785918af2164617d85919102164230dcb230c3701c430dc4630c37220430dc61b119b2c9c466c457119b0a3c466c79111992aa654b818095432834550cb31154301c4550c5bb15432c9c550caa1095d2a9e0388aa788c6071a552c12f154b1bac0bb498983ca1bc235fcb270d7f136c35fc5e10d7f148435fc4830d7f128435fc4790d7f212435fc12f0d7d1ad635a898895472dec3614aa183ca2a863838aa1910215e2527ca4f165d0ba616c82e8802300444d54a9f83da2c9a119c18704651b5e36b8300953b1f6459348c783ca231a0d3c1e5034f07840d3c283034f13f40d34a9b821e1c1a54cc7890f0d148e1d285238a461e12416c069105b2c74416c06f105b190c41642e985d21bea0d3c5c5034f069c486480b9662202e2fd880a952f055407347a58d0e1e9254ac11911b52a4e26685e895232174548c7d5152307942664a8f87362a3e5988a8f941a161a543c4db150f04042704a758b4a2cc205bcb39016f0db405bc5e1016f02dc1ff48e591ca2ce2468c9d711a3) (ReplayFast.packedGroup 6 0x70634881c18c26070636281c19eca07060a481c18e2a07061be81c19d3a070639281c1857e070639781c1880207066a581c1862e07061a581c193b2070616a81c18f82070619481c19fda070674181c18e6e070650f843c837b0ffc0dec2c1037b114c0dec379037b015431241bb916e06ee0dc81bb83b621020dac893036b225c2cd41ad8f4e06b6038820e805300a459c40a182861982014c029014302840d6cb1f035b15b44ff416b88ba05ae05485da81eb2e1c12040a98a1e2492050c0290143283c050c77701432c8c050cba7014315b4050c56101432cf4050c0a1015304bc054c6f501531b8c054c6e901531bcc054c5b101530314054c84501531924054cb1d01531b44054c37d01532cbc054c21f015301a4054c33301530124054c2f5015305ec054c2f301530abc054c66101530024054c49101530b44054c5bb01532c9c054c0a901eb2c7c07ac4fd01eb112c07ac46f01eb20fc07ac0f502d702b416540a9963e02a627e80a9889602a631280a98e1a02a649180a9815205ae26a816b8a461002050c21f0141035e54780d781ae21ca050c02901431584050cb2301431ddc050c56d01432cf4050c50901430f24050c92f01432c9c050c65b01431db4050c65901430284090c4bb024310ec090c44102431f54090c217024311cc090cb3102430554090c1531111028659180a1963e028601480a18ada02863bb80a18892028617d80a19b9e028653580a194d2028626a80a18ac2028659e80a18a1202860a480a1814204861e481218cb204864978121964e048632d812194aa04867e381218ace048680081219fda04862438121832e048605d81218d76048627e812199a604864068121835a048670881218896048665581219bd204867238121974e04867ba8121941e048626f812184d6048625281218c3604860b2812182d604865978121836a0486598812180e20486197812181e2048631281218802048605681218cd20486048812194ee048609081bb85fa06ee17981bb837a06ee0db81bb947a06ee23481bb810606ee02281bb809e06ee0d781bb861e06ee59f81bb89f606ee19381bb83ba06ee1ed81bb8b6206ee23f847c836b2c740dac5fb036b1d7c0dac3b5036b07640dac1af036b16c40dac6a1036b13d40dac401036b116c0dac1ab014d05ae58e816b8c9e05ae528816b80e605ae4e8816b9bbe05ae38a816b8e5e05ae1a5816b8c0a05ae38c816b8e3605ae6b8816b9a7a05ae507816b8c2605ae324816b8b7e05ae516816b960605ae586816b8afa05ae0eb816b83b205ae0ed816b8f2e05ae342816b9eca05ae213816b8ebe05ae0dc816b944205ae2f3816b9da205ae6aa816b968205ae2a2816b82d606d66b681b5863a06d674981b5871206d620581b5861606d639c81b5881206d66ed81b584e606d66eb81b58e1e06d675b89e882cb2a3c0b2c39714c1028610f80a18eee028622580a1805202862b680a189fa028624580a1966202861e480a18cb2028649780a1974e02863ea80a1874e028659180a1964e028632d80a189be028625280a18c36028623780a1963a02860dd80a1838202860da80a1922e028612380a18cf2028606d80a186ae19a2014c7770053112c014cb1f005300a4050c9ff01431af4050c7af014319643ee4029814200a65918029805205961cf8165941e05963bb816582ca0a6e37a829b8dc60a6e379829b963a0a6e14d82e984420ba617483df83c22282174c2e907bf02541efc09313b90ba603485c485371ddc14dc4fd0537059414dca0f0537028414dc02905370e7c14dc77705372c8c14dc6f305372c7414dc6e305371bd414dc29b05d30254174c09313b90a6e591829b8de60a6e58e829b80d217120b2c0290ed9032e03780cb80e2032e034852681432c7c050c4b701430284065c9ff01971d0c065cb3d09a102861bc80a19646028625b80a18052028650780a18eee02861bb80a1873e02861b980a1965e028617480a18dea028637180a18de6028658e80a182ca028605080cb92a2032e03480cb86ee032e59780cb86da032e07680cb81e2032e2e280cb879a032e38680cb81960a6e32488f081430884050ca0f01431ddc050c65901430a6c050c80101431fec050c28f01432cf4050c0a107bf13ec1efc7b707bf13ac1efc21507bf1e543c341659646059617481658de6059658e816586ee0596597816586da05960148165873e059625b8165941e05963bb81658792059629e81658a1a059624f816589fa059632c8165843e059602b8165934e059202bc0570f590ba6014876c819306fc064cb27019307b4064c7b101930684064c81b01930f84035c481103900a63bb8029889600a650780298eee00a60648029833e00a60648029898200a626a8029941e00a63bb8029844200a6014806b8caa01ae271806b851e01ae41a806b8d7a2c7a014c0c900530884014c4c100532c8c014ca690053283c014c77700530ddc014c37900530dcc014cb2f00532c7c014c3df00531b8c014c6f300532c74014c2e9005300a4035c4bf00d722ec035c98d00d71f54035c37d00d720c4035cb3d00d72cc4035c3fd00d719c4035c06b07df024c1f7c0ed07df25641f7c0f707df25441f7c3ef07f7196402b4029844200a626a80298052138a174c2e9163d00a614780298f4200a653480299316)))) (q (q (ReplayFast.packedGroup 6 0x5c03cc4fb00f3123c03ccafb00f31c0c03cc08d00f32cc403cc64b00f3180c03cc93300f3251c40c40178052005e59380179502005e3be801783ca005e03c801784ea005e0e88017832a005e0c68017830e005e0c9801790ba005e0bb801782fe005e01b8017802e06f615781bd8bb606f623b81bd81b206f605681bd90a206f2157c1e5055f0744157c193055f061c157c20f055f017c157c829055f0de43254079964e01e606a807980ce01e603180798bb601e611f807980f20abe0ca82af831a0abe42e82af82ee0abe0bf82af802e0abe02f81c186ee07061bc805480bf0ffc02fc3f900bf01fc02fc05f167d02e610f80b9964e02e60f680b9806202e60e080b9967a02e614d80b9855e02e60d780b98bb602e623b80b9832a02e60c680b981720b2e4ce82cb90ba0b2e22982cb812e136a157c4fb055f13b4247429b8cb20a6e12883c883831db40e0c1c5038300c40e0cb1f03830e7c0e0c1c1053701a414dc27505370df4040c51f010109d61fc827581da09d61bb827586f209d602c8b2e83831db40e0c1c5038300c40e0cb2303830e7c0e0cb1d03831be4040c0c501031924040c37d01031ae45974031963e00c636c80318ace00c63c28031891e00c613a80318062020608680818896020610f80819502020632580818c060206115808184b60206185808183421e1a018c21f006300c4040c39f01032c7c040ca5901032c9c040c7870103069c040c1ed01031db4040c1c50103373c040c56701031e14040c48f010309d4040d001010315b4040c56101032e9c040c6d9010332ac040c1c101031df4040ca810103020414dcb1d053701a414dc3330537171414dcb2f05371abc14dc64b0537180c14dc1a10c8102065918081806202061cf8081963e0206014808194b2020659380818f0e02060d380818ace020624780818ac2020659e8081957e02063b680818db2020637d808186820206040829b8b8a0a6e0e8829b838e0a6e47b829b900a11ca040cb2301031db4040c5670103123c040c56101032cf4040cabf01031bec040c34101032c7c040c78701030714040c6f9010316c4040c39f010332ac040cba7010315b4040ca5901034004040c785010309d4040cdcf01032c9c040c1ed01030704040c77d0103352c040ce4701033844040c029010335f4040c197010300cc040c6050103377c040c73101031c6c040c0310103069c040c6d9010302ec040c64f010301c4040c0670103018c040cb3101033b3c040c8f70103251c040ccd3010303cc040c73701032944040c0ad01030d3c040c41901030d6c040cd710103354c040c425010335b4040cddb0103163c040c7170103375c040c72f01031c4c040c34b01031cb4040c9f501033a54040c73901030774040cb2f01031114040c73b0103020414dc1770537005c14dc90d0537061c14dc47305370a6c157c669055f0aac157c48914ad020632c80818efa02066a580818ada020672380818ace020680080818ac2020659e8081974e02067ba8081888a020639d808182ee020600b808180f6020659f8081865a020620080818772020604082af9eca0abe3cc82af9d6a0abe54582af85c20abe7f682af9bd20abe69a82af94e210f2018ca5900632c9c018c031055f0a14157c0cf055f176c157c1ed0f0d0a6e027829b8f462cfa018c21f00632c9c018cb1f00631e1c018c1ed00631db4018c1c50063373c018c56700631e14018c48f006309d4018c56100632cf4018cabf00634004018ca59006315b4018cba7006300a4018c6d9006332ac018c39f00630704018c1e500631df4018c0310537291414dca41053701a414dc3330537025414dc1370537063414dc1870537064c14dcb2f053728dc14dc1770537010414dc0470537083c14dc5db0537090c14dc0ad05370cfc14dcb3f05370ebc14dc40105370df414dc9ab0537210414dcb310537001c14dc9470537221c14dc59f0615083e32c820f88ca083e32380f080630794018c1c500632cf4018c02900632c9c018cb2300632c74018c6f900631bec018c341006300c4107cb2f041f2104107c8b7041f2cc40ecc07103b307440ecc999038d00c61a08031967a00c62d88031805200c65938031950200c63be803183ca00c60f68031888a00c639d803182ee00c600b8031809e00c610780318cb200c6232803180f600c60ec80318c8e00c60788031847e00c604b803180e200c60318031836600c65988031928e00c614d8031880200c619680318062098214dcb3d05370efc14dc05f05371e6414dcb3f05372a2414dc3a905370ebc36b420f964e083e0f6820f94aa083e2ed820f921a083e056820f81aa083e0c3820f88e6083e59f820f838e083e196820f88d2083e07e820f8802083e041820f9662083e17e81dd916e21020ecc01703b30d040eccb1d03b32c9c0ecc1ed03b32cf40ecc02903b319640ecc46503b301ec0ecc64703b303c40ecc23f03b301bc0ecc07103b3018c0ecc1b303b311cc0eccb3103b3134c0ecc94703b30b9c0ecc84b03b310040ecc49503b30efc0ecc1ab03b31e640ecca890615070672381c19c22070601481c19afa070659381c1832e070601981c18c0a07066ef81c18e62070638d81c1967a070655f81c19eea07061e481c189fa070628481c18cb2070658181c1960a070666981c19bd2) (ReplayFast.packedGroup 6 0x3ee0d980fb922e270a077ce1101df35f4077cb2701df065c077c03301df377c077c71501df1cbc077c34b01df0524077cd4b01df0fd4077cd7101df1094077cddb01df1c3c077c72d01df27d4077ce9501df02ec077c64f01df2944077cd3d01df354c077cd6d01df163c077cdd701df1b24077c71d01df182c077ce9101df3abc077cb1d01df07b4077ccab01df1814077c73101df1c6c077c73901df087c077c44501df06bc077c24301df0654077c47301df0244077c57901df13bc077c89901df245c05ccb310173082c05cc1b90173325405cc1ab14c900c65918031802e00c659c80318ac200c659e80318ada00c658f803185f600c6534803189aa00c60148031964e00c632c8031805600c632380318efa00c601880b9817203be59780ef819603be07780fb8b8a03ee11180fb948203ee58e80fb8b7e02d205ccb390173373c05ccba70173111405cc0b901f72ce407dc21f01f7082426f40b9967202e622280b9964e02e641f80b999a602e65d380b9843e02e649180b989be02e605c80fb88de03ee10380fb809e03ee06580fb992a03ee65580fb9d3a04f2018cb230063005c018cb39006315b4018cb1f00631964018c6470063334c018c02b00631df4018c56100632cf4018c2fb0063373c018ca6b006329a4018c4d5006300a4018cb27006303ec018c031037b13ec0dec0a9037b08a40deccab037b161c0dec0f1037b01c40dec067037b018c0dec0cb037b2cc40dece9d037b24cc0dec737037b04f40dec699037b1e2c0dec30b037b16c414f413d967204f62b6813d9c8e04f6708813d9afa04f6593813d832e04f6019813d9bbe04f66a5813d817604f6327813d94a204f620c813d9ae204f6212813d9bb604f638b813d8e5e04f61a5813d869e04f61ad813d9aa604f66b6813d8b1e04f66eb813d8e2604f6396813d93ea04f674a813d9d5a04f6302813d8e6204f638d813d8f8204f6222813d9fda04f62b0813d8ace04f6800813d887a04f65d3813d9eea04f66f4813d829204f610f813d84be04f62c1813d817204f67b1813d8c8a3d9207dcb2301f7005c07dcb3901f715b407dcb1f01f7196407dc64701f70a0c07dc56101f72cf407dca6b01f700a407dcb2701f72cbc07dc0cb01f7189407dc0fb027b1a6409ec13d037b04ac0dec591037b083c0dec33f037b232c547413d964604f600b813d94d604f659c813d8ac204f659e813d963e04f607d813d8d3204f6283813d8c6204f6597813d819604f674d813d805604f63be813d9a9604f62b6813d8cb204f63d5813d8d5204f6323813d99a604f63c0813d8ee604f6141813d9fda04f62b3813da00204f621e813d9c8e04f617d813d9b9e04f6534813d805204f6593813d832e04f605d813d9c2204f67ba813d9afa04f658e813d8b7e04f605a813d841e04f6096813d827a06f6655834c81f73a6c07dcb2f01f72c8c07dc02b01f71df407dcd4b01f7005c07dcb3901f715b407dcb1f01f7196407dc64701f7334c07dc28301f73fb407dc56101f7159c07dd00101f710f407dce4701f70bec07dcdcf01f729ac07dca6901f7135407dc02901f72c9c07dc19701f73dd407dcd7d01f737a407dc14901f703ec0dec093037b156c0dec095102103ee06580fb967203ee2b080fb967a03ee2b680fb974e03ee01480fb963a03ee2df80fb816a03ee10780fb801201ee51b8a328013002403dc88100f502e626f80b9840605ea05aca8f016b0e6c05acabf00f706ec5984031964600c600b8031805200c60158031963e00c6141803185f600c6534803189aa00c659c8031888a00c63be80318ada00c632c80318c8e00c62b08031967a00c65d38031964e00c60f68031843e00c6491803184c200c612f803184d600c626f80318c3600c61018031963a00c639d803182f600c63e88031825a00c62bc8031808a00c60278031909200c62398031801200c61cb8031812200c611f8031816a00c606a8031967e00c63dc8031865a00c60dd8031880200c604182fc802f005c59c402b8cb200ae14383c8802f2c7c00bc031002f005c015c7870057087c015c44b005726b4015c28500571f3c015c10d005700a4015c6d900572a04015c64b0057180c015c3790057096c015c1a1005700ac03dc4fb00f7123c03dcafb00f71c0c03dc22b00f70cdc598402b828e00ae593802b83da00ae486802b8bb600ae3f7802b832a00ae239802b81a200ae42e802b838e00ae07d84da802f00c400bc76d002f00a400bcb1f002f1b6400bc39f002f2c9c00bc787002f005c015c02300570ddc015c35d00572cc4015c07b005700ac10f407b89f601ee247807b8d6601ee046807b8a2e01ee079807b927201ee11a81ce805700a4015cb27005702e4015c02300570ddc015c3f900570cd4015c2c1005701fc015c445005707b4015c1a7005700ac03dc77d00f71cec03dc17700f7011403dc07b037b176c0dec90d037b02b4541407b80f6017a05cc063017302d407b402b834e00ae1bb802b87f200ae19a802b86fa00ae160802b80fe00ae222802b838a00ae593802b810200ae378802b914200ae59e802b8e4a00ae01580b9853602e61dd80b982ee02e6119890c802f1e1c00bc017043d01e60538a2e802f02e400bc1e5002f2c9c00bc1ed002f00c400bc029002f2c7c00bc6d9002f0e7c00bca81002f)) (q (ReplayFast.packedGroup 6 0x9653580259eea00960f2802583be00960f18025834e009628d80258152009666980258c2e00964cf802588de009630d802594ae00963458025815a009659880258196009658e80259096009633c8025859e009649980259d3a009619080258b7a00963dd80259d26009639b8025835600966a58025995600967568a64803300c400ccb230033005c00ccb390033158400ccb3d003315b400cc56700332e9c00ccb2700330bec00cc1ed003329ac00cca690033035c00cc02500332cbc00cc0ef00331a6400cc78b0033202400cca31003316c400cca2f003301e400cc40100330df400cc84100332afc00cc01902df18640b7c68502df1b040b7c273134503be59180ef963e03be01280ef965e03be06580ef806203be17d80ef967203be01480ef843e03be07781578976055e30a80fb82a62a5a077cb2701df005c077c4d501df2c8c077ca6901df2c7c077c2fb01df00c4077c02901df07b4077c0d701df0094077cb2f01df03bc07dcb3901f7087c07dc56101f72cf407dc15701f7032c07dce9b01f73fb407dc56701f7400407dc43d01f715b407dce4701f72e9c07dcdcf01f729ac07dc26b01f7137c07dc0b901f7036407dc5db01f724b407dc4fb01f715e407dc01b01f7071c07dca0b166102e625280b99c2202e66be80b9964e02e60cb80b9806602e66ef80b99bd202e638a80b98e5e02e61a580b9829202e66a580b987ea02e66b880b9884a02e66ed80b98e1e02e639680b993ea02e643780b98c0a02e639880b98e3602e63e080b9843e02e60f680b99eea02e666980b981e202e630d80b981f602e633480b9963a02e665580b9835e02e604880b98b7e02e60ca80b988e602e62bc80b989de02e605c817e82af1df40abc5c9037503be59c80ef843e03be06580ef8ac203be59e80ef8ada03be5d380ef83da03be01480ef83ca03be5bd80ef8a3603be32480ef824203be31280ef81e203be19380ef83b603be26f80ef807603be25280ef860203be30d80ef812203be58e80ef8b7e03be0dc80ef966203be27c80ef89de221a012cb23004b2c7c012c2fb004b005c012cb39004b1584012cb3d004b15b4012cba7004b29ac012ca69004b1354012c02501df1a64077c78b01df1424077c80901df16c4077c1e501df191c077ca2f01df2cf4077c80901df2ce4077c44501df2c9c077c21f01df248c077c7bf01df1ef4077c4df01df186c077c27b01df0834077cb1d01df0c2c077c7d114dd00965918025802e009659c8025888a00960148025964e00960188025963e009617d802583da009606b802594aa00962b08025967a00962b680258ace00965d3802594d2009626a8025843e0096491802584d6009607780258efa009628d80258c36009658e80258b7a00960da802581f600960ef802583c600960b7802582ae00960e58025843200960788025815a009633480258122009601281bb93ae06ee32481bb83ae1caa012c2f3004b0bdc012c32d004906d63be81b5888a06d659381b583da06d60d781b5848606d60ca81b588e606d604881b58af206d626981b589de06d659881b5837206d60ed81b5818a06d62d881b5836a06ee1c381bb90b21a12077cb2301df005c077cb3901df15b4077ce4701df3844077c02901df35f4077cb2701df065c077c03301df373c077cddf01df37a4077c71501df1cbc077c34b01df1354077c44501df2e9c077c26b01df087c077c92301df0524077c03101df2c7c077c2fb01df07b4077c0d701df2954077c60501df1cc4077c71b01df3fb4077c56101df159c077d00101df10f4077cb3d01df29a4077c0bb01df193c077cd4b01df0fd4077cd7101df1094077cddb01df1c3c077c72d01df27d4077ce9501df1ce4077c0ef037707940ddc1df0377078c0ddcb7b0377146c0ddccd30377186c0ddca5103772c740ddcd3d0377354c0ddcd6d0377163c0ddcdd703771b240ddc71d0377182c0ddce9103773abc0ddc369037706f40ddc1cb037703c40ddc0ad037719a40ddc23503770b3c0ddc091037707240ddce8b0377047c0ddc207037719240ddc5bf03770ab40ddc327037706ec104c887041313bc59842079eea081e74e82079d52081e76482079d4a081e21b82079ec6081e7b2820787a6081e53183be8397035430441bd964e06f60d781bd848606f623981bd835206f604884d281df005c077c4d501df2c8c077cb3901df2e9c077c44501df087c077c4df01df129c077c26b01df248c077cde901df00a4077cb2701df00c4077cb1f01df0bec077c1ed01df035c077ca5501df3fb4077c56101df159c077d00101df10f4077c56d01df391c077cb3d01df373c077ca6b01df29a4077cf7501df06f4077c1af01df090c077c0ef039706540e5c187039711cc0e5c095039702440e5ce9d039715e40e5ca3903972c740e5c4ef03970bbc0e5c5bf039701140e5c04f03972cc40e5c401039706ec0e5c3bf03972afc0e5ca1d0d3506f610f81bd888a06f601481bd81ae06f627d81bd81f606f606c81bd803606f649681bd8d9e06f659881bd910e06f62bc844281f72c9c07dc61b01f72c7407dc0fb037b04f407840ef964e03be0f680ef8bb603be12180ef81b203be04a80ef99a603ba09ec235027b074409ec1cb027b047c2bc40fb843e03ee06a80fb925a03ee12380fb8d9e03ee44380fb8af2) (q (ReplayFast.packedGroup 6 0x20e10f8083888a020e26f80839246020e2b680839c8e020e70880838052020e6be8083964e020e0cb80838066020e00c80839b9e020e6ef80839bd2020e38a80838e5e020e1a580838292020e30280838e62020e38d80839fda020e2b080838ace020e80080839f8e020e2438083967a020e097808394d2020e7ba8083810603f60fe80fd83fe03f639d80fd992a03f628d80fd804a03f666980fd816a03f66a580fd82f603f644c80fd963a03f61fa80fd808a03f602780fd83be03f637380fd9ae203f665580fd8c9203f621280fd9d3a03f66ed80fd8f8203f638780fd8e5a03f64fa80fd9d2a03f675680fd8b0603f61b280f68107005c041c4d501072c8c041cb3901072e9c041c21f01071114041c4df0107248c041c26b010715b4041ce4701073844041c029010735f4041cb270107065c041c03301070064041cdcf0107377c041cde901071c54041c72f01070d2c041c14901071814041c73101071c6c041cfed01071584041c56701074004041cfc70107121c041cb3d010704bc041ca6b010729a4041c0bb0107193c041cf7501072954041c08301fb079407ec77d01fb1cec07ec17d01fb0ccc07ecd4b01fb051407ec20b01fb04fc07ec04f01fb32ac07ecb1d01fb0fd407ecc9501fb1b9c07ecd7101fb0d3c07ec5b101fb109407ec41b01fb376c07ecd3d01fb1c3c07ecd5301fb1cb407ecd6d01fb27d407ec58f01fb3a5407ecdd701fb1ce407ec6c901fb1c7407ec60b01fb3a4407eceaf01fb03dc07ec9f901fb15d407ec40f01fb101407ec50301fb288407eccd301fb036407ec5db01fb040c07ec3bf09e903de7b180f7877e3d92041ca5501071114041c21f01071584041cb3d010715b4041cba7010704bc041cb2701072c8c041c51b01070094041c0b501072c74041c6e7010716c4041c64901071a84041c4010107020c07bc5db01ef24b407bc24701ef1b3c07bc0f101ef13d407bc30f01ef06cc07bc85b0759020e05680838cd2020e048808385e6020e17e8083808a020e0278083810603de31a80f7967e03de0ef8898816b01a405ac6250e190096392802586ce1b1200ccb1f00330bec00cc01700330064012408b964e022e0c6808b9706022e0f2808b82be022e0d4808b8a12022e210808b967a022e24b84f6804b2c8c012cb39004b29a4012c4d5004b00a4012cb27004b087c012c673004b2394012cb2f004b008c012c0cb004b0094045c65901170a0c045c24b0117098c045c64701172cf4045c61b01172c74045c5bf011703dc045caab0117022c05ac669016b02d407840f7801228da012c029004b2c9c012c4d5004b2394012c023004b2cbc012c1ed004b2ce4012c165004b009407bc08b01ef0de403cc669006301640784025967200965938025955600964bd8025887600962208025918e009607c802588e6009651b8025823e243200ccb2300332c7c00cc2fb0033005c00ccb39003329a400cc561003315b400ccb3d00330064012c02500631e2c018c8090063191c018c99f00632cc4018c03100f32cbc03cc0cb00f3077403cc5c500f32afc5474031802e00c658f803185f600c659c80318ac200c60128031967a00c640480318ada00c659380318a1200c63238031803200c60f28031806201e65d3807983da01e659c8079888a01e626a8079964e01e610f8079924601e6077807989be01e60b280798c3601e6106807994ae01e658e80798fa219e2012c019004b00c4012cb23004b005c012cb39004b2e9c012cb27004b2c7c012c2fb004b07b4012c029004b087c012c02500f32cbc03cc0cb00f301e407bc1e501ef055c077cb3901df087c077c4d501df00a4077cb2701df09ac077c4df01df1294077c16501df03dc077c66901df04f4077c35701df06bc077c19501df11cc077c57901df03f40e34079967201e610f80798ada01e65d3807989aa01e628d8079824201e652e846e804b2c8c012c017004b2ce4012c21f004b37a4012c019004b00c4012cfed004b1584012c567004b4004012c43d004b15b4012ce47004b2cf4012cba7004b2c9c012cb1f004b0bec012c1ed004b373c012ca6b004b1354012c029004b35f4012c445004b248c012c26b004b137c012c165004b009403cc07901df352c077c16f01df01c4077cb3101df069c077c0cb01df3a7407741a781ba069e2ed81a789f6006a0b7cb2702df03dc0b7c66902df04f40b7c35702df0aac47740ef9c2203be59380ef832e03be01980ef9bbe03be38a80ef8e5e03be1a580ef829203be1fa80ef9ae203be21280ef9bb603be38780ef8e5a03be4fa80ef9d2a03be75680ef8c0a03be39880ef8e3603be39c80ef9eea03be66980ef933e03be23780ef8c3603be52b80ef966203be03780ef963a03be42580ef8cf203be19080ef8fa203be0d580ef841603be28380ef992a03be655858280f31df403cc51b00f311bc03cc61b00f3295c03ccb1d00f316f433c4025805200965938025806200965918025963e009617d802583da009600b802589aa009659c8025888a009610f8025924600960b280258ada009672380259c2200966be8025832e009601980259b9e00966ef80259bd2009638a80258e5e00961a580258292009600c802594aa009630280258e62009638d80259fda00962b080258ace00968008025887a009659e8025974e) (ReplayFast.packedGroup 6 0x11144f841038052040e58f81039646040e59c810394d2040e081814586ee05161bc814586da05161b98145838205165978145804605163348145827a051605a814581e2051658e8145951e05161cd81458dce051655f8145966205162d881458cce1bea09ecb1f027b016409ec2210a35040e59c810389aa040e254810385a6257a012cb27004b020c012cb1f004b0064012cb23004b005c012cb39004b1354012c77d004b1bac012cb1d004b01a4012c02502072cf4081c29b02071f74081c51b02071894081c59102070db4081c5f302071264074cb8309c9009600c8025964600963be802481072c7c041cb230107005c041cb3901071584041c56d01072cf4041cba701070064041ca6901071354041cb27010700a4041c08301d3142407440fd83ca03f609780fd964603f616980fd887604f2074c77d01d30794074c12f01d32ce4074cb2301d3087c074c14701d303a407ecb2f01fb051407ec4df01fb08340bf40e9967203a610f80e9888a03a644c80e9841a137a041cb230107005c041cb3901071584041cb3d01072e9c041c019010704bc041ca6901071354041c02901072c9c041c21f0107020c074c28301d300ac074c77d01d3051c074c0e901fb2cbc07ec14501fb246c26f40e9967203a610f80e9888a03a644c80e98406137a041cb230107005c041cb390107087c041c56101072cf4041c56d0107159c041c019010704bc041ca69010700a4041cb270107020c074c0e901fb2cbc07ec0fd02070794081c77d0207051c081c103028b0b4c09ec441027b11cc09eca41027b074409ecb1d027b01c409ec6e7027b2cc409ec5b10da9040e59181039672040e10f8103825e040e53481038ace040e2b681038ac2040e59e810381fa040e54081038f02040e3b981038efa040e0f28103974e040e26a810389be040e0bf8103894e040e0fe810381de040e037810380d2040e0388103963a040e59881038dce040e45b81039076040e0ee81038ef6040e3ab8103892a040e139810385da040e43d8103910a040e4118103901e040e5a0810382b2040e2b781038c82195a07ec3c901fb146c07ec64901fb184c07ec6e701fb2c0c07ecb1d01fb222c34240e9810603a659180e9802e03a659c80e9843e03a62b080e9967a03a62b380e9974e03a600c80e9825e03a653480e989aa03a601480e9964e03a622280e984d603a649180e989be03a607e80e983ca03a63be80e98e7603a619980e982fa03a60fe80e9963a03a60b280e982de03a637380e980e203a62d880e9966203a60d380e994ae03a617380e881fb005c07ec4d501fb2c8c07ecb3901fb2e9c07ec21f01fb111407ec4df01fb248c07ec08301fb15b407ece4701fb384407ec02901fb35f407ecb2701fb065c07ec03301fb006407ecdcf01fb377c07ecde901fb1c5407ec72f01fb0d2c07ec14901fb181407ec73101fb1c6c07ecfed01fb158407ec56701fb400407ecfc701fb121c07ecb3d01fb04bc07eca6901fb3dd407ec51b01fb009407eccd301fb11bc07ec83f01fb352c07ec06901fb019c07ec3f501fb2c7407ecd7101fb1b9c07ec42501fb16c407ec64901fb376c07ec6a101fb3a7407ec70f01fb1f0407ec72d01fb27d407ece9501fb3ab407ec0e901fb07f407ec1ff01fb05ec07ec89901fb325407ec04501fb077c07eccab01fb03dc2c140e9805203a659380e989aa03a659c80e9843e03a622280e9924603a623780e980ce03a641f80e9974e03a626f80e984d603a62b080e9967a03a60b280e981e603a63f180e994ae03a620080e9815a03a615580e988e603a60d780e9952603a627a80e983be03a61dc80e9877e03a631a80e9808a05ea041cb230107005c041cb39010715b4041ce4701073844041c029010735f4041cb270107065c041c03301070064041cdcf0107377c041cde901071c54041c72f01070d2c041c21f01070524041cfed01071584041c56701074004041cfc70107121c041cb3d01072e9c041c12f010729ac041ca6901071354041cf750107020c074cb2f01d33a6c074c0fd01d30794074c77d01d3051c074cd4b01d30fd4074cd7101d31094074cddb01d31c3c074c72d01d327d4074c86f01d303a4081c441020711cc081c1d1020701c4081c0d502072cc4081c24102071b3c54840e99a9603a659c80e989be03a60bf80e9894a03a610580e983fa03a665580e9992a03a653e80e9820603a6074813d81b204f60e3813d8bb604f6505813d89f6271a081ce11020735f4081cb270207065c081c3f5020735c4081c4250207376c081c70f02071cb4081c9f5020702ec081c64f02070d3c081c41b020734f4081cd53020735b4081c58f0207375c081c6c902071c74081c60b02073a44081cea902073b24081c0330207377c081c71502071cbc081c34b02071814081c73102071c6c081c7c102070da4081cf750207334c081c0b50207160c081c507020729ec081c57b02070244081c2db02070d0c081c4ef02073a9c081cecf13a503f60a480fd9bd203f672380fd964603f61e480fd8a3603f601280fd8c9203f630980fd99a603f66a580fd8dce03f658680fd963a03f67b2855a8107005c041cb390107087c041c4d501071114041c9230107020c07ec3a501fb0e3c07ec39701fb02a45014083802e020e26a80839646020e59c8083974e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4626f801184d6004658f8011894a004610f801194aa004622480119c8e004674d8011965e00465988011873600460388011964e004628d8011949a004630d801181e2004658e8011815a004633480118b7e00460488011862200461be80118662004619580118c6a004610c8011802e004605c801182f600460ef8010802f275c00bc72b002f12bc00bc1d70b6100260008009941a0026598800987360026014800980e200264fe800987ae002659380099646002653b80098ba600261528009963a00260048017825e005e37d801786821b0a004ca0d00132cc4004c3d7001329dc004c2a500132ce4004c76d001300a4004c07100132c9c004c4d500131114004c26b001311cc004c44f0d85000659c80018032000608680018896000658f8001800200261bb800986f200265978009914a002632580099502087a000c00100132c8c004c01900132c7c004c44b00130a14004c7cf0013005c004ca6900131354004cb27001300a4004c00900bb2cbc02ec05d01072ce4041c4a90107087c041c0fd01070a2c270405d9646017626a805d805201760658024808b2abc58f40259672009659380258952009632d8025887600962208025946e009607c802588e6009608f81ae80130004004c01700132ce4004c4d50013111425440019646000600c8001963e000608580019c8e00064d680019a9600066558001889600063c080018ee600062f7800182120006082800196e6000614280018f9e00060868001802e00067f6800196720006535800194d2000626a80018052000659380019eea00065d380018ac200062b3800187b2000659e8001a00200067b18001946200064078001887a00066f480018292000610f8001804a000659780019d3600060008009825e002607e8009828e0026540800982fe00260ec800989be00263018009841600260fe8009966200267678009992a002602280098ba2002666989e280032ce4000c21f000337a4000cb2300032c7c000c285000300a4000cb270003196c000c0cb00030004004c4bb001303ec10b40019646000614280018052000658f8001964e000632d800194aa000606580019672000610f8001829200066a58001995600063c080018ee600063e78001821a0006135800189be0006022800199a600060008009948a0026095800994160026540800982fe002659880099d9e00263018009841600262e88009992a278a000cb1f00032c74000c5bf00030004004c5790013002417d4001963e000658e80018b7e00060bf800183b2000631a800196620006000805d80ba020e0dc808382c212c2012ce11004b00a4012cd7d004b2c9c012c197004b00cc012cd4b004b0524012c3f5004b35c4012c425004b3784012c715004b1cbc012c34b004b1814012c719004b1c6c012cb23004b2ce4012c21f004b32ac012cb1f004b1e04012c773004b0a14012c7cf004b0434012ca6b004b29a4012c4d5004b02ec012c64f004b1114012c26b004b137c012c4a7004b00f4012cb1d004b0094041caa5010704bc041c5c101071cec041c1d90107373c041c20b010704fc041c1fd01072cc4041cecf0107376c041cc9501072954041c04501071744041c70f01070d3c041c2cf0107334c041c41b01070d6c041ca2101073a4c041cd5301071ce44f0403d82560cca012ce11004b35f4012cb27004b065c012c033004b352c012c149004b0fd4012cd71004b1094012cde1004b1c54012c72f004b0d2c012c605004b1c64012c71b004b02ec012c64f004b2c8c012cb1f004b196c012c045004b334c012ca51004b34f4012cd53004b35b4012c58f004b3774012c70f004b1cb4012c9f5004b3a54012c739004b32ac012c025007b00f4041cdcf13f50116593804581a601162ed8045925a011627d80458af2011600d804583b22cc201ecb3d007b109c01ec34f007b15f401eca13007b1cdc01ec5b1007b16dc01ecac1007b1a6c01ecb31007b09c44764025963a00965918025964e009632d802594aa00960868025819e009612380258bb600964968025830e00960548025947200962bc80258096009602280258c9600962e0802583b2009659f802584b6009659880258002009602e80258372009649980258ae62d0200cc02900332c9c00cc08300332c7c00cc01700330064012c12f004b2ce4012c025007b00f406bc1e501af040c06bc37701af0de406bc36d01af0dcc06bc1c101af2cbc06bc02301af19a406bc02901af2c9c06bcb3901af074406bc19501af28dc06bcb1f01af135406bc21f01af138c06bc17f01af016406bc1fd01af080c06bc0d701e1040e01e81038052040e59381038106040e00c81039646040e00b81039672040e534810389aa040e0818145965e05160a281579706055e07e815789c2055e59e849a828b020c0a2c017028b135425441038106040e00b81039672040e26a8103888a12a201ec029007b2c9c01ec083007b2c7c01ec019007b005c01ecb39007b040c01ecb3d007b0a6c01ec7dd007b146c01ec145007b0ddc01ec36d007b0dcc01ec1c1007b008c01ec669007b189401ec0f1007b114c01ec03d02c905165938145802e05160418145803205160818145967a05160a28157965e055e3888157917627c20a2c017028b2ce40a2c083028b2c9c0a2c019028b040c0a2cb3d028b) (ReplayFast.packedGroup 6 0xc2c02ec50700bb111402ec43b00bb110402ec43d00bb0b7c02ec27900bb3a6c02ec86900bb3a0c02eceb700bb35c402ec7bb00bb109402ec7c300bb376c02ec70f00bb10ac02ec34b00bb3a4c02ecead00bb3b1c02ec74100bb164c02ecf7b00bb1d2c02ec73f00bb3b0c02ecea900bb3a3c02ec9f500bb1cb402ec0f91c1d005e00080179646005e0408017802e01763c48786802f005c02ec0810f0d005e59180178002005e3c98017802e01763be805d843e0176045805d825e017602e8091810202461cf809187f202461ff809180fe02461be809183ca02460148091963e024654080918122025e56480979586025e5658097967a025e2b880978936025e1d880978776025e04b809f85a6027e222809f965e027e011809f8f4e027e320809f8e1a027e3b4809f963a027e16c86fa812f087c04bc147012f139c04bc17d012f05fc04bc037012f02d446d4091811602460978091802e024601480918efa024610f809180ba024658f8091950202465918091800202463c9809183ca02460a38091810202461cf809187f202461ff809186fa0246247809195f602463818091966202464a380919266024618580918122025e04b809f967a027e24d809e816b018c31a409f9646027e057809f89c2027e326809f85a6027e0f3809f965e027e475809f948a1a9204bc12f012f00a404bc703012f2cc404bc933012f2c8c04bc001012f1e4c04bc947012f0c2c04bcb1f012f071404bc0a7012f025c04fc549013f153c04fc615013f180404fc633013f027c05ac3bd016b16c405ac007016b1be4382409f849e053a04bc03b012f130c04bc7c5012f129c32640919646024632c80919046024614780918c020246319860281171db4040408389aa020e07488e881032c8c040ca6901031354040c05d0103005c040c001010300a4040c21f010323a4040c8e50103129c040c28f0103126c040cb2f010316ec040cb3d010316c4040cac301031e44040c2fb0103020c29a407b83a201ee078807b846e128a02ecb2300bb159c02ec00100bb158402ecb3d00bb2b0c02ec48f00bb15b402ec62900bb0dec02eca6900bb29ac02ec03b00bb0bec02ec4d500bb1a2402ec01700bb00a402ec21f00bb04bc02ec58700bb2cf402ec80100bb079402ec05d00f7137c03dc2d300f7111403dc44100f72cbc03dc0fd00f714d403dc7c700f716c403dc1ad03a1017659e805d96460176252805d8d9601762d8805d8dce01760e1805d8a6a017658e805d8ff2017605a888e80772cf401dcac30077200401dc79100771e4c01dc5b1007716ec01dc18f0cfd00662ff8019864e11c200bc001002f002400bc01700330e7c00cc3f900330df400cc8bb003302bc00cc78700332cf400cc76d003307140404017833e005e1e48017851e005e10f88e8801315b4004c56105e10006014800196460006593800180020026506800993fa002650380099662002603880098012005e3e78017850a005e38380179102005e0978017825a005e09280178af2005e17d80178682005e0f68017862e005e59c80178f16005e10f888680130004004ca0d00132cc4004c39b001301c4004c3d700132c9c004c009002f2ce4008c37900230ddc008cba700230db4008c37300232c7c008cb2f002319a4008c0f10023264c008cb1d0023291409e4009800200265068009966200261cd8009805200260388009964e002600480118022005e59c8017963e005e1ff80178046005e00b8019825e006638380198e16006627c801983ca00661418019831a006642e801983c2006600c803b8a3600ee284803b81e200ee312803b967a00ee01d805d845e017630f805d812e0176048805d89ca017604584da8033079400cc3d700332c9c00cc1e10033087c00cc51b003303c400cc22f003308d400cc81f0033221c00cc2430033025c00cc0910841005e0148017964e005e59c80178002005e50680179662005e0388017802e00660f280198e0e00664408019874e00662bc8019946e09aa00bc76d002f00a400bc011002f2c8c00bcb39002f000400bca0d002f2cc400bc071002f0f5c00bc4d5002f2c9c00bc4a9002f127400bc43b002f110400bcaa30049004659c8011800200460148011964e00460088017825e005e38380178522005e0f280178892005e3858017831a005e1418017941a005e598801780e2005e27c801787ae005e1ac801783c6005e42e8017802e00661e480198ac2006659e80199012006610f8019966200662598019963e00662248019873600660388019964e006628d8019949a00660788019812e00660568019845e006611a80198cd200664ec80199042027a00bcb31002f01c400bc39b002f087c00bc12f002f09ac00bc4df002f1b0c00bc4a5002f108400bc2b3002f19a400bc0f1002f1abc58f40118002004600880179672005e503801793fa005e59180178ac2005e59e80179012005e3b6801785f6005e56e887c80232ce4008c76d002300a4008c00100232834008cb31002301c4008cb2700231354008c011002f079400bc707002f220403d4011964600462b68011805600462b38011a00200462b080119fda004621e801185f600466e7801180020046535801189aa004659e8011964e004632d801180120046506801180520046503801187ae004610f80118242)) (q (ReplayFast.packedGroup 6 0x2a3c017c017005f383c017cdcf005f007c017cfed005f29ac017ca69005f0044017c54d005f02cc017c64f005f32ac017ce9b005f0004017cf75005f35f4017c791005f1e24017c79d005f37a4017c149005f126c017c4d1005f27c4017ca13005f1c64017c557005f391c017c441005f0d3c017ca27005f1c6c017cfc7005f21a4017cd3d005f01cc017c033005f35c4017cddf005f1094017c715005f376c017c72f005f1c3c017c34b005f1cb4017c7c1005f27d4017c86f005f00bc02ec3c900bb1eac02ec64700bb079402ec77d00bb334c02ecd4b00bb288402ecd5300bb108c02ec50300bb163c02ec40500bb375c02ec40f00bb141402ec41f00bb15d402ec60b00bb3a4402ec9f900bb033402ec58b00bb400402ec08d00bb09d402ec05d01170f34045c5970aa500be58f802f8cb200be29d802f8c2a00be002802f8cc200be0a7802f827600be2df802f805e19c203cc00900f30de403ccba700f30db403cc37300f30ddc03ccb2f00f32c7c03cc05500f32a3c03cc01700f301e4045c91901170914018c031163d01e60008079900201e6004807986f201e65d3807986da01e61b9807986ee01e65978079805201e65918079963e01e602a8079951e01e600b807994d201e626a8079802201e63c880798b6201e61f6807989a201e61698079888201e650880798c8e01e60f2805d86ee0176597805d974e0176078805d8fbe0176122805d8f4e017640a879a8023087c008c01100bb017403cc0790f0d017602e808b825e022e000808b967a022e561808b951e022e014808b8012022e1bc808b86ee022e58f808b80aa022e597808b974e022e503808b857e022e166808b80b2022e13a808b8fbe022e4c4808b85d6022e0e3808b950218f203cc00100f3002403cc37700f32cbc03ccb3d00f3004403cc079011716c4045c08b012327f4048c317012326fc048c05d012304bc048c00101232cf4048cac301232a3c048c00901232c7c048c37701232cbc048cba701230de4048c05901231c1c048c7df1335022e59e808b8002022e591808b8012022e1bb808b965e022e014808b9586022e008808b80ba022e03c808b8b62022e097808b891e022e57d808b8076022e4a3808b9662022e529870280f32c8c03cc7910f0d01763b6801196460046008805d8f420176097805d94d60176534805d89aa0176000805d967a0176561805d951e0176400805d80520176004805d86f201761bb805d963e017602a805d965e01761b9805d86da01765d3805d843e017600b805d8f1e017629a805d85ae01762d8805d875a01762dd805d87da01761fe805d93020176220805d86fa01763e3805d85c601763d3805d83ca01761eb81cc802f01e458f401196460046004801186f200461bb8011974e004658f801194d60046534801189aa00460008011967a00465618011951e004640080118052004602a801186e6004617d80118f2200463c98011843e00462d880118b76004633f801187da00464c0801184ba00461d6801188820046185801187fa004613e801186fa004617180118f4e00460f2801187ae00464fe80118022005e18b80178f36005e16f801788ae005e527801791be0732004c0010013005c004c05d00132c8c004c78900130024045c09101171e1c045c7fb01172b74045c0830117126c045cb3d01171b2c045409180ba024659180918a6e0002004c00100131fec004ca0d00132cc4004ca07001327f4004c3d7001300a4004cb2300131584004c00901232cf4048c1e501232b0c048c863012314dc048c6e7010304d458e405d81020176097805d802e0176506805d966201761cd805d80ba02461fc809186560246198809187fe02461eb80918122027e24d809f8776027e041809f8f0e027e04f80a783ca1c1a04fc4d1013f0f2404fcb23013f126c04fc21f013f00a404fcb31013f01c404fc659013f185404fc139013f18d404fc0af012f055404bc85d012f06640e64091810202460978091802e02465068091966202461cd809180ba02461fc809186fa02461ae8091965e0246503809193fa02460008091967a024640080919586024604580918d96024604180918f0e02460e28091862e02464df8091895e02460f2870681172b0c045ca07011728fc045c5b101172844045c5350117078444640818eda020600b8081941a020659880818736020602e808187fe0206000808196460206535808195ba02060418081894e02061478081893602062618081967a020605380818f260bea02ecde900bb283402ecb3100bb0e6c02ec02900bb01c402eced100bb281c02ec9fd00bb0f5c02ec00100bb3dd402ecb2300bb159c02ec56d00bb158402ec00900bb400402ece4700bb2cf402ec1e500bb1df402eca4900bb291c02eca3f00bb200402ecac300bb352c02ec5bb00bb1b2c02ec67f00bb052402ec21f00bb097402ec3f500bb0174040c12f01030734040c14701030764040c53501030c5c040c2df01030204045c67b01171e1c045c03b011708ac045c23101171dc4045ca7701170c4c4d9408189aa02063d0808189be020622087c680bb35f402ec5f900bb373c02ecddf00bb007c02ec71500bb10b402ec71b00bb2cf402ecac300bb2c8c02ec76d00bb0bec02ec3a700bb29ac02ec79100bb1e4c02ec4df00bb3fb402ec31700bb) (ReplayFast.packedGroup 6 0x1e64e480798b3a01e658e80799b9e01e63c380798eda01e66ed80798f2a01e63c980798fca01e616680798e1e01e603c807d9aca01f6396807da00201f63c2807d9ada01f64fa807d8b1e01f6437807d9bae01f61b4807d8d9201f638e807d8c1601f6748807d9d5201f6764807d9f8e01f67f6807d8b1601f603e808b8b96022e098808b824e022e072808b8fee022e4a3808b90aa033203ec54d00fb2cbc03ecf7500fb053c03ec2eb00fb0df403ec8b700fb0c8c03ec0e500fb027403ec66112e10176591805d801201761bc805d86e601761bb805d965e0176014805d963e017602a805d80220176017805d8db20176000805d843e017602c805d806201761e4805d80ba01f63ca807d80f201f6800807d9d3601f6723807d974e01f61b6807d873e01f600b807d9c1e01f66f4807d9afa01f6059807d8c9e01f6323807d99a601f6528807d8efa01f66a5807d883201f62fc807d829201f669e807d9aa601f66b9807d884a01f66f0807d8e2a01f6397807d869601f6564807d8f2201f618b807d90ae01f6749807d9d5a01f63f2807d9aca01f66b6807d8b1e01f66ee807d8e1e01f6396807d93ea01f6747807d9d5201f6764807d8c0a01f638c807d8e3601f63e0807d86d201f63ce807d958601f617c807d8a9a01f67ba807d9f8e01f66e7807d9bae01f67f6807d8d9201f62c5807d8e3a1cd203cc1e500f31df403cc14700f32c7c03cc02900f32b9403cc70300f3015c03cca8100f32cc403cc97100f3053c03cc41d00090176017878680b3004402cc4d100b300c402cc00900b30de402cc37300b30ddc02ccb2300b32c7c02cc05500b300bc02cc00100b3087c02cc6d900b3004402cc3c900b3079402cc78700b31e5402cc78900b31c1c02cc1e500b31df402cc14700b32c7c02cc02900b3123c02ccafb00b31c0c02cc05700b32a0402ccb3100b325c402cc14f00b3251c0024057838e015e23385cc80630004018c00900632c7c018c02f0063087c018c39f00630de4018c37700630154018cb2f00632e9c018c65900632004018c7fb00630a3c018c057006100be10f802f800200be01780599586016656e805989f60166591805994d201660088059801201661bb8059965e01665d3805980b201761e3805d9062017624d805d8aae0176461805d8ab20176220805d905e1e9a02cc00100b300bc02ccac300b30be402ccb2300b33fb402ccae100b3400402cc58b00b32b2c02ccac900b3002402cc37900b30ddc02ccba700b32c7c02ccdcf00b329ac02cca6900b3004402cc54d00b300a402cc05500b332ac02cc36d00b30dcc02cc0b300b32cbc02ccf7500b335f402cc01700b3383c02cc07900b30bec02cc12f00b3017402cc49b00b3230c02cc44100b33f1c02cc86900b3296c02cc0cd00b3052402cc07d00b3078402cc059011709d4045c0f101170744045c3cd01170914137407d803e01f6019807d9bbe01f6398807d8c9e01f639b807d944e01f6039807d9ae201f6212807d9bb601f638b807d8e5e01f6005807d9d3601f6597807d9c8e01f61e4807d8f5601f6323807d869601f63be807d8ee601f63c0807d8d5201f6669807d8f8201f66a5807d947601f62c7807d9bae01f6389807d8e5a01f64fa807d90de01f61b4807d869e01f674d807d965e01f6510807d8a0601f6202807d8a0a01f638e807d8c1601f6748807d93f201f6754807d8aea01f6764807d886e01f61b0807d936a01f6752807d9d1601f6429807d90ae01f6185807d862e01f637d807d8afe1d2203cc00100f3002403cccab00f30db403cc37300f302cc03cc64f00f32c8c03cca6b00f32c7c03cc02f00f32b2c03cc73700f3289c03cc34f00f32b0c03cc2f900f33fb403ccae100f3400403cc58b00f32b2403cc37700f3373c03cc01f00f329a403cc01100f3153403cce9b00f32cbc03ccf7500f300a403ccd7d00f31e4403cc78900f31f6403cc7e500f31e7403cc31700f337a403ccd6500f3215c03cc14900f3134403cc71900f300cc03cc07300f3391c03cc3c900f3191c03cc71b00f3377c03ccd7100f31df403cccd300f33f1c03cc7bb00f31c5403cc42500f3352c03cca3b00f3288403cc0cd00f31cbc03ccddb00f3163c03cc50300f30d2c03cc70f00f3375c03cc40500f33a4c03cc72d00f31b2403cc40f00f33ab403cc9f500f31c7403cc57500f33a3c03cc60b13f100be10f802f951e00be004802f86f200be1bb802f974e00be58f802f80aa00be597802f86e600be1b6802f802e00be03c802f805e01f617d807d825e01f602e807d8a5201f6122803080bb2c8c02eca6b00bb29a402ec01100bb002402ec37900bb0ddc02ecb1f00bb015402ecb2f00bb0dcc02ec36d00bb2e9c02ec00100bb196402ec7fb00bb0a3c02ec05700bb155c02ec8c300bb134402ec44100bb003c02ec51b00bb1f5402ec0f300bb2cc402ec76100bb0eac02ec38b00bb04ec02ec55100bb0df402ec85d00bb290c257400f8cb2003e58f800f86f2003e0f2800f9046003e328800f897a003e028800f800a003e58e800f8a86003e19e800f827e003e09d800f879a003e1db800f8776003e1d5800f8ce2003e03e800f8e1a003a017c079005f0be4017c009005f0de4017cba7005f0db4017c373005f0ddc017cb2f005f00a4017cb23005f2c7c017c055005f))) (q (q (ReplayFast.packedGroup 6 0x8e00280238db2008e38380238002008e32180238046015e3c2805795f6015e222805789f6015e3ec8057921a015e593805786ee015e0ca8057843e015e2f4805788ce015e24686be802f1df400bc8e3002f002441a400f8002003e35e8b1e800b0014007c001001f0fdc007cb1f001f0004007c005001f0fc4007cb39001f003c00bcaab002f111400bc059165d003e59c821e801701a44984005963e00160008005801e001659c800580ba001659e8005800a002e2b688d2800b2ce4002c017000b0164002cb2f000b1114002c029000b0004002c6bd000b24e4002c00500172c9c005c4d5001701ec005c00b00af01c402bc88100af28e402bc05100af162403c400b9672002e007800b8ada002e59c800b802e002e02c800b965e002e222800b89aa002e000800b9662002e1bb800b84d6002e26f800b927e002e007800b941a002e054800b9172002e35e800b9272002e03d800b807a002e58e800b9246002e002800b964e002e3d5800b8cb2002e027800b9132002e005805783fa015e037805782d6015e3ab805781aa015e06d805781ba015e4258a56809f2c9c027c12d009f279c008400b802e002e02c800b9d3a002e002800b9c22002e014800b9afa002e593800b832e002e019800b8c0a002e6f4800b8e32002e0a4800b80f6002e6a5800b87ea002e6b8800b884a002e6f0800b8e2a002e397800b8016013e723804f8696013e3e0804f8002013e35e804f9646013e3d5804f8cb2013e59c804f801e013e02e804f967a013e598804f80fa013e3c0804f8ee6013e597804f888a013e26a804f86ee013e135804f89be013e506804f9d9e013e49c804f807a013e58e804f8632013e655804f8176013e327804f9fda013e535804f9132013e48b804f82ee013e0e8804f8416013e09f804f83fa013e02b804f8c96013e536804f809e02260c98089992a02260b58089a0020226490808991e602262e88089869e02260568089887a022618580898f86022620d8089859e02262bd80899a7a0226749808981de02261a980899aa60226756808981b2022621180898a06022676380899b9e022666980898b1e022620280898e8202266ed8089882e02261b0808984a602266eb80898a0a022638780898e7a022620f8089868e02261aa8089885202261a480899d22022675580899d86022639f89c480fb15b44f9407b967201ee000807b8d7a01ee007807b8ada238a03cc26b00f315e40ec405d9672017600b805d80b20176597805d888a0176007805d89aa01765db805d86ee137a00bcb39043d003e59c800f802e003e02e800f888a003e0078aaa80bb005c02ecb1f00bb2cbc02cc00100b3240c02cc6bd00b324e402ccb3900b3229402cc05100b3192c02cc03100b31c1c02cc5c900ab28640bb4031914a00be540864a802f2ce410f400f86ee2ce2002c005001f0004007c3f7001f0004007cb39001f0014007c00f002f0a3c2f7400f9672003e1f88082800b2c7c002cb23000b2ce4002ca6b000b29a4002c4d5000b0004002c029000b1af4002c939000b003c002cb3d000b2004002cac3000b18a4002c005002f004400bc707002f005c017c909005f15a4017c37b005f22f4017c3a5005f1a0c017c643005f1174017c0d500f5005e00080178d7a005e0078017967a005e31480179646005e59c80179122005e110801794d2005e53580179002005e5618017800a005e00880179502192a008c12f05f5003e59c800f8ac2003e000800f8d7a003e49c800f8702003e000800f8d7a003e59c800f91ae003e3d5800f8c52003e147800f9646003e26a800f9672003e10f800f887e003e597800f8002003e041800f8b12003e4f8800f8882003e008800f8d7a003e535800f8382003e452800f8112003e1b9800e80230004008c6bd002327cc008c8350023158c004c6590fb9001659e80058f2200163c982c680032ce4000cb2300030024000c9ad00030004002c5ef000b1f3c002c011000b2004002cb3d000b1964002c28f000b087c002c017000b1e1c002c3c3000b1f64002c751000b04e4002c379000b2cf4002c561000b2c8c002cb1f000b0424002c105000b2dcc002c10d000b1934002c4e1000b02bc002cb2f000b079c002c85d000b0114002c8fd000b04ec002c005005f0f54017c3b7005f1214017c08f005f18d4017c97f005f018c1884017963e005e10f80178db2005e2258017821a005e540864a80232004008cb3d00231964008c10d00232ce4008c28f00231584008c21f0023020c008c64d00230de4008c3d100232cbc008c051002312f4008c13b002304c458e4009967200260048011974e004602c80118022005e3ee86b680230004008cb23002300bc008c011002f1e243c34011805200466be8011801200461b6801186e6004605980118c9e00465918011963e004601880118c8e0046669801194a200461e480118efa00466a58011883200462fc80118c0a00460f280119c8e0046000801180b20046561801185f20046565801186f200465d3801186ee0046597801180aa00460178011873e004610f8011802e004670780118db20046008805d8a9a017674d805d9eea01766f4805d8292017638c805d9a7a017638d805d9aa601766b9805d884a01766f0805d8e2a0176397805d869601763e0805d80ba01e60038079940e) (ReplayFast.packedGroup 6 0xd62b380358a5a00d60868035942e00d62358035966200d6230803592fa00d626a803587ae00d635780358f0e00d659180358f1200d60e28035800200d659d8035873a00d659c8035857a00d63308035843e00d60978035807200d659e8035807e00d615f8035816600d64c480358a8600d62f48035828e00d62638035896a00d601a80958df22c7201ac001006b2cec01acb39006b159c01ac39d006b2c8c01ac069006b03c401aca41006b010401ac047006b061401ac035012b017c064403f818a00fe2d8803f83ca00fe3d3803f85a617a201ccb2300731e5401cc7890073198401cc00100732cec01cc4850073087c01cc56700730e7401cc97100730f0c01cc283007317a401cc4c7007315c401cc3ff0073187c01cc03f007300e40794093843e024e172809389c2024e220809386f2024e1b980938c7e0cf2038cb3300e32ce4038c07101270004049cb3b0127159c049c77d0127024c04ac39d012b2c8c04acb1f012b112c04ac5af012b140404ac519012b023404ac927012b015c1fc4071800201c659d80718ace01c63be8071812601c61ce8071964601c658f8071825e01c637480718dd601c63818071963a01c648f807180e20256235809589aa02562428095890602560e480958a560256046809580ae02562248095850602563c38095851202fa049cb3301272ce4049c00101272cec049c0ad01272c8c049c093012b16bc04ac16d0129024e00080939676024e2b38093815a024e0f280939662024e1ce80939646024e58f80938dda024e37080938dd6024e58e809381a6024e04980d792c2035e02b80d7812a035e26a80d78f0e035e06b80d9942e03664b480d98352036648680d98002036659d80d98ace036641a80d98166036614785e281af000406bcb3b01af2c8c06bc4d501af1e1c06bc48301af121406bc6eb01af2c7406bc51101af1a5c05fc069017f000405fcb3b017f159c05fc39d017f2c8c05fc44b017f02d405fc835017f0ffc05fc907017f035405fc601017f02fc06bc03f1349035625089ba81931784064c6150193183c47f4095815a02560008095967602562b3809583ca02565988095873a025646880958a3202561eb80b2812702b4049c06901270004049cb3b0127159c049c1e501272cc4049c39d01272c7c049c08d01270f3c049ca17012714b4049c96901270254049c0930193131c06440d382da02b60568b32819b135430840ad967202b605680cd819a2cc2067c43512d5033600080cd967603362b380cd8efa03361ce80cd9646033606680cf85a6033e06780d38b5e034e28c80d387ae02ca067c0cd019f0b4c067c001019f2cec067c77d019f2c8c067c6ff019f0f5c05940cd8002033659d80cd9646033606780cd8b5e0332067c001019f2cec067c567019f1df4067c39d019f1464067c8d1019f0f5c05940cd9646033637680cd8dc2033637f80c98002032659d80c987ae03262b380c98efa03261ce80c98896032604f80c9857a032659780c9818a03261bb80c989ba2cf205dcb23017726742ee40b9811a1e9205ac08d016b1a1c41a40b3873a02ce22580b3857a1bc2056c21f1671029e59380a783d611da04fc9d711590276593809d967a0276131809d88a202764ce809d8ce202760f585da81270004049cb3b01270e74049c10d01270f3c049c09313b900060008b3281231cf4048c3e51d7d023e2bc85e88117068417d4089963e0226481889a80fb0a3c22c407b964e01ee250807b909201ee23980f480f309a44aa405d963e01762e3805d8d76192a02cc0690d3d015e1bc8057929e192a02aca0b038d003e37d8900800b2c7c002c64b000b0144002ca8100a9000659c8001801e0006000800587ee0016007800582160012014c04b002d00160028029963e00a63c380298eda00a60078029821a00a63e780298db200a63838029838a00a61428029800200a63d58029889200a63b98029804600a65978029888a00a610f8029950200a6325802994da00a647d802991e600a65008029834200a626c8029861600a6147802995f600a656080c880472c7c011c9030047087c018400f801e2ce200bcaa902ed003e014800f801e005e49c8017800a005e0008017963e005e36c80178f0e005e3838017802e008e52c80238046015e11080578ac6015e2b48057850e015e59e805793de015e24780579586015e22380579662015e5938057921a015e553805783da015e0ec8057831a015e06f8057910e015e31380579502228a011c93900471b64011c70700471eac011c8e30047008c02bc5670f09008e02b8642802f003c00bc939002f001400bcb1f002f1b6400bc787002f1c1c00bc001002f005c011c22100471f74011c659004720d4011ca810047192c011ca6d004723ec011c8f300470684011c30b00471364011c7f515f5005e0148017801e005e00280178f0e005e00b80239272008e36c80238e0e008e00080238f56008e32c80238046016602b80598f0a016657d805989f601663ec8059921a01665938059832a01660f68059831a0166311805990ba016606a8059838e016623385e880af1e1c02bc6d900af24e402bc93f00af117402bcb3100af035402bc70300af2a9c02bc1c700af123c02bc7d900af2c9c02bca371415008e00780238f56008e32c80238052008e00b80239272)) (q (ReplayFast.packedGroup 6 0x24627f8091964e02460db80918cb606ba01ccb1f0073002401cc025007300e4038c4d50ed900e60008039967600e61ce80398a0200e6046803980722cca012cb39004b0004012cb3b004b0024012cb23004b16bc0124059843e1eca012c059004b2c7c012c001004b2cec012c567004b0e74012c501004b0234012c21f004b2394012cb2f004b0114012cb33004b11ec012c939004b0094038c10b00e31f74038c8b300e31964038c55500e320d4038c03100e30de4038c64100e30ffc038c4e100e325b420a40258002009659d80258ace009610f802591ca00965978025873a009659980258012009658f80258196009659180258a02009604680259272009632e8025889200963d580258062009632c802586f2009202cc07100b3087c02cc00100b32cec02cc56700b3002402cc39d00b32c8c02ccb1f00b32cf402cc08700b3140402cc51900b3218402cc08d00b313b402cc46700b3198402ccb2700b324e402cc53100b30164048c3c30021021e00080879676021e2d78b2280cf126c033c21f00cf2cec033c56700cf1404033c51900cf2184033c2e500cf1654033c4e100cf0234033c46700cf2174033c37900cf0dcc033c45300cf1984033c63f00cf07bc4b8400980122cca006cb39001b126c0494009801a002659180098de6002658e80098dc6002637a8009963e00263ad800980d200260338009967200263bb8009889600260008009967600262b38009810e00263d7800980121122043c001010f2cec043c39d010f1abc043c0ed010f0df406240398eee00e63d78039927200e632c803880cf2ce4033cb2300cf0034033c6f300cf2c74033c06900cf1d6c033c77700cf1b8c033c6f500cf2c7c033cb3d00cf112c033c00100cf2cec033c55d00cf0e74033c49b00cf1344033c3c900cf1124033c51b00cf1964033c08d00cf03b4033c5ff0e8d0036599800c80c70004031cb3b00c70e74031cb2300c71574031c51300c71464031c035164d017e000805f9676017e1ce805f967a017e2ae805f964e017e276805f8a5a017e242805f89aa017e05d8786806b135454c400d806a003649c800c806f01440bd400d8002003659d800d806e00361ce800d801a017e4be805f8ace2ce2006c071001b00d4006c001001b04bc006c087001b00dc006c091001b2ce4006cb27001b2cec006c39d001b159c006c21f001b051c006c52d001b25dc006c30f001b11cc006c931001b1984006c5e9001b1fbc006c1e9001b048c006c23f001b018c006c067001b0604006c4c7001b097c006c00d00bf034402f4091825e024603880918002024659d8091873a02465918091963e024632e8091900202462b580918436024641a80918a5a024629580919382024626a809188c2024659780918f0e02463308091808a024659c80918f1202463ca809182fe024624280918062024625a809191fa29ca043c037010f00d4043c001010f2cec043c39d010f2cf4043c55d010f14b4043c52b010f1184043c661010f2ce4043cb23010f0004043cb3b010f1354043cb3d010f1574043c21f010f126c043c485010f0274043c787010f14c41e14037800200de59d8037873a00de01b808788ce021e59c807f967601fe2b3807f8906146201cc4490073112c2c24037967200de0008037967600de01b8039964e00e62768039967a00e6038803989e200e62798039806a00e658f8039801600e60f2803983c200e64578039817200e621a803980fe00e610f8039800200e659d80398ace00e65938039873a00e601c8087965e021e326808791ca021e06a8087894a021e0ff8087890a1fca01cc045007300e4051407f843e01fe19e807f8c72241201cc21f00732cec01cc567007312e401cc3730073121401cc3d7007321941a8400b843e002e000800b9676002e276800b967a002e278800b825e002e381800b9526002e4b1800b9662002e43c800b90ba002e597800b916e002e1eb800b864e002a01bc035006f04bc01bc001006f2cec01bc939006f00dc01cc239007313b401cc1cf00732cf401cc50b0073197401cc10b111900de0388037825e00de01a8037927200de26680378cc200de0008037967600de381803788f600de1ce8037810e00de32e80378ad600de0858037843600de01c8037913200de0c0803780a200de1bc803787f200de1ff803780fe00de01b8091818e024619d8338810f0004043cb3b010f04bc043cb23010f01c4043c035010f24e4043cb3d010f14c4043cb3900b3157402cc4cd00b3198402cca9300b3087c02cc49b00b30f0c02cc7cb00b3111402cc05100b32cbc02cc9b10f0d00d60388035963e00d201fcec3007f140c01fc73f007f101401fc745007f103c01fcf7b007f15d401fc091080d00e60f08380806b000401acb3b006b023401ac6af006b043401ac39d006b2ce401ac567006b087c01aca17006b14b401ac97d006b0f5c01ac46b006b118401ac485006b2cc401ac2bd006b00d401ccb27007300e401fcb3d007f0164005c21f001704bc005cb23001700fc005c2bf00171be4005c98900172c74005c1470015016659c80599646016619380598dce016642e8059963a016605b805880732c9c01cc56700730e7401cc2630073029c01cc61f0073021c01cc625007306cc3514035800200d659d8035873a00d604680359672) (q (ReplayFast.packedGroup 6 0x24015c6bd00570144015c00100572cec015c02300572ce4015c48300571354015c00b00570884015c00d00570784015c8d500571114015cb2f005700c4015c8a500572854015c7cb0057297c59340238016008e00c80238012008e58f80239212008e015802387ae008e08f8005967200160058005844200160048005963e001635e800583c2001602c80058af2001200ccb330033003400cc01900472024011c00900472c7c011c6bd1309006659c80199646006600080199676006600c80238a22008e011802f83ca00be37f85ae80470004011cb3b00472c7c011c01900472ce4011c4850047120c011c00b00470874011c00900471af4011c08900472cbc011c00d00472854011cb27004713c4011c4f30047092c011c023005f12d4017c439005f0c3c017c1e9019d008e59380239672008e50280238cd2008e18080238d9e008e0f58023861e008e25080239402085200ccb3300332ce400cc00900332c7c00cc6bd0033022400ccb2f0033002c00cc21d003310fc00cc00d0033000400ccb3b00331df400cca1500332c9c00cc4f1003313cc00cc03900330064011c5770bad00665938019849600662508019843a00660048019963e006635e80198112006659780198002006659d80198b120066229801986ea0066058801983d6006631f8019848e006610c801980ca0066233830e801b2ccc006c00b001b2ce4006cb1f001b0024006c6bd001b0884006c02f001b0f5c006c00d0033111400cca190033019c597400d805e0036005800d96460036000800d9676003658f800d801a006600480198d7a006600c8023804600d601b8035806a017e59c805f890a017e241805f967a017e593805f84a2017e110805f83c2017e219805f88c2017e22c805f9402017e0288060805f2cf4017c0630019008e59c80238016008e11080238012008e0068023967a008e58f80238d7a008e59180238002008e59d802389da008e05a8023964e008e3c48023806a008e0088023921200ba00cc0090033003400ccb3d0033002c00ccb3900332c7c00cc6bd00330064011cb270047094402f40198ff62612006c019001b2cf4006cb39001b126c006c00b001b0874006c257001b2c7c006c009001b1af4006cb23001b0004006cb3b001b008c006c00d010f1164043c11d010f00dc043c4d5010f120c043c485010f1984043c33d010f1854043ca7f010f1e34043c04b010f04bc2a04037967600de1ce8500801b13a4006c4eb001b144400640238016008e59c8023843a008e59e802384ae008e59180238002008e59d80238056008e0118037873a285a011c48300471354011c4e9004713b4011c66100472c9c011c3c30f0d006659980198002006659d8019963e006600580199672006610e8019967a006624d80198012006635e8019811200665978019887e0066241801984ae00663be8019804600661eb80198a2200662358019939e006659880199396006645c801980321b7a011cb2300470004011cb3b00472c7c011c00b00472ce4011c21d00472cf4011c49b00470024011c6bd00470224011cb2f004710fc011c48300471354011c25700470e74011c0570047021c011c52b00471a5c011c4e9004703243c3400b963e002e004800b8046002e469800b8046002e004800b963e002e46b800b967a002e0058037967200de0008037967600de01b808d89360236242809c80472ccc011c0090047008c046cb1f011b1af4046c65d011b2c9c046cb39011b0234049c21f01270004049cb3b012700dc049c4850127120c049c00b01270e74049c52b012725dc049c3d701271984049c07b01270844049ca7f0127012c049c17b012710ec049ca19012715e4540407b964e01ee252807b8cd201ea011cb3300472c7c011cb2300470024011c5a900472ce4011cb3d0047126c011c08d004700dc011c00b00471af4011c93900471124011c5310047132c011c4cf004502360468b32812324343c6408d963e0236004808d8d7a238a01bc00b006f000401bcb3b006f0e74280400b963e002e004800b9646002e000800b9676002e0058037806e023601a808d964e0236276808d91a62cf202cc43b00b3087c02cc4a100b3016451c4037966600de0488037963e00de0058037800200de59d8037967200de00480378d7a00de46b8037817200de593803789e200de049803788ce00de01b808d888a02365c1808c806f198401b4093800211b2048cb1f01230004048cb3b0123002c048cb3301231df405c400b80162cca046cb2f00cf240c0184037967200de10f8037895200de2c4803680b328040284039800211b2005c00900172c7c005cb23001716a4005cb3900171af4005c00100172cec005c8e300171124005c7ab00170794005c65900171f6c005c21f0017008c005c02b00171454005c46700171984005c03900172c9c005c00b00b3196c02cc05900cf221c033c23500cf0494033c1d100cf2264033c0cb165d00e659c8039963e00e632e803980ce2cf2011c21f00470794011cb1f00470024011c6bd00472c8c011c00100472cec011c4830047132c011c9630047008c597402b800211b2012c8e5165d002659180098002002659d8009963e00260048025804a00ae038802b873a00ae01c802b8ad600ae599802b8b4e00ae3bb802b811a00ae055802b8056) (ReplayFast.packedGroup 6 0x6b627d867a835700040d5cb210357250c3b141a9964e06a6132881a834f2c9c0d3c1ed07c102ae08480aa820304044e640bd817a2c7a02fc27700bd04861618120812f054c04b4135941e04d204ac46101290246356809080c7200403140cf819e2cea05fc56d017d02ce34080b2834713544d04037800200da0cfc0010abd06661c28b2e83272c9c0c9c10d03271a040c9c8170a51063e086818f8d5e159201fc19d007f0c2401f41878eda061e0e28786830b01bc0e8406980d2061603681859642061647b8b30826b0f5c09aca0d026905ce24781738f0a05ce115889c826b04d4598416f93fa05be503831682db163459c416b88ea1a320b2c7b51bd1058e025816385a6058e394817682c31ddc599415f86960aa20accb2102b32c8c0acc6f302b317d40acc32505f5055e59081578bfa24f20aacb1f02ab001433e414f9086053e3308180828b260c09ec06f027b17d40e341279662049e7688430824732ec091c7f11971048656e812193fa200a08bc93714350216042811781da0c12084c41102132944084cd3d0213354c084cd6d0213108c084c19702132884084ca23164d041674981059d16041675689f681570fd4055c41101572944055cd3d0157354c055cd7301571034055cddf01571c54055c40b0157376c055c70f015710ac055c34b0157163c055cdd701571b24055c429015702ac4f240d387ea034e20880d394a2034e69e80d39aa6034e6b980d3881a034e6ef80d38e2a034e6b680d38816034e6ed80d38e1e034e21580d38696034e2c780d39bae034e36480d38852034e4fa80d38072034e74880d381fa034e76480d38e82034e00f80d3885a034e38d80d38f82034e1b480d38af6034e069810599720416129810585b604161f281059d8a02c2081cb3102070e4c081c32f02070a8c18840fd9d5603f675480fd92523a2a07ac4ab0d6903ce415852a81e302943b740ef80da1762076c54d01db29ec59e40e9967203a642e892a81cb0e94072c47b01cb2b942804009964e002600480e59156039649b830a80132c9c004c1a300131554004c3f30011037615880db8bee237a06ccb2701b3089c4b740d7964e035e70880d7832e28a2064cb3101930cbc06440d38822034e52880d38832034e6b880d3884a034e6ed80d38e1e034e39680d393ea034e69e80d39aa6034e6b680d38b1e034e6eb80d38d92034e38e80d38c16034e74880d39d52034e01980d39bbe034e38a80d38e5e034e1a580d3803e034e38c80d38e36034e74a80d38e72034e01c80d386d2034e2bd80d38cca034e65d89d481a30014068c84d1641033e1cc85b2819721c459340c9966203261cc85a080530114014cb2100532c7c014c5b900532534014c66b0053066c014c68d00531904014c06f005300a432540c586c6031624780c58fce1a1205fc561017f18a459e40b98b5602e605c8b40811b02340f940bb8ada02ee4a28448817305cc3af40b785a602de36880b783ee1bc2059c6030167192c059c22b0167096c45a40b18e7e02c62c080b1882602c639e80b19eea02c620380b1863210ba056c1430d2902ae38e80ab93be02ae70880ab94462882053cb21014f2534470409d833a0276504885c8127024c59d409587ae025623189c6812725344764091918202462f883c4811f2cc4047c94d0d190236590808d92961a32044c25b03e5021e3308087822e021e0a5845880fb2c8403ec5f70d1901ee03781cc80cf252c36d40638cb201f2030cb2700c30fcc030c30b00c32b2c3cd405f8cc6017e320865280b32cec02cc00100b323dc59040399d2a276a01bc55f006f058c3b2403588720dba018c6af12ad00be2b0802f966600be59e802f8eee1922015c0051651008e2f0802382ee008e0c180238dd22a5200cc2490033099c329400d84ae0f0a005c2490017099c32840098f260e0a002c001000b2cec002c0050013159c59c40059666001659c80058002001659d8005963e001600480058d7a00160058005803200160068005806e00162418005844200161ce80058a5600160f0800588c20016002802380b2008e48180238af225e2002c001000b0064002cb3b000b0034002c39d000b14ac002c3d7000b1184002400d80120036011800d8b120036591800d963e0036006802b8efa00ae50a802b964e00ae35e802b811200ae597802b803200ae005802b967200ae000802b967600ae10e802b849600ae053802b805600be26a802f890600be242802f80f600be500802f8bc600be21c802f8bae00be239802f8d2e0242015cb3900570874015cb3b00571404015c43f00570e44015c3a11221008e58f80238012008e00680238efa008e50a8023964e008e35e80238112008e59780238032008e00580239672008e00080239676008e3258023873a008e28080238a56008e26a8023890a008e2eb802385a6008e39080238f1a008e0f68023843a008e50280238496090a00ccb3300332ce400cc00b00330064011c22100470024011c00d00472c7c011c00100472cec011c02300571354015c483005700ac017c589005f240c017c8fb005f23cc017cb2f005f1114017c7eb005f02bc017c4a7005f1284017c221005f2cec017c47b005f0784017c8d5005f012c017ca6d005f00bc018c4f1011d00be593802f900200be2aa878280570064015cb1f0057))))) (q (q (q (ReplayFast.packedGroup 6 0x2f62dc80bd808a02f659c80bd89aa02f615c80bd858602f653480bd847602f605980bd833602f659d80bd80de02f62fe80bd817a07f62b381fd838e07f613f81fd923e07f6432877483df0de40f7cb2303df1db40f7c4d503df29a40f7cb3903df26f45434171800a05c609585a480b30b1402cc2bf00b301640b8cb3302e322dc4c4405982e201661648059825e016602c81ef88762ce202ccb3300b301640f7c17f03df07bc0fec567167107be08c81ef86f217820b8c12f02e3001c0b8c16902e305c40f7cb390bd106be02581af82aa192a015c00119a1001659080018002001659d800596720016002802a82e7069c109410b8092060a002c10b000b00140da416d89aa11320a3c3950971032659880c988d60322077c00101df2c84077c00b0ac9039e03780e788d6039e0a280e78732039e4cb853280030004073cb2901cf0784073c00101cf2ca4073cb3901cf042c073c00101cf2ca4073c56d01cf0a54021407788aa2cca034c62114cd01360d78b288077109401dc40b007735f401dc7331ad900b6597802d86ee00b6222837e8053002c58f400d90da2c72005c00100171abc005c00b001b2544006c51b001b1964006c1e1001b0034014c029005b0e94016c937005b252c016c94d005b2cc4016cb39005b0874016c56d005b077c016c787005b061c016cb23005b1db4016c1a7005b04bc016c03b005b0154016c069005b039c016c0ef005b0c2c016c02d009b1944026c04b009b18cc026c53b009b168c026c219009b126c026cb3d009b013403bc3b300ef1bd403bc8671089013643f81c6805b2c74016c76d005b04bc016cb31005b0de4016cbc1005b2cbc016c32f005b0dac016c333005b0a9c016c16d005b0134016c2b7005b118c016c3a3005b00b403bc30f00ef01dc36940ef8f0e03be0d081e281cf06c4073c8190c0501a63c380698e1201a648b8069838e01a60d880698c0601a6235806984b601a60d0817280ab01bc02ac06d00ab183402acb1d00ab245c059403b967200ee014803b801600ee28d803b83c200ee10e803b8eda00ee097803b87ae00ee507803b95da00ee458803b807601560348b1c8077253401dcb3100771abc01dc0010077071c01dc13d0077183401dc1ff016500a659c80298d5e00a60008029801600a628d8029843a00a6346802980de00a6349802983c200a64a880298ada00a63b680298f0e00a60978029814a00a63ac80298fae00a6458802983a200a659380298f0a00a60c68029832a00a60f7802988ce00a6290802980ae00a606a802990ba139a006c00b001b2544006c787001b1ec4006c76d001b146c006c6af001b0784006c1e31671002e59c800b8052002e101800b929a002e598800b8efa002e087800b82c2002e0f2800b80aa002e357800b8052002e0a3800b964e002e05f800b8406002e4a6800b9662002e4a5800b926e002e0fe800b821e002e0b0800b83ca002e220800b9646002e103800b8f0e002e185800b80160036006803b967a00ee298803b932a0f0a006c6af001b00a4006c94b001b051c006cb27001b07f4006c445001b2cbc006cb23001b1e1c006c203001b2534006cb31001b043c006c161001b0794006c629001b2b0c006c0ef001b00ec006c0e7001903be50380ef8b3a03be24780ef963a03be23580ee8017129c005c49b0017002c316420791062c8a0a3c203028f07f40a3c77d028f043c0a3c161028f07940a3c147040f081c104c441041311cc0e842078406081e0148207929a081e59882078efa081e087820782c2081e0f28054840700a4101c94d04072cc4101c1fd04070794101c6af04070004101c06f04071834101c0b303ff01b40ffcb1d03ff043c0ffc917167100a6087802982c200a60f28029805207fe02c81ff8f0a07fe59881ff87ae07fe01881c6805300a40ffcb2703ff07f40ffc77d03ff043c0ffc16103ff07940f7402983fa00a63be8029821e00a60ff802982c200a60f280298d5e00a600080298d1a00a60378029828a00a60e38029802e00a658e802988d600a60248029966200a60148b2e83ff043c0ffc16103ff07940ffc05903ff1e140ffcb3103ff0f5c0ffc031038d07be35781ef800207be46481ef80de07be0e881ef838e07be00b81ef832a07be0c681ef8a3a07be23381ef8a4207be02881ef83de0c3a0fec21f167104ce0998b1c83df0de4543411582ee045608a818083db15ec21341eb8ea2126a0f3c7a91645078e09781e3808a078e30181e3836e2cba0efc1e10541077659481dd83c20a720edcb3103b719d40edc47511b9076647e81d991ea07660f981d980de076634981d9915607662f281d9964e07661eb81d988e60732045c1f301170c2c045c0a50115075e34681d7864a075e23a8786836f012c0db40d183ca03460aa80d181a2075e32581d78e4e28e20e5c005039705540e5c325039708ec32841c989aa1e1a0d8c10d0c9506a64688b38834f1e5454f41a588f61f32035cb3300d70d7c035c5b900d716c4035c1b100d70694035c7d700d706a4035c06b034d071602b8aaa8383203c14541bd8b322cea0ddc1f7127506e61eb837081fb3a4407e41b78e4606ca0dac1e1036b088429c41b3844223e2080c101163d00260048b20817b02f4597405f8d02017a048c7790121045e08b8b3a835f058428d41ad9676) (ReplayFast.packedGroup 6 0xa62b5802983c200a6087802980b200a601480758a3201d607580758926071a014c005005300a4599405982aa01660038059965e0166035805983c201660388059806201660528059845601660448044800f01ac003cb2f000f15ac003c0f9000f0de4003c3d7000f2194003cb33000f001c02cc10d00b320a402cc1df00b322b402cc9c900b325ec02cc18700b3095c3774007965e001e0358007800e016612d8044800f0004003c059000f2c9c003c01d000f001c03ac10f00eb11ac03acb3100eb16e403ac46700eb01ac03acb2f00eb15ac03ac0f900eb078403acb1f00eb011403ac8fd00eb02f403ac19b00eb022403ac47300eb055c0c2405980020166002805988d6016659880598b720166597805980d6016633580598cc601663208b1e800f0004003c005000f11ac003cb31000f16e4003cb2f000f01ac003c00700b321dc02240078002001e002800788c2001e00e800780d6001e1bc8007965e001e2b580079672001e07c800789aa001e26d800790ba001e4bd800780b2001e116800788d6001e59880078b72001e432800787ae001e0458007800e01d603a80778fe201de12d804480eb2c9c03ac32700eb2ccc03ac1a500eb01dc03ac83300e9037606e800481f3088459c408b8002022e002808b81f2022e413808b84b2022e591808b80d6022e1bc808b83c2022e022808b963e022e59c808b84b6022e47e808b83ae022e045815b82d2056e052815b89aa056e23a815b85f6056e26d815b950e056e149815b8d26056e0d3815b8882056e593815b8cde28aa07cc82501f301ac07cc37901f3007407cc1e101f3119c07cc46101f322b407cc2d301f32ce407cc22101f325ec07cc66101f3043c0bf40b582aa027e000809f8c06027e12d809f83e6027e115868c81130004044406b80d6027e0aa809f8096192a035c00100d70014035cb3300d72c7c035c0b500d7002c035c01d00d7043c035c06b013f055404fc1e1013f150404fc115013f05dc04fc139013f056c04fcb39013f15a404fc85d013f192c04fc651013f027c07cc68d01f30e9407cc52b01f3133407cc7db0ba902d600080b5967202d62b480b5803a02d60aa80b580d602d632580b5809602d632880b583c202d605a80f98a8203e608a80f9813e03e609c80f982b605aa05ac06b016b135405ac155016b2ce405ac569016b229405ac8e5165d027e002809f82ea027e037809f82a2027e025809f9666027e0b1809f82ee027e00b809f82c2027e2ea809f8eba027e2f5809f8da2027e378809f837e06ea035c2211671007600e806b8efa2cca02cc37900b3135402cc4a709c100760aa801d803a20d2018c00100631a34018c0a50ed90076412801d9646007659c801d80020076002801d9666007605a801d9662007604f801d80b20076169801d83c20076110801d8ad2007600e803180d600c60b88031964e00c648e8031963e00c65438031801600c623a803195d200c64648031806203e637880f981f206d6061802c82e301ac0b8c01d02e3088414940d580162c7a035c06b074d03364b28004816b016405ac09f016b01ac05ac56b016b001405ac1e1016b02d4066c167056102d600080b5800a02d658f80b5919202d64b380b580e206d2035c09f00d70164035c2d300d70784035c12f00d71bac035c6e900d71b84035c6ed00d70294035cb1d00d7071c035c06d00d72cc4035cb1f00d70004035c00500d7209c035c8c900d703ac035c94d00d715ac035c51900d714ac035c1c900d702d4035c7c900d5027e59c809f9666027e3be809f813e033659780cd888a01660b8805982aa01660f080598ad6016659c80598442016602c80cd9646033626d80cd8906033603880cd8392033606680d5825e03560d380d5966603563be80d58396035641a80d5851e035606a81d19216073a0e5c259106906d64a6851882e3007459c4059844201662f0801d86f200764a7801d82aa192a003cb39000f001c00ec059163d001e10f8007803a001e00381718cc202063e5808182f6020621d8578803b0074040cb3101032ce4040cb1f01032c8c040c17101030164040c56701032cec040ca69010315b4040cb33010302045944171964605c60b881b589aa06d6534891e835f06d45944171964e05c6599817180b205c60408171965205c61108171853a092a0b4c00102d31db40b4c0a503e5020600280819646020614680818532020600580818eda020659d80818df6020637a808188d6020202cc00500b3079402cc1e10a350076593801d80b200760b4801d965200760f0801d803a2ce20b4cb2902d307840b4cb3902d308840b4cb7702d30a7412540bd967202f621d80bd82fe02f608c863a80b32cbc02cc00700b32c9c02cc059017b15e405ec473017b05a405ec171017b000405ec005017b0b2405ecb2f017b2c8c05ec6f5017b1e1c05ec1a7017b2c7c05ec155017b23f405ec8f5017b16e405ec325017b1fc405ec06f017905c60aa805082d306bc0b4c00102d300140b4cb2302d30bec0b4c76d02d32c7c0b4c15502d3069c0b4c22d02d323d40b4c5b902d3072c0b4c7f102d301bc0b4c5fd017b091c05ec96103a101660008059800a01665978059907201660258059835e016602c80bd82e202f60f780bd82d202f659180bd963e02f60aa80bd91fa02f63b680bd91ea)) (q (ReplayFast.packedGroup 6 0x2e651c80b99d1e02e61848344816f00ac05bc005016f000405bcdcf016f35f405bc197016f00cc05bcddf016f1c5405bc72f016f0d2c05bc01f016f1c6405bc71b016f0fd405bcd71016f109405bcddb016f1c3c05bc72d016f27d405bce95016f1ce405bc0a7016f2cc405bc123016f193c05bca51016f34f405bcd53016f35b405bc58f016f375c05bc6c9016f1c7405bc60b016f02dc05cc06f01731b9405cc08d01730bec05cc5c1154902de08180b7838e02de07680b7824e15e2047c005011f2c9c047cb31011f23cc047c19f011f06ac047c3e7011f256c047c0a5011f1fc4047c315011f071c047c65b011f15e4047c1430bb5022e002808b8052022e59d808b80162cca040c08b01030014040c08f01032ce4040c6af0103020405bc7ab016f0de405bc029016f2cec05bc4d5016f08b405bc0b5016f23d405bcb2f016f15b402940b5800202d659380b5915602d656f8008811f0014047cb39011f1abc047c029011f2cec047cb1d011f0204047c835011f021c047c7ab011f0de4047c08b011f2ccc047c4d7011f1764047c137011f0634047c221011f2174047c56d1555022e002808b8052022e59d808b80162cca040cb1d01030204045cb2f01173a6c045c0411665021e0008087800a021e037808780da023a020cb390083087c020c005008300a4020cb3b0083002c020cb3900831abc020c041010f2c9c043c28f010f02fc4d8404796061b52020c005008300ac020c0870083391c020cb39008300a4020cb3b0083002c020c6af0083238c020cdcf00830134020cd7d008323f4020c8f50083048c020c64f00832944020cd4b00831064020c5f90083377c020c01f0083065c020cd7100831094020cddb00831c5c020c42d00831c6c020c12b0083146c020c78100831dcc020c4d50083240c020cf7500832f04020cfed00831964020c37900834004020c01d008332ac020c0450083027c020c1bf008301bc020c08b00832aac020c4df008305fc020c177008302fc020c5610083011c020c041016b384405acb3d016b10f405ac72f016b202405ac34b016b37a405ac7c1016b052405ac13f016b082c05ac70f016b325405ac72d016b0d3c05ac109016b27d405aca21016b163c05ac039016b140c05ac0d7016b375c05ac405016b1b2405ac40f016b1c7405ac347016b3a4405ac9f9016b3d8c05acf65016b141c05ac0f7016b25d405ac61d063d022e000808b800a022e47e808b9676022e21d808b8882022e239808b83b2022e0e6808b95be022e49b808b80ce022e04a808b80d2022e42e808b8cc218da043c001010f0014043c029010f2cec043c00b010f1354043c8fd010f2f04043cb39010f0de4043c01d010f1abc043c825010f0884043c56d010f25ec043c4db010f2a1c043c293010f1384043cb27010f0704043c045010f027c043c06f010f2644043cb31010f021c045c8c1011704ac045c441011722c4045c12901171b44045c5e5011717ac045c1bb01171a4c045c9370c55021e45d80878e0206e2040c00501032ccc040cb1d01032ce4040c37901030074040c6af010301ec040c8e3010300f410f407b800a01ee014807b967601ee005807b89aa01ee59c807b8ada014a014c02900f7159c59c40778b6a01de3158656805300a459c406b800a01ae000806b816e02e2031c00500c71abc031c1bf00c70704031c0630ca1013e002804f8002013e357804f9666013e3d7804f82c2013e00e804f8ffe013e3fe804f851e013e031804f8c96013e328804f82c6013e0a8804f8de2013e362804f8316013e0fb804f8b5a013e2d5860c80530014014cb3300530074014c6af0053001c014c04d00531eac014c8e30053087c014c659005300a4027c7fb009f013c035c06b00ef004403bc12500ef04b403bc1a7110d01ae002806b851e01ae357806b80b201ae325806b80c601ae0e4806b890601aa031c37909c1016648b8059809601660988b1c809f0014027c801009f2cf4027c28f009f1964027c6af009f1f6c027c063009f0504027c9b7009f0004027c461009f132c027c6d9009f0044027c059009f076c027c7d7009f230c027c45f009f0e9434940298cb200a659380298052013e070804f81c6013e230804f8fb6013e027847880530014014c65900531abc014c07700530044014c125005304b4014c12b0053069c014c85d00532c74014c887005300a403dc7b10b8101de0028077964e01de357807780ee01ee330807b88ce01ee220807b838e01ee014807b80de01ee025807b813e014203bc08100ef05fc03bc04b00ef014403bca3700eb01bc04f406b800201ae32c806b900201ae147806b878201ae3eb806b8cc201ae043806b8c1a01ae230807a80b3004402cc153078100a632c802982f600a60bb8029802200a60968029834e00a60658660803b001400ec1e5003b078428d4007800a001e00e800780d6001e5918007800e00a61bc802983c200a659c8029844200a62b48029807a00a60298029963a00a6265802980e200a60a28029836e02d2003c001000f0014003c00700532cbc014c06b005303e4014c56b0053022c014c37900530784014c155005300a402cc4d500b311d402cca8700b31a3402ccb3300b301bc02cc0dd00b32cc402cc83500b31ebc02cc5d900b3039c58e4029800a00a60aa8029800e) (q (ReplayFast.packedGroup 6 0x28f4023c163008f0474023c095008f047c023cb31008f011c4674043800a010e00080438066010e35780438c96010e328804382a2010e0208043837e010e5998043825e010e01780438a36010e3c0804383e2010e01280438052010e59d804380ea010e59c804389aa010e32c8043803a010e2b08043817e010e5d38043967a010e59380439012010e10f804380b2010e4d78043922e010e0b18043888a010e58e8043965e010e0438043826a010e0e38043870a010e05c8043812a010e5a080439662010e56f80438bda2322017c075005f2ce4017c4d5005f0884017c56d005f2394017cb2f005f0014017c029005f2cec017cb39005f0884017c025005f00cc017c01d005f1abc017c4bd005f0144017cb1d005f05dc017c7cb005f021c07d40258002009600280258052009659d802580ea009659c802594d2009626a80258066009600e80258d5e0096026802592a600965988025804a00be097802f8de600be371802f8dd200be58e802f918a00be028802f844200be0bb802f836600be3e5802f822a00be220802f965e00be0178043809e010e5938043810e010e2398043947a074a012c005004b0104012c161004b00a4012cb3b004b2ccc012ca0f004b1abc012c075004b2ce4012c0bb004b1354012c04d004b010c012c02500c72394031cb2f00c7184c031c1f500c70244031c03300c70074031c64b00c71944031c06300d70144035c8a500d70544035c06b02ed009600280258052009659d80258d5e009603a80259672009605d8025809a009659980258086009626a80258352009638080258186009203ac00500eb00a403acb3b00eb002c5994041800a0106014804196760106020807580162cca020c04100eb001403acb3900eb1abc03ac56d0f55010600280419672010632f8041800a01063578041808201d60198075803a01d65558075967201d602b807586ee01d63258075965e01d60258075914a05da020c005008300a4020cb3b00832ce4020c6af008300cc020cb3300831114020cb2f008320d4020c77d0083197c020c16100830074020c4bd00832c74020c0510083021c020c12b002d00ce0008033800a00ce0148033967600ce00e80338d5e00ce0408033814e00ce5988033811600ce1168033967200ce0198041906a01060b08041808201d62228075887601d62208075965e01d647a8075816a01d623980758da601d62bc8075802201d6372888080830014020c6af0083022c020c03300831eac020cb3900830de4020c65f008315b45554033800a00ce00080338066010601480419676010604580419672010626a80418d5e0106040804186f201060208075895201d60418075888a01d621d8075888201d61478075965e01d62bc8075964e01d647a807582b201d60008075800a01d62398075805201d659d80758d5e01d60408075814e01d65988075803a1b4a020c00100830014020c02900832cec020c08b00832ce4020c379008300cc020c08300830a3c020c6af00830204020c0a700831354020c01d008312a4020c44500832cbc020cbc1008323d4020c00500830004020cb2700832cc4020c6af00830564020c075110100ce0008033800a00ce01580338cb200ce0148033967600ce04580339fda00ce59c8033845a00ce26a80338d5e00ce0408033814e00ce7688033966200ce1bc8033a00200ce00e8033811e00ce59780339d3600ce47a8033920600ce09180339eea00ce32780338ada00ce05d80338ac200ce05f803394a200ce72380338a3600ce59980339afa00ce59e8033887a00ce59380339c2200ce3be8033808200ce4048033832e00ce6a580339bd200ce01980b7883202de6e780b7829202de30280b79ae202de6ef80b79a7a02de38c80b7884a02de38a80b79aa602de38d80b79bb602de39780b79ada02de38780b7869602de2c780b78e5a02de3e080b79bae02de4fa80b78d9202de01c80b78e3a02de1b480b78c1602de07e80b79d9202de3a080b7817202de05e80b7816e032e09380cb807e032e28380cb83da288205ec441017b04b405ec4ef017b071c05ec2b3017b0c3405ec0ed13d902de59c80b7843e02de33080b781d202de09280b783d202de05b817e81732ce405cc21f0173118c05cc469017328f405cc0e90173049405cc1e90173282c05bc4bb042d023e000808f800a023e04780b7805202de59d80b7811602de26a80b78d5e02de04080b7814e02de59880b786f202de00e80b788c602de23480b7966602de59c80b78ada02de47180b7888a02de51985e8811f2ccc047c005011f023c05bcb39016f1abc05bc56d11c5023e000808f800a023e32c808f8052023e59d808f8116023e7f6808f9672023e116808f89aa023e357808f8102023e053808f9da2023e598808f86f2023e800808f803a023e6a5808f888a023e6e7808f803e023e2b6808f8176023e2b0808f817e023e197808f9c8e023e6be808f967a023e21e808f964e023e708808f9012023e0cb808f9bd2023e019808f843e023e135808f8292023e38c808f9bbe023e1fa808f8e36023e38a808f9ae2023e397808f884a023e1a5808f9bb6023e387808f8e5a023e4fa808f8072023e74a808f8e72023e1b4808f811e02de7ba80b7816e02e611380b991ea02e612d80b9849a02e628380b99d3a02e62e080b99d06) (ReplayFast.packedGroup 6 0x4e19f80139c1e004e72480138442004e2b4801383ba004e235801388ce004e23080139666004e7e380139662004e40980138bfa004e69e801380e6004e6be80139ae2004e4e88013884a004e6ef80139bb6004e39880138e2e004e38d80138e5e004e1a58013963e004e6558013804e004e4f580138046004e1a780139bd2004e29280139442004e12b80138e1e004e8018013871a004e1e5801387d2004e1ca80139aaa004e39680138602004e7b180139eea004e6b6801393ea004e009802f8b1e00be01c802f9d2a00be1c4802f9bae00be39c802f880a00be364802f881e00be38e802f868e00be2ba802f9d2200be4fc802f890e3fb2013cb1f004f18bc013c1e31509008e23d80238a021ada00bc001002f11ec00bc221002f001c00bc569002f06bc00bc10d002f008c00bc037002f00bc00bc987002f009c00bcae1002f1a3400bc753002f043c00bc017007b001401ec569007b17f401ecb31007b11ac01ec3990a65005e002801783c2005e0a28017963a005e0378017821a005e01980179662005e44a801780a2005e0d88017802e00f60b1803d8e4e1bc2013c001004f0014013c569004f11ec013c037004f00bc013c023004f07e4013c201004f001c013c1af004f0434013c52f004f06f4013c501004f119c013cb31004f03fc013cb33004f00f4013c0eb004f055c013cb23004f2c7c013c1e1004f001c013c1af004f0434013c221004f009c020c5cd008300d4020c2d300831114020cb2f008322dc020c83700830bac020c04b0083172400b403580a2060a013cb1d004f15a4013c037004f0ca4013c007004f06bc013c221004f10ec013c041004f1d4c013c41d004f0624013cb2f004f0124013c027006901062b4804187c6243a01ac569006b088401ac03500830e34180403d800200f6598803d800e00f60d7803d821a21d201bc005006f07e401bc201006f0e9401bc94b006f1324079402f89aa00be01b802f807a00be0178b1c807b00dc01ec03d00831d64038403d825600f601b803d80de00f626a803d804600f63a9803d890600f60f0803d844200f6019803d966200f620e803d831200f6597803d888a00f6024803d830600f62e6803d823600f61bb82f6806f000401bc007006f06bc01bc10d0d1900ce23588a880470004011c007004706bc011c10d004708ac011c68d004707ec011c20100472c7c011c64100472cbc011c379004715a4011c05300472c8c011c44500470884011c22d00470784011c06f004700bc011cb1d004704ac011c0490047008c1d3402f800a00be4c1802f800a00be0f0802f821e04f2014c58f00531024014cd7d00531ccc281401d803a2c8a012cb23003b001400ecb39003b00cc00ec6af003b2ccc00ec01d004b238c012c64b004b1724012c057004b01ec597401d80020076015801d800a0076599801d804a00766be801d8052007659d801d80ea00767f6801d96720076535801d89aa0076020801d8cb20076019801da002007600e802f8d5e00be6a5802f9b9e00be00f802f808600be17d802f834e00be0b2802f995600be328802f80a200be0df802f834200be10f802f829200be1fa802f8bf200be6ef802f8e2a00be216802f80ba00be01780379c8e00de28d80378e3600de0f88037808e00de2b08037817e00de5d38037967a00de21e8037964e00de70880378a0e00de0cb80378e5e00de6b88037869600de21280379bb600de38780378e5a00de4fa80379d2a00de39c803780c600de5978037807a00de222803781a200de58e803789be00de0bc8037832a00de0538037841600de59880379da200de64a8037947a00de1848037815600de7ba8037806e01360d5804d92860136027804d92b60132031c00500c700a4031cb3b00c701d4031cb3900c70104031c6af00c700cc031c65100c71ec4031c21f00c70144031c64b00c70094031ca6b00c70074031c4bd00c72294031cb1d00c705dc031c05900c7021c031c4bb00c7071c031c53b00c70254031cac100d1011e00280478052011e59d804780ea011e59c80478082011e021804785f6011e35780478066011e10f804780a2011e3258047804a011e26a8047803a011e4728047965e011e25e8047914a011e58e80478f96011e02c8047810e011e0e3804787ae011e0238063953a0252017c005005f01d4017cb39005f1354017c033005f1abc017c56d005f00bc031c86b12250176002805d80ea017659c805d89aa0176019805d8f02017602e80638a36018e59780638ada21aa027c0f500090136000804d800a013659d804d814e0136593804d96660136525804d94920136342804d81520136140804d847a013603b804d818201365a0804d82060662021c005008704bc021c07500872ce4021c4d5008700cc021c01d00871abc021c05100871f2c021c043009b0134027cb2f009f23945be404d800a0136021804d8052013659d804d80ea013659c804d825e013600e804d80660136357804d80a201363e5804d8c960136012804d8082013632c804d897a013658e804d810e0136026804f964e013e400804f851e013e041804f843e013e02c804f8272013e0b1804f81c2013e09d804f931e013e1e6804f878e053a026cb3b009b021c026c64b009b04bc026cb33009b04d4026c1c7008f0014023cb33008f087c023c059008f)))) (q (q (ReplayFast.packedGroup 6 0x884019c007006706bc019c10d0067078401940279662009e2358027804e00de1d28037806200de50b803789aa00de1108037800e00de0d78037821a00de0f080378db200ca00cc03700330064020c26d0ca500de00c8037849e130a019c00100670014019c46b00672c7c019c055006701c4019c1c70067074c019c0a500671ba4019c14b00671834019c059016500c60028031929600c6572802c805f078c038402d800200b6110802d800e00b62b4802d83ba00b612c802d835e00b6086802d84ae00b6125802d801200b6453802d8dfa1942013c4d5004f2cc4013c46b004f001c013c1af004f0434013c1e100610036591800d800200361be800d80460036003800d835e0036086800d844200362b4800d83ba00360068027804e00b6016802f965e00be432802f916e00be598802f873200be022802f805e00ce26a803388ea00ce0d1803394d600ce46180338a6600ce3498033895a1052017cb31005f0e64017c1e1005f043c017c02f00672c74019c06d00670adc019c677006700cc01bc1d3006f053401bc30f006f019401bc3b302fd00be002802f963e00be2df802f828a00be04f84bc805b0004016c005005b009c016c00d005b15a4016c221005b0ddc016caab005b008c016c007005b06bc016c10d005b0784016c10f005b00bc016c68d005b00b401bc145026500be000802f800a00be087802f800e00be0d7802f821a00be0f0802f929a00be0178037819200de3068037828a2c72016c001005b0014016c68d005b0514016cb1d005b0324016c8b7005900be2b4802f807a21aa013c001004f0034013c37d004f008c013c221004f001c013c569004f0774013c259004f06bc013c10d004f0784013c027005f20f4017c8b7005f16e4017cb2f005f00bc01bc467006f118401bc579006f00b401bc3a5006f00f401bc0370a0100f6002803d80e200f60db80b2805b0004016c005005b2cbc016c68d005b01f4016c06f005b00b401ecb1d007b17340854037844200de0f080378ad200de003803783ba00de0d78037821a00de12c803786fa00de0068037804e00de41e8037916e00de5978037805e00de28888e4805f0004017c005005f0ddc017c0dd005f051c017c68d005f0e94017c949005f0334017c403005f11ec017c53f005f2cf4017c3ad005f130c017c4a70bc1009e2b4802783c2009e598802788d6009e1cc8027923e009e067802780fe009e26a8027804e00be597802f819200be58e802f82da00be36c802f8e122a4a013c221004f1354013cb31004f11ac013cb1f004f008c013c1e1004f009c017cb1d005f16fc017c16d005f00bc01bc12f006f02b42bc402f807a17a2013cb31004f11ac013cb1f004f0784013c221004f04ac013c033004f00f4013c3b30bd10036003800d835e0036088800d86fa003658f800d80460036110800d8ad200360ee800d80b60036086800d83c20036220800d888a003645f800d965e0036432800d916e0036598800d87320036006802784aa009e0178027804e00de0a38037923e00de0678037896a00de2638037880600de0638036807b2cc401ec143007b133401ec677007b0c5401ec31b007b2c7401ec06f007b0aec01ec6f3007b245c2cd4037800a00de000803789aa00de5988037963e00de0228037839200de0188037814600de0d3803780aa00de109803781420c52013c221004f15a4013c007004f0774013c1af004f1114013cb2f004f092c013c10d004f1adc013402f966200be222802f965e00be097802f825600be2bc802f82a600be58e802f8b7e00be34a802f828600be17f802f860e00be181802f8a6600be59f802f89aa00be242802f896a00be04d802f82e61dba013c001004f0014013cb1f004f0964013c045004f1314013c009004f23f4013c64b004f252c013ca6b004f217c3a9400d80020036002800d966200361cc800d888a0036597800d8882003658f800d80460036110800d800e00362b4800d83ba003612c800d835e0036086800d83c20036022800d8c5e0036006802780ce009e04680278d8e009e0528027862a009e03880278a66009e00980278286009e2bc802790ba009e0e980278322009e239874c801b247c006c4d5001b132c006c9a9001b26e400640238046009e21d80278442009e2b48027804e00be1bc84da804f0884013c023004f10ec013c007004f06bc013c10d004f15a4013c1e1004f009c017c12b005f2c74017c101005f245427340278876009e013802f823200d2013c43b004f139c013c051004f015c08a40238046009e58e802789aa009e110802783c2009e087802781c6009e06f80278cc2009e21d802782da05fa011c43b0047038c011c0df0047001c011c1af00470434011c56900470784011c221004704ac011c66100471284011c18300470124011cb1f00472cbc011c63b0069005e36e8004801b074c006c1cf001b01b40064013800e004e11080138ad2004e0ee80138496004e0008013800a004e0038013835e004e08680138ad2004e0f08013964e004e34680138d26004e3f48013802e004e4c1801391be004a00bc1a301e1004e0008013800a004e015801383c2004e0038013835e004e0868013964e004e3468013828a004e6e78013803e004e34980138fda004e6b280138cda004e327801394a2004e00b80139156) (ReplayFast.packedGroup 6 0x1c7c368401b9676006e535801b84b2006e45380b4803315b400cc0250033078400cc221052900560028015967600561f5801587a200561f18015827600565618015812600560a780158eaa005650780158dc61922001c005000700ac001ced10007383c001cb27000719b4001c64f00072944001c149000701cc001cd3d0007352c001cd53000735cc001c40d000700ec001cde100071c54001c72f00070d2c001cddb00071c3c001c72d000727d4001c03900070d3c001ca2100070424001c0290007375c001c6c900071c74001c60b000703f4001cec900071d04001c003002b007c00ac719002b1c6c00ac7c1002b0da400ac4d5002b19cc00acfed002b29ac00acb3d002b006400ac09d002b10f400ac503002b021400ac03f002b034c00ac405002b114c00ac301002b217400ac131002b103c00ac2b5002b0d5c00ac575002b008400ac3e5002b005400dcec500370b6c05840199fda00665358019955600661b9801988a600660768019860a10f200bc005002f2cf400bc507002f400400bcb3b002f10f400bc105002f3dd400bc8bf002f250c46c4013800a004e2b68013800e004e59d801394d2004e53580139666004e0f080138442004e08680138d5e004e14b8013831e004e00b80138056004e00280138d5e004e72480139b9e004e00f80139c1e004e00380139676004e535801394d2004e2b680138442004e086801383c2004e14b8013831e004e59e80139666004e00980199bd2006638c80198e36006635b80198126006676880198292006612c80198d6200667ba801989aa006643580199d36006659780199fda00660068019964e006680080198f2600663c880198a0e00662a580198b6200664618019810600662e180198cfe0066220801986e6006612e8019887a00666558019942600661f98019861600660308019818a0066090801984e2006613c801988ae00661eb8019941e006642b80198d1e006675b80199afa00663dd8019839a0066055801982ce352a00bc005002f2cec00bcb3d002f1adc00bc259002f2c9c00bc78f002f14a400bc2fb002f070c00bc2d7002f0fcc00bc5b1002f09742e14013800a004e59d80138d6e004e12c8013964e004e3c480138e9e004e54680138f1e004e31780138fa6004e16e85c2801b0014006cb27001b1354006cb33001b001c006cb3b001b2cc4006c94d001b2834006c37b001b0014006cb3d001b15b4006c007001b2cec006c1e1001b0884006c6a7001b0074006c01b001b1594006c4fb001b0f442e740079666001e0008007800e00360d7800d821a00360f0800d802600362dc800d801a005e26a80178046005e00b80198db200f200bc005002f004c00bc023002f2f0c00bcb1f002f2cbc00bc017003304bc00cc12b0961005e0008017800a005e01580179956005e58f80178026005e0118017926a005e4a480178e6e005e208801794a2005e0038017835e005e08680178b72005e00680179646005e5978017805a005e6a580178832005e74d8017890a005e07680179b9e005e00f80178906005e11080178ad2005e0ee801783c2005e01880179d9e005e00b80198032009e025802782ee009e04e802793a2009e7f680279bbe009e00280278002009e01580278822009e52880278832009e6b880279282009e7ba8027929a009e80180279786009e00380279c92009e12b80278292009e12580278cc2009e1028027887a009e69e8027964e009e707802788c2009e6f480279aa6009e336802792de009e38c8027819a009e38a8027869e009e42980278e36009e0a180278e5e009e51080278f76009e75a815e8033001400cc00100332f0c00cc2590033095c00cc24b0033198400ccb270033118400cc96f0033033400cc47b0031005e0008017800a005e2dc8017965e005e01680179292005e5e18017963e005e1108017804e005e16980178302005e02580178496005e593801792de005e00b802f80f2017a016c005005b2c7c016c5c90165009e1108027806a009e044802e80470004011c00500470034011c4830047001c011c1af00470434011c013004716e4011c023004f0884013c1e1004f1a34013c07d004f01bc013c0db004f0374013c5fd004f2c74013c461004f236c013ca35004f2c9c013c027005b1114085400d80020036002800d800e00360d7800d821a0036009800d8b720036011800d844200362b4800d83c20036006802d8d1a00b603e802d80de00b606e802d8bfa00b658e802d88ce00b6230802d946a00b6593802d91ca009e5978027963e009e00b8032801b0014006c013001b0034013c023004f001c013c1af004f0884013c569004f0774013c1e1004f0e94013c94d004f2f0c013c935004f1404013c519004f047c013c467004f15e4013c027005b092c016c001005b2cbc016c10d005b2c7c016c0d9005b1904016c02d006f0b4c01bc099006f2c74019c10d00670144019c113026100b608985e8804f15a4013c22111c9004e5918013800a004e598801388d6004e0118013800e004e0d78013821a004e2b4801383c2004e01380138066004e3638013802600b648f802d873200b6299802d806e00b657d802d94d600b201bca0f006f265c4584033800a00ce2b48033874a00ce07280338a3200ce4a5802c806311ac018c3a5006300c4019ca170067)) (q (ReplayFast.packedGroup 5 0x26004801191ea06c2004cb310013012c004c5bf00131724004cb1d001304ac004c087001304c4004c01100130604004c84300130cac31a4001800a00060068001964e00060018001964600065998001800e000659d8001802a00065618001891e00065038001900e00064a58001822e000630380018ada00060f080018442000612c800184ae00060ea8001800200260c980098f2600263c88009861600260b780098b6200264df800985be0026544877e80030004004c00500130034004cb270013000c004c25900132c8c004c00700132cec004c0150013201c004c94b00132b0c004c009002f229c0224015800a005600380159676005600180159666005658f8015801600560f08015844200562b68015967a005612b829c80270014009c56d0027001c009cb3b00270784009c2210027250c009c1ad0027201c009cb3d002703bc009c3dd0b9d00460be80118f96004609c8096801b0884006c1e1001b001c006cb3b001b2ccc006c56d001b000c006c005001b092c006c0d50539000e2b6800383c2000e11080038006003658f800d804a003614e824a80072c7c001cb23000700ac001c0050007004c001c4d5000715b4001c00700072cec001c86b00073a6c001cb2f00073fb4001ca69000729ac001cb3300070094001ce4900070034001cb27000719b4001c64f00072944001ce0f00070784001c22100070524001c073000734f4001c019000732ac001c0450007006c001cdcf0007007c001c0030023089c008c225002323d4008c853002327ac008c62f002318cc008c8e7002306c4008c8a500230144008c4bd00230d3c008cde90023352c008c059002305dc008cb1d00232884008c7190023354c008c10900230674008c06d00231c6c008cd73002300ec008c02900232744008c7bb00233784008cddb0023375c008c71500231c3c008c6c900231cbc008c72d00231c74008c34b002327d4008c60b002303f4008c01700230384008c56d0023126c008c6a7002307ac008c01505f5000e0008003800a000e00380039676000e5998003804a000e009800389aa000e2b6800390d6000e59780038032000e02280039b9e000e74d800394d6000e7248003801a000e5938003a002000e0f080038442000e455800387e6000e34e8003811a000e4a680039286000e49b800395be000e573800380ce000e03780039eea000e39b80038616000e03480039bd2000e3c980038022000e17d80038f3e000e3ac80038386000e6be8003800600864c580218d4e00862a380218882008602b802187d600860ae814e800732ac001ca6900072cf4001c003004316c4010c1c50043) (q (ReplayFast.packedGroup 3 0x26222800986ee002619780098b4200262018009963a0026004800b92e6002e005800f83ce003e3c8800f82de003e544800f8d3602ba005cb2300172894005c00f0b61002600280099646002659d80099296002618580098f26079a000c00500030034000cb270003000c000cb230003001c000cb3b00030054000c8070003252c000c11700030004004c30b00131e4c0f34001800a0006110800183c2000600380019676000658f8001800600065998001802a000647b8001801a00065938001900e00061d2800195860006247800187ae000650780018ada000600580018002002614b8009821a00260888009820e) (ReplayFast.packedGroup 2 0x60006594800180022ce2001c01d163d00060028001966600060038001967600062b68001800600060068001964e000658f80018026000600a80018c0e000608b800195860006403800191ee00062478001874a0006598800187ae00065038001964600060008009965e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10100000000000000110000000010000000010002000000001090220001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10100000000000000110000000010000000010002000000001090220001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10100000000000000110000000010000000010002000000001090220001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 45, 52, 55, 60, 97, 112, 148, 184, 188, 248, 256] 0x10100000000000000110000000010000000010002000000001090220001000000 hsat ?_ (by rfl)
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
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j3.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)

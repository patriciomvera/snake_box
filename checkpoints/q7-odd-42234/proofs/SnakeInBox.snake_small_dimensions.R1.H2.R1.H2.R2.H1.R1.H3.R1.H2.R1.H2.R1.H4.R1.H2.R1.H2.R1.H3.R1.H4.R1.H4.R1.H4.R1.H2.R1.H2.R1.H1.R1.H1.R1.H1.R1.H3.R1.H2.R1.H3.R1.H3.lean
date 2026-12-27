import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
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
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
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
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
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

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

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
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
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

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2438090 : Store4 := (node (node (node (node (node (lf 286725) (lf 12684992683) (lf 14966972619) (lf 3178765)) (node (lf 663569) (lf 99517816152213) (lf 122060489179290) (lf 1884293)) (node (lf 119309428007063) (lf 103916399665325) (lf 131407143526599) (lf 100065759117336)) (node (lf 11208532131) (lf 117111478853827) (lf 140203773452463) (lf 139652607492186))) (node (node (lf 172037) (lf 4058562945784431853606) (lf 5704933395) (lf 3195163)) (node (lf 12013723795) (lf 105015642742935) (lf 139103053766869) (lf 1376391)) (node (lf 120409073885339) (lf 69823216705567) (lf 495455339819909162) (lf 15704850538)) (node (lf 810742502000967812) (lf 972891882211819716) (lf 2023651) (lf 810742502000967812))) (node (node (lf 110512261243017) (lf 132503030833321) (lf 120960574849172) (lf 3277139)) (node (lf 99516339658901) (lf 12416639145) (lf 140202699612367) (lf 15704580202)) (node (lf 12684894365) (lf 140200551833775) (lf 8389500973) (lf 116560447045686)) (node (lf 97318121824421) (lf 129207314800843) (lf 140754468831420) (lf 97318121824421))) (node (node (lf 385055) (lf 12148170899) (lf 14564368537) (lf 10201636888)) (node (lf 10671562903) (lf 855787295844221082) (lf 7181459491) (lf 1638417)) (node (lf 12819095707) (lf 1153025970560958624) (lf 1648378493627121710) (lf 14631370842)) (node (lf 129204227498147) (lf 15906513101) (lf 1153061708850118846) (lf 129204227498147)))) (node (node (node (lf 1204357) (lf 15906250925) (lf 16040845519) (lf 3293453)) (node (lf 1712273) (lf 846777897163571348) (lf 8389369947) (lf 1966213)) (node (lf 119309428072601) (lf 139100906021021) (lf 135805189808295) (lf 15436283928)) (node (lf 12013854883) (lf 954875284611965060) (lf 9372022478413690945710) (lf 17047535742))) (node (node (lf 1220741) (lf 11745452199) (lf 1744981) (lf 3227943)) (node (lf 29138736029715) (lf 9076653869361651925142) (lf 139103053717709) (lf 12214919222)) (node (lf 120409073868947) (lf 12819325111) (lf 130307900334283) (lf 100067638165556)) (node (lf 96218610196643) (lf 972891882211819656) (lf 17114783975) (lf 96218610196643))) (node (node (lf 368657) (lf 1466419) (lf 16577519767) (lf 3309935)) (node (lf 6641530511650192507012) (lf 12416622745) (lf 1144036915530023070) (lf 16912539772)) (node (lf 14832607389) (lf 17248542909) (lf 139104127639757) (lf 16107618358)) (node (lf 6789194545579406164104) (lf 1679437) (lf 2089087) (lf 6789194545579406164104))) (node (node (lf 1433745) (lf 12550824099) (lf 1794139) (lf 12080685108)) (node (lf 12282224791) (lf 1548349) (lf 15772442819) (lf 14630469649)) (node (lf 14966841503) (lf 5570650179) (lf 132507192090799) (lf 16913072252)) (node (lf 129205167055019) (lf 8707854109071898132676) (lf 141304359002353) (lf 129205167055019)))) (node (node (node (lf 1335431) (lf 8707709976289488486564) (lf 114912858317001) (lf 3260687)) (node (lf 3422724115) (lf 1499191) (lf 6241820749) (lf 17046741118)) (node (lf 7969822190145161576584) (lf 16980091053) (lf 1108012517094375590) (lf 139648178307096)) (node (lf 1351717) (lf 127007486189767) (lf 1153054011731837104) (lf 16913399932))) (node (node (lf 73735) (lf 16040452263) (lf 396363501956268052) (lf 3178813)) (node (lf 46732801187861) (lf 1515577) (lf 1135028616360984732) (lf 1638535)) (node (lf 981886983952621714) (lf 12819292335) (lf 1071986469458493610) (lf 119858847760436)) (node (lf 127005338443943) (lf 58829979607107) (lf 16577781943) (lf 127005338443943))) (node (node (lf 1417361) (lf 3557187603) (lf 135254427353238) (lf 3219847)) (node (lf 30238247673875) (lf 34638576115739) (lf 51683221176352) (lf 10201735192)) (node (lf 6375612447) (lf 12685025441) (lf 1135039063399416012) (lf 116560715481146)) (node (lf 828759099802173576) (lf 7315497029) (lf 8523595838) (lf 828759099802173576))) (node (node (lf 1695879) (lf 33538661834773) (lf 423388948615217178) (lf 12483338298)) (node (lf 3246879176145877778452) (lf 68723570810925) (lf 811045) (lf 15704342545)) (node (lf 10805829789) (lf 13624729795) (lf 140203907735759) (lf 128657088397396)) (node (lf 1053944578930204834) (lf 7449747535) (lf 141304291885296) (lf 1053944578930204834)))) (node (node (node (lf 1597603) (lf 4228243499) (lf 941365585509941392) (lf 3277077)) (node (lf 5570256915) (lf 279253966913847318) (lf 8389369885) (lf 1187975)) (node (lf 10404224882845128286226) (lf 9298010295745849426076) (lf 59930565173291) (lf 1638568)) (node (lf 99517145063587) (lf 15503843527) (lf 1153054011597390000) (lf 99517145063587))) (node (node (lf 1237127) (lf 11879702697) (lf 121510330671253) (lf 3178821)) (node (lf 117108257235091) (lf 3825639449) (lf 8523603999) (lf 14630838362)) (node (lf 10805813403) (lf 17114325151) (lf 8389501035) (lf 138550545711156)) (node (lf 127005875364007) (lf 120410282221763) (lf 8389492796) (lf 127005875364007))) (node (node (lf 1417373) (lf 3959840803) (lf 5973385241) (lf 139269)) (node (lf 87421443301523) (lf 279255615845777434) (lf 876643) (lf 12080783412)) (node (lf 10805829783) (lf 855787295642878112) (lf 1135039063399170220) (lf 16107651130)) (node (lf 10994520702001000833058) (lf 14832738507) (lf 141304358887615) (lf 10994520702001000833058))) (node (node (lf 927837191354318982) (lf 270245118056103956) (lf 122060556427466) (lf 14228168788)) (node (lf 88520954929301) (lf 12685107381) (lf 892997) (lf 16912621692)) (node (lf 2617548835) (lf 5704818755) (lf 131407411994799) (lf 15436824666)) (node (lf 4094009381) (lf 14027448519) (lf 3219847) (lf 4094009381))))) (node (node (node (node (lf 286739) (lf 15906218155) (lf 16040714443) (lf 3195149)) (node (lf 1187977) (lf 103916265447573) (lf 1810525) (lf 15704342533)) (node (lf 88520954912905) (lf 103916399665309) (lf 131407143526567) (lf 13423018008)) (node (lf 11476967587) (lf 117111747322053) (lf 8855513644349823500462) (lf 15705358442))) (node (node (lf 303109) (lf 11879702699) (lf 6107586627) (lf 3277083)) (node (lf 12013756563) (lf 135801968320663) (lf 121510733455517) (lf 12080021511)) (node (lf 102815008776339) (lf 69823216672815) (lf 486447590205374506) (lf 1966248)) (node (lf 1368103) (lf 7969930299079227113608) (lf 2023603) (lf 1368103))) (node (node (lf 6198790635083801870468) (lf 16174686381) (lf 14967054535) (lf 3318163)) (node (lf 117108525703317) (lf 12416639129) (lf 140202699612319) (lf 1966087)) (node (lf 14832378013) (lf 140200551833759) (lf 139104396091627) (lf 119858981978166)) (node (lf 101716168335525) (lf 129207314768067) (lf 140754468700348) (lf 101716168335525))) (node (node (lf 647199) (lf 12550856883) (lf 14564270233) (lf 1376261)) (node (lf 12282175639) (lf 855787295844155546) (lf 15772475619) (lf 1638545)) (node (lf 14966579355) (lf 1153024871049330848) (lf 132507192090855) (lf 1884360)) (node (lf 129205167038635) (lf 14832738501) (lf 1153061708849987774) (lf 129205167038635)))) (node (node (node (lf 1335429) (lf 12684992677) (lf 8781650092566125297862) (lf 3162383)) (node (lf 1204243) (lf 828761849185206420) (lf 6241869853) (lf 16912449541)) (node (lf 6789122479188201341064) (lf 12685058221) (lf 1108016365720846534) (lf 128653061865496)) (node (lf 12013887651) (lf 13490512067) (lf 141303419363565) (lf 16108044394))) (node (node (lf 1351813) (lf 12819226795) (lf 51132995624981) (lf 3162411)) (node (lf 46732801122323) (lf 9076626847213796245654) (lf 139103053717661) (lf 12482723847)) (node (lf 837756402579759250) (lf 12819325103) (lf 130307900137643) (lf 102266661453876)) (node (lf 100616656707747) (lf 972891882211803272) (lf 2089207) (lf 100616656707747))) (node (node (lf 630813) (lf 3691421747) (lf 135254830153926) (lf 3342703)) (node (lf 7822122132367603810436) (lf 101716973658265) (lf 6376103969) (lf 17046683655)) (node (lf 8117414157133615939732) (lf 17248542905) (lf 139104127639725) (lf 138550679928886)) (node (lf 828759099802173604) (lf 5436448843) (lf 69826438225983) (lf 828759099802173604))) (node (node (lf 1695889) (lf 12550824083) (lf 51133398278171) (lf 12214255621)) (node (lf 6715326495144419672198) (lf 68723570860085) (lf 15772442787) (lf 14630920282)) (node (lf 1318945) (lf 13356277955) (lf 140203907735783) (lf 17047289982)) (node (lf 129205167022243) (lf 1695823) (lf 17249067261) (lf 129205167022243)))) (node (node (node (lf 1597575) (lf 3288719399) (lf 132505178595533) (lf 3293455)) (node (lf 5570207763) (lf 279253966913945638) (lf 8389369941) (lf 139271)) (node (lf 7969822190145161560200) (lf 16980091037) (lf 1108016365720617126) (lf 12080971828)) (node (lf 3557072931) (lf 15503794375) (lf 1085498367919390896) (lf 17047617662))) (node (node (lf 188423) (lf 16040583343) (lf 414379549934518292) (lf 3277117)) (node (lf 83417800140907063963435012) (lf 31339772813337) (lf 1826911) (lf 14227767303)) (node (lf 4093911069) (lf 12819292319) (lf 1062978719843958954) (lf 15436513332)) (node (lf 127005875314855) (lf 12175256455500821782594) (lf 2023607) (lf 127005875314855))) (node (node (lf 1679505) (lf 3959873587) (lf 135254830006422) (lf 1105925)) (node (lf 30238650343447) (lf 279256166205636650) (lf 51682952740896) (lf 1376273)) (node (lf 4228112411) (lf 17248526513) (lf 1135039063399415980) (lf 119859250413626)) (node (lf 828759099802157192) (lf 7315628109) (lf 69826371108926) (lf 828759099802157192))) (node (node (lf 1433759) (lf 270246767524986916) (lf 122610379350219) (lf 1638405)) (node (lf 3246879172297385738248) (lf 68723570810909) (lf 7315677253) (lf 15704662122)) (node (lf 10805829785) (lf 15235342531) (lf 140203907735727) (lf 16107864148)) (node (lf 3020251173) (lf 7449731147) (lf 3162371) (lf 3020251173)))) (node (node (node (lf 873787397950718084) (lf 7449468971) (lf 1080978823360118928) (lf 3211543)) (node (lf 10134659219) (lf 279253416822489110) (lf 68725718556749) (lf 10200743943)) (node (lf 10404368998033204142098) (lf 1564735) (lf 61030076801067) (lf 14228455508)) (node (lf 99517413499043) (lf 8486430125394151096454) (lf 811091) (lf 99517413499043))) (node (node (lf 1368199) (lf 132503030849705) (lf 120960776315076) (lf 3162443)) (node (lf 99516339626131) (lf 12416639157) (lf 14967070927) (lf 1884167)) (node (lf 10537361557) (lf 140200551866551) (lf 68726792478797) (lf 139650057355316)) (node (lf 6715398561535624495238) (lf 129206375243971) (lf 8389361724) (lf 6715398561535624495238))) (node (node (lf 1679517) (lf 12282405043) (lf 5973385241) (lf 1089553)) (node (lf 100615582834835) (lf 103916399583387) (lf 811075) (lf 12214255633)) (node (lf 12819112095) (lf 1153025970829459632) (lf 1957999) (lf 138550948364346)) (node (lf 10994736874783114616866) (lf 15906480331) (lf 141304358756543) (lf 10994736874783114616866))) (node (node (lf 1187857) (lf 270246767524872212) (lf 122060556427418) (lf 14630469637)) (node (lf 84122774184073) (lf 12685107373) (lf 892965) (lf 17046839422)) (node (lf 2885984291) (lf 5704884293) (lf 140203773485263) (lf 128657491050586)) (node (lf 7315234853) (lf 14966989007) (lf 3227907) (lf 7315234853))))) (node (node (node (node (lf 548899) (lf 11879686309) (lf 14966972615) (lf 3244301)) (node (lf 1319057) (lf 103915996881045) (lf 6241869909) (lf 15704563818)) (node (lf 119307817394325) (lf 139100906021045) (lf 135805726941351) (lf 116558433779736)) (node (lf 15235063971) (lf 918844288368394372) (lf 9372026984762365821102) (lf 1966310))) (node (node (lf 565253) (lf 12819243183) (lf 6107586579) (lf 3277089)) (node (lf 801725406134829203) (lf 7010591510958326464662) (lf 139103053766861) (lf 12080701492)) (node (lf 120407194820755) (lf 69823216672799) (lf 131407546245347) (lf 16912810108)) (node (lf 1324083581831888902) (lf 936859236700815496) (lf 1859763) (lf 1324083581831888902))) (node (node (lf 7379382255801213173892) (lf 16174686377) (lf 16577667223) (lf 3211631)) (node (lf 117110136316053) (lf 101717107875993) (lf 17114587343) (lf 1966215)) (node (lf 12684861589) (lf 9371806279240076607646) (lf 132507057873101) (lf 15436529718)) (node (lf 92919941079177) (lf 1053955576194228418) (lf 1153060608667254972) (lf 92919941079177))) (node (node (lf 9961593105864873607174) (lf 12282388643) (lf 119311307448473) (lf 1376389)) (node (lf 10671546515) (lf 846779546229620890) (lf 15504007363) (lf 14227767313)) (node (lf 12819095703) (lf 1597507) (lf 140203907735787) (lf 15705112682)) (node (lf 102816082649251) (lf 15906480325) (lf 1153061708313116862) (lf 102816082649251)))) (node (node (node (lf 1597573) (lf 15906218149) (lf 1712209) (lf 3211535)) (node (lf 1543675923) (lf 846776247694688404) (lf 51133398294605) (lf 16912523388)) (node (lf 7969822190145161576596) (lf 12685058205) (lf 1108016365720846502) (lf 16107372568)) (node (lf 15235113123) (lf 127007083520195) (lf 132507192107217) (lf 138554169589866))) (node (node (lf 1613957) (lf 16040452267) (lf 414379549934633028) (lf 3244331)) (node (lf 29139004497941) (lf 9076653869361651826838) (lf 995415378645057692) (lf 12483354682)) (node (lf 981871590655615122) (lf 12819325087) (lf 1071986469458690250) (lf 13423247412)) (node (lf 127004935774371) (lf 1663051) (lf 17114783927) (lf 127004935774371))) (node (node (lf 9887797121271134814212) (lf 3959857203) (lf 122060287819926) (lf 3252619)) (node (lf 7822230218758660702340) (lf 12416524441) (lf 51683221241936) (lf 17046757502)) (node (lf 1302559) (lf 17248542897) (lf 139104396091597) (lf 139650191573046)) (node (lf 792726454291169416) (lf 5167996997) (lf 8523726942) (lf 792726454291169416))) (node (node (lf 1302663) (lf 6863008549520194945170) (lf 423388948615282762) (lf 12214902838)) (node (lf 1253401) (lf 68723570860077) (lf 1053968771877191842) (lf 1884177)) (node (lf 2214830105) (lf 13624713411) (lf 132507192058063) (lf 119860995244116)) (node (lf 837765199746654370) (lf 5436465227) (lf 17249067249) (lf 837765199746654370)))) (node (node (node (lf 1335443) (lf 4228259887) (lf 132505178595529) (lf 3326223)) (node (lf 1812127763) (lf 279253966913945622) (lf 6241820701) (lf 1187847)) (node (lf 1269787) (lf 139100905971885) (lf 9076870067985174806694) (lf 12215189558)) (node (lf 3557138469) (lf 13893165251) (lf 9445818464107209818288) (lf 139654889193596))) (node (node (lf 319495) (lf 8781505959783715651750) (lf 121510599237829) (lf 3211583)) (node (lf 83418980732527781374738436) (lf 3825655861) (lf 8523604059) (lf 14228185172)) (node (lf 4093878293) (lf 17114325175) (lf 1071985919098699946) (lf 128654940913716)) (node (lf 127005338427555) (lf 113813212455107) (lf 2072701) (lf 127005338427555))) (node (node (lf 1286277) (lf 3691405347) (lf 1777753) (lf 1089543)) (node (lf 10256524826167014998022) (lf 279256166205636634) (lf 50583441113120) (lf 1376401)) (node (lf 6375596055) (lf 17248526497) (lf 1080994218401956012) (lf 15436562490)) (node (lf 1400875) (lf 14027432139) (lf 141304358953199) (lf 1400875))) (node (node (lf 1695903) (lf 270246767524986900) (lf 122610379350171) (lf 1638533)) (node (lf 3246879176145877778440) (lf 11658617006051033448476) (lf 7315677221) (lf 1966097)) (node (lf 10805813401) (lf 1017924579749298371) (lf 140203773485287) (lf 138552693194836)) (node (lf 4094009387) (lf 7449862223) (lf 3187075) (lf 4094009387)))) (node (node (node (lf 1089541) (lf 7449468967) (lf 6107603027) (lf 3227927)) (node (lf 10403094675) (lf 105015777091751) (lf 68725718556701) (lf 10201653272)) (node (lf 102815008792731) (lf 69823216705591) (lf 495455339820105802) (lf 14631108698)) (node (lf 99517413531813) (lf 114912455614601) (lf 679987) (lf 99517413531813))) (node (node (lf 1630343) (lf 16174686383) (lf 120960776315028) (lf 3178833)) (node (lf 117108525670547) (lf 101717107974313) (lf 17114587355) (lf 1884295)) (node (lf 12684861595) (lf 140200551866543) (lf 68726792478765) (lf 102266795671606)) (node (lf 8486285992611741450374) (lf 129207314784459) (lf 141304224653533) (lf 8486285992611741450374))) (node (node (lf 1679533) (lf 12550840499) (lf 729113) (lf 1187973)) (node (lf 10268893331) (lf 105015911211163) (lf 811043) (lf 12215001142)) (node (lf 14966595743) (lf 1153025970829459616) (lf 69826438324303) (lf 139650460008506)) (node (lf 102816082665643) (lf 14027432133) (lf 140204310388959) (lf 102816082665643))) (node (node (lf 139273) (lf 103916265447603) (lf 999920078253801626) (lf 14630821978)) (node (lf 88520954929289) (lf 12685107357) (lf 7315431461) (lf 11275534360)) (node (lf 6644129827) (lf 11953868503918561476612) (lf 140203773485231) (lf 16107913306)) (node (lf 7315365933) (lf 16040730831) (lf 3350935) (lf 7315365933))))) (node (node (node (node (lf 9518817198302440767492) (lf 12685025453) (lf 16040714439) (lf 3260685)) (node (lf 1450129) (lf 846777897163571364) (lf 6241869901) (lf 1966085)) (node (lf 119309428007061) (lf 139100906021037) (lf 131407143297191) (lf 119856968712216)) (node (lf 11476983971) (lf 954875284410613892) (lf 9372026984762097385646) (lf 16913318012))) (node (node (lf 1122437) (lf 16040468655) (lf 12470404363979179180050) (lf 3211559)) (node (lf 1220629) (lf 9076653869361651925158) (lf 139103053766813) (lf 12214255623)) (node (lf 120409073901723) (lf 11732412989545260630046) (lf 131407546245323) (lf 17047027838)) (node (lf 1324087980348203014) (lf 972888033719779464) (lf 16510632114) (lf 1324087980348203014))) (node (node (lf 237585) (lf 8855234388183685070992) (lf 14966907031) (lf 3285391)) (node (lf 117110136348821) (lf 12416622761) (lf 17114587295) (lf 16912449543)) (node (lf 14832345237) (lf 12819341497) (lf 132507057873069) (lf 128655075131446)) (node (lf 97318121808009) (lf 1053962173398221003) (lf 139104060407996) (lf 97318121808009))) (node (node (lf 1302673) (lf 12282388627) (lf 119311240331416) (lf 12080021509)) (node (lf 12282159251) (lf 855786745484361882) (lf 15504007331) (lf 14228267092)) (node (lf 14966579351) (lf 5033730115) (lf 132507192090831) (lf 1966280)) (node (lf 129204361715875) (lf 15906611405) (lf 1148553160883421374) (lf 129204361715875)))) (node (node (node (lf 1204359) (lf 15906349229) (lf 1513254010252525584) (lf 3244303)) (node (lf 1812111379) (lf 846777897163456660) (lf 68725718605909) (lf 17046683653)) (node (lf 7969822186296669536392) (lf 16980091061) (lf 1071983720075411622) (lf 138548666662936)) (node (lf 8338730055520019054755) (lf 13893181639) (lf 1153054011731837136) (lf 139653681234026))) (node (node (lf 1105927) (lf 12819226791) (lf 414379549934632980) (lf 3309867)) (node (lf 46732801155093) (lf 9076653868811560468630) (lf 1135028616763637916) (lf 1638407)) (node (lf 981886983952629915) (lf 17114325179) (lf 1071986469458690218) (lf 116560312827956)) (node (lf 100617059377319) (lf 58829979623499) (lf 2023655) (lf 100617059377319))) (node (node (lf 1286289) (lf 3557187619) (lf 135254830153878) (lf 3187075)) (node (lf 1237015) (lf 1531963) (lf 51683221241888) (lf 10200743953)) (node (lf 4228128799) (lf 17248526521) (lf 139104396091565) (lf 13423296570)) (node (lf 828755251310133384) (lf 7315529805) (lf 8523726910) (lf 828755251310133384))) (node (node (lf 1433735) (lf 1482805) (lf 423388948615282714) (lf 12482723845)) (node (lf 18143619768341) (lf 68723570860061) (lf 893027) (lf 1884305)) (node (lf 10625473221738958618640) (lf 15235326147) (lf 132507192058031) (lf 15436775508)) (node (lf 1053937981860438178) (lf 6376005711) (lf 17249050865) (lf 1053937981860438178)))) (node (node (node (lf 1597587) (lf 3154468903) (lf 132505178579145) (lf 3227925)) (node (lf 5570224147) (lf 252231819058266134) (lf 8389369933) (lf 1105937)) (node (lf 50031738740763) (lf 139100905971869) (lf 1925227) (lf 12483625018)) (node (lf 95119098552483) (lf 15503777987) (lf 1153054011731607728) (lf 95119098552483))) (node (node (lf 1122439) (lf 11879702701) (lf 121510599237781) (lf 3277119)) (node (lf 99516071190675) (lf 3825655833) (lf 8523604047) (lf 14630469639)) (node (lf 6241361941) (lf 17114325167) (lf 1941613) (lf 16107601972)) (node (lf 127005875298467) (lf 120410416455883) (lf 8389492828) (lf 127005875298467))) (node (node (lf 1679493) (lf 3691405331) (lf 729173) (lf 1106053)) (node (lf 10256632915856606773254) (lf 270248416591036442) (lf 1859683) (lf 12080021521)) (node (lf 10805829787) (lf 17248493729) (lf 1135037413930401964) (lf 128655343566906)) (node (lf 58827831861283) (lf 13758980293) (lf 141304358887647) (lf 58827831861283))) (node (node (lf 1695919) (lf 252230719546621972) (lf 121510733373595) (lf 14227767301)) (node (lf 3246879176145877762056) (lf 11658900734477227884572) (lf 6644342821) (lf 1966225)) (node (lf 725166411895472272) (lf 1613893) (lf 131407411994831) (lf 139652204838996)) (node (lf 7315234859) (lf 14027448523) (lf 3195139) (lf 7315234859)))) (node (node (node (lf 73733) (lf 7449600047) (lf 5704933443) (lf 3277079)) (node (lf 10403111059) (lf 100617327796375) (lf 121510733455565) (lf 1376263)) (node (lf 120407194837147) (lf 69823216705583) (lf 495455339820105770) (lf 1884328)) (node (lf 774711505958748292) (lf 119311039013061) (lf 6577340466) (lf 774711505958748292))) (node (node (lf 1188959098322862084) (lf 11879686313) (lf 118761551593620) (lf 3211601)) (node (lf 117110136283283) (lf 101717107974297) (lf 14967070879) (lf 15704342535)) (node (lf 14832345243) (lf 140200551866527) (lf 8389501005) (lf 13423263798)) (node (lf 8486322024707295297670) (lf 120410416439491) (lf 140754468831452) (lf 8486322024707295297670))) (node (node (lf 918828892453732484) (lf 12148170915) (lf 14564368585) (lf 10200743941)) (node (lf 100615985504407) (lf 855787295844221098) (lf 7181459523) (lf 12483436602)) (node (lf 10671579287) (lf 1153025970829394080) (lf 69826438324271) (lf 14228717652)) (node (lf 102815948431523) (lf 14832771277) (lf 1153061708850118878) (lf 102815948431523))) (node (node (lf 270353) (lf 103915996995749) (lf 120960977551514) (lf 1884165)) (node (lf 119307817394327) (lf 16980091067) (lf 59380205125668) (lf 98966247473176)) (node (lf 3615787041520735256611) (lf 112713432342723) (lf 140203773452495) (lf 138553095848026)) (node (lf 11611234469) (lf 13893198023) (lf 3227913) (lf 11611234469))))))
set_option maxRecDepth 524288 in
private def p2438090 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x222e239888a916715ac2f688a0915717ac2f1410186361b740438085063a1b7c17f8359020222aa027c067009e028e051812a8fc7197434c87e2916316bc00b839701d6114a457c5751141224e32e8699072e1f1c449801a9117222c45048ad859a0d62455c0670d3203ac050809f05c122662d588988f4716bc3d1489f913e11cc37785af08960e4c37148a98112021c29b85390b26158c37947bd8b5e1ef2453c2610b4d229625a85cc914716ac22548a18b56177a307c60f00c91386270859e913f013c029889f095921f6044808710f9227e22f86e2913b0c742e8489b86360a5242ec85d0da922662f5883c912f16ac2f1489584ba169a446c01702520a12445c5ed0ded21ee24185b688eb1b5442786ee88e711cc43d888b0df21bec2598483010e02142e8831b10c20d7a239c87b00d6019c264847508e6223436e888b0df21bec2598483112a0d2c1a7806900a217342e885b70ab60c7429b86df05c20b8c2d282690a5a07ba44ac87b11161be437d84b30906021c04285d10b760c6c1748358911b21ec44586f90df612cc2418087010a01ac03385d10b760c6c17484c906b211d415d86d905d6223436f487b90f61bda449c2650b4d1f3e27587ce9123038c41b487b80a612f402784af10f62222445c4b311161bda447c80705c1223613182e091171bec2e6855b1113022404385970b7a164a443c0af04ed221607182c30221216622d88589107138c2964881802a005c276487f86e60dbc1d247c78d32197427287c690fb165c43dc56b0ddd21e62ad859284f709ec36884630dc52176043808305620adc42e4877836e145243ac1b70a211f9e242842e84f709ec43286f309b213fc1bb86ef10d21b8a13dc6f30a721be437b85ef04f50a161e2848084f709ec29b86f30a72170437c42838b561f9a13dc2e9014e219414186d9057209ea141c285050621ce043808303a61b52438c2ff0dbd219643286d490df14e42fa486d8a7216e2435c30f051921963778191010e020c0e681a30366074c37b87d70df61b7443280cf00a619742d786e308be0e4c4348453070e12cc1b785cd0ab6142a2fbc6510bed21a6044808310c521961588297049621923dac7b500c91f5e044808700a601442b587d70aae164a433c3350bc1219616386d88faf022404385e90fad218e1c983a48c031804026486185d216ea42fc2eb0b7521760e881b30db917d624985b68be717d42f9485b8a7216da42cc0af085d215e057827490ab173c2e883f50972192603285610c26190c324463b8c9e18ea429c36d07ae0e1a3fdc5ef10a21fb42a687fa90a3170c2e084ab1041028605080ea909f0b04426c1b303a11fb618987ec909715bc0da850c90930b0415347ef87321fba423c019072e142c288856f0375210e421854f0a9a1eec02f88458626170a421c5bf0b820c443dd484182b205941af47bb894e1eea41fc571082a165a41ec3350bc520ee187828890730e44285483788c211423e6c56f0f9920d61c984509027050c1f38812906709141ad47f9856a1fe2415c23f03a5209e0d481ce902f060414347ef8ada142a3f5c55b0b9919ce0d185148c6f068c14943f180ca0c9c30886470c6d03de06780f707e219ac15c85b30fd619bc40082c10cc50fc615c87f881ef03dc33580cf0cce16cc12d82bb0556205c33143ef87de0fc207bc7ef019e117433380f7104e1a2c18785c3090600940108673105520c61638802904f209c33b86738cfe1f7c339468f858e1fca07bc0f70d1617bc34340f781ee1a3c2f68686904f009401088268c2b097417c828681ef199c3f785c9003e008415b845d01ee05ac2da80cf0be218542e8831b063a19bc17c8663105f0b1c12283588c2b009401084b3099610cc33b844f08be19ca2fec0650bfa1852416c2eb05a920ae2198676905316942974827892610ca412c2ff0b85208e2a6859890431534409481f8b5a0cd43fa48018652200240ec1b30a19206e2bf85de90330e4c2854817836619fa117c22f00f1205625b84d307e30fc42e648138a9e017a408c2530525203e12e82e0901b008400f80f6901717441fa85ce8c431944310480984c60bfc170480786361742402c30f0b85200e12283609003098c15447ff89760f0424047fd896617323fdc4a90b7d1f6e01280210fb51fe60118021049609da3fbc4b50ba11fd612d82bb05511fa63f486668fe709141b147f1848a07423f7c5af0cfd1fb6188805e8fd709343f4c023004209da3f3c4bd08a51f9624485ba8fc7099c132801a8c53193431447e18492167a3efc3930fb11f761c985108fb7107421847d988be11423ebc56b0b2d1f5618783628fa7093417582728fa310742cf47c587b21f123e4c4070f911f3e0f585348f9b15b403c47cb8ac614d228ec4d90a7214723e4c23300f11f1e273801a8f8b0f6c2df47c38ae217a42ef47c1825211ea3dfc3e70a591ef627185a68f5f001c0ca87ae8f77129402f47b984d209ac00d47b78a5e14d410783db00bd1ed630685f9809a17e430145f38be6001a3d9c4e9078614ca3d8c0070f5f01342f9864f0c011eb62a5854900bd1eae1e087a9898211e23d3c25d05f20b823ccc5a50b461e623d2c31d0b9d1e8e1c9844a8f43001c03285f70ca218323cfc60d00c91e7616281108f37038c2284799836614423cbc0c5087d) (ReplayFast.packedGroup 6 0x184632686168bff19342ff46078c9e18aa213c641084d019630980648c0b1844032404d8c0a01322fdc6070099001e2fd800691a713643e848478026211a409c085102522c600988b0908717bc42148b784ca22da460c5b1118122ee2d888ba91270b0c449484b89ce212a06ac03301a91f2e27187ca82df01fc0b740b5804202d206bc03301ad069601a81a4834f00d40d3437d804a0df2207c081081d00fe00f803e8167008405948d183fe238a445c0891115028601c80a08fbf16bc3ef439b807a0e6a20cc0890831106e044841a819300a406440cb8052032a123c087048d010e01b8042808b00dc0224177810a05da3e4c03d0f9103ae01c80ea837700ec0dd41bf807606fa0dec03b03790e1e0168386870b00b41c24389805a0e220d0c02b0341067e015819e918b021446247e387ae1f8a429c02d10a5230613188ba819b03342d7876e8f9b0104088411d878211e2066c0cd0d6a1b9c195832d00f219e408e876f0ee609143e68597082a0fe41fd85130a1606b4272801b08a6112c06e8466917b0e6428a48198a8617023f7c17506c51ee620483fb0b2d19462c883fd0b31047606687730ede1b9c35a832d06920d3419580790fde033437386b5065a1f3433c85a509c6139c272801b0ebe033419787770d6a1b9c195832d00f20c6c20a859311f20b9409487f70ed903363af8651023a03344698772823b194408e876f019a0d7c3b986b50dce1f34420815d0b5e0d5e1c98452819b033408e876f05d20bfc3ba87730ac62352066c76f023a033446087410ee617b42f785630eee1dd43b887b90b9e173419184b706ad1ee637386b50ede04743e6824506b205cc0ac88d882270104089411d823a1d7a1cec5af0fdd0476328839d05f61b9c33c82fd00be047446e460d8b5e20621cec651023a1ad4373867906b60b343b7860d11a10476328875f023a0d3c1aa88bd0ee5047646f87770ede1dcc2f7877511821d0406686b50dce19e408e85cf0b9a0c8c25b83570b5e1dc427187b8823b183416f82e106b20e7408e8139036206b42c9854711f11ee628681b10f7123d62d785a691bf17b43b940cd819a19461228772819b03342ad865105fa1b9c33c82fb00be23764748772919b16a42f046518ebe19e435a855b019a0d6c166876f0c1a1b9c468460d8b4a168c46e40cd8ee60914066834f06aa1d7c2ad88bc8c0723dc2ae80650c1a194430188f50a7a14ec02640cd8ebe1dcc2f787750bda1ddc122855b11821d0435a86e70cf203343b8855f0aba1dbc1ab811d0b260e7447081b111f20b7c2d285a30f710e760e88041119a16942d1850c823b091420a811c86af1b9433b86b3058e1cbc47880650c1a1944301853911e904761ac811d0b4a0b844668157008201e40d881d0823b04740d8850f073a074208ec7b900f2168c47d40cd8ee617bc3ba82450ab61ad437386790ede047429b854711be0b3416383570b6e120c244876d02420b840a5826b0199237e271835902ea04e446682e30b4607a43dc411d89c6164c10a8417082a078c0f4805f00f21ee408e88de8f73143428588e107220e343dc48fb82ae0b82078c0a901e1204e2e088130b85151e2a2854700bd182e305806491f3080c0f748f789320bcc2dd48f58b7216dc17982f1092e0132479c21f043a0a4a478c32511df12e42e840ad815a0bcc13a48ed85e616ec09b82748f7301e43dc88ed05c1182602686430c1123b6091801a91d712243b648e98b220f842cb48d38dce19e446945f78bee001a468c8d106bd20a62d585e0842b20a416f4213842a084c14948e785d2029c13a48e585fe1702471c183034123860c4818705bd237e2d182e091bb1ee41c6850a91b715d42f348d987260d6446685af0b4a14443f784530362057403c48d788a6156c3fe48d590da1dc2469c2e905fe0bf417d877500be105c2dc85370b31234646282e0919f07ac16f48cd85c223141ac48cb8966112a464c38b0895231e25e85e6918316cc46048c582ae04e40bb48c3872a112a460c2c104c60a9c0d9876e917f12242db48bd8dce19e41b083590bde0ba417e82fb0eea16e402f8537082e164a2a9c2e705be04f43db45518aa201742a948bb83660a9a45cc253063a0b5245bc1b7055d1f1602d80590aa90ab623d8479041e04f43e2805e854b0ab42d182a4903b16c440e48b5893216ec09984ce90eb139c2d88874915312ac254805e913f0a2c14381450195224e19980df0551222e1f08418845f00ec1174889805200b421f487d849a092c39e485582ca114a305c64f0c151f8e1b683c48fab00a40a288208f4700a401684408d2b0cbc2f34473849a09ca14fc33b055d04062ba85de809f013c080429988be1e8a080c6f90dde1bdc24188a90b6d01ee05f8288809f013c2d786ee809f227c43e86fb0dee11cc0438085053e1b74027844b08a6033c08086ef00f60ac415a86d90bde1f5203dc69500f601ac02985cf05320a542ad821d0346094c42a85150dbe145c44687c6809f1bdc02786ee8b2b17bc2ca404f913e11cc03480510cba1a640358053072e22242d387b9009e12041e285430ac614bc0c581ec853f1bdc239829f08a61bbc1cb87e30b4e22262808888853f039c14f88930ddd0a7e07386ef0f8e144414f85a690fb1bdc44585e910f9222e37c86f70906222c2b2885b0de5)) (q (ReplayFast.packedGroup 6 0x23e21bec3cd06f91ebe0c987ae9263138c49848eb85e223aa4b2c4dd049e167a4b1c5ab098a15fc2f3496182be03aa4afc041074d23f62d288fc92bb0e0c302495b8022004c01c49598ac614324abc41d08dd2556053843c83e705ec0f981da92a716bc22542ef89320bbc2dd453d8a7a16e2497c4e30c19023622b8253052a184c210808d012a24bc217466b8cd61c4a4a8c36d07ae0e1235cc47b129a1102335c0a90e4d17fe2ff804c8c0b117c21d417d894210f207bc17d01ed045e4a2859e81af181423c40a9822e02a44a4871a815302a408b80d70572245c158885f0ba20c6c37e866509061462054c1170d72252438d869f0cc61b4c23480a90ba2202c25c88f70cd5253e13385a6912316cc448462584ca13ac2d3460582c611fa0b7c16f0c0a18924a6c13b013a0322497c2d905aa07d410d892f0f3d045e08b87250bde1c8a4a5c2ed0b7207dc169492384a6248a08bc1170e250c7e2e8831f064216ec2db84cd126e0bb41e787b4927b0bb4475c5410b7120de1ea84188db31b6400780130022194a265c49311d5045e26581170d731ae438e480d81c616cc15446b98912217a265c7271296045c265871b0d72035c2e847f98022191a06bc9170572035c37e46b98ba212dc25c88f70d3e198c369866b85d6217c2dc8497049a11cc16985cf03f624f230fc7f90cd5134e26980b48997252c08b871b08d202a415882b9063a0c7c190831b0e361c5437e80d705d616e426585cc8a33118428c44cb8a6e1c5437e869f0cca198c36a86d30ab6180c265872081af12cc49540a9863a1c5434f86630da60c7c190831b049a0bac30f845d10be23dc2dc847304ea125c0fd80a901ae17ec30085cd0c46181c301811b05ae064c0ed461f8cca0b3c37e82c30e3216cc07188370d720aa228cc5b301c60aa441b82a504ca099c21d836b0075132e49585b301c612fc25d82a9054a1694132852f0452247207bc51903b503c6010801f01ee03ca06bc31f063a0c8412684b7099618143cf880d0c46187c2fc81f705ae046c06b80f0925716cc495400580060014213451b8a36076a4a5c1171293124c42f4937896e24da4a3c4d90e6917de26e84db0bed045e08b8724928b107c21085f681af025406b4943830e07b208bc425022d25062d880e3106b118c41a493f836e0e6448e46b984ca099c1c586b8927b086c3da493b885e10cc26f837b0c0124e6305879f0c0224bc1bd84328c270a54479861301a924a62d98928926f0fbc266493589d6078429744258cca1092499c15d06bd2476009800f0075246e1cb8514884b1b544218722855b170c15685be87db246c25284a71239069e20087e2822f069c212873b0e5e199c35186d70e62115c242841d096a11bc2e88117063e0b441f649318ac6142a212c727034e1092497c495092217e2314c485083a216226fc41f084217ca212c24d0e361c7425a85d1063e0c8422b841d0d3e198c36983ec834f069c39c86d90cd21fec39b41d7884a001a0d3c1a70e4a1b54332891f0e41069e393871d096a1a7c33186d312620a44452892f0abe18a40d384d9049a167c26f8425000e064c0eb817e9263227438a492f896a22942af855d0c1e0c842e8479b8b661e6a496c6ed0d761ed2495c4611253038c22744df89be108c2cf416b82d60d7a493c2990fbe183420481670991249620684cc92470c7414a492187f21062308c321063e1ed2269c61100990206040807f09a5247e48d84ab095224763d687ed0b811bae3758013001e0044320491b8b7e170c18987ac8c27184c30741bd84ca06f248cc16f0bf618923d0c37b08590fb6242859f085e11bc23684db09ba133404783ed0f41245e38982b50e29245621f836b08a1244e26284c7002524461fd840507510dce471837308a1243e0f58552873f0e7c2c9490d818e0c34144490b8e2a0adc37e490986da11fa483c5390e8d24160b1812c920701ac03384c8836b06d428a490183d6151c29748ff8a8e14b247ec5350d4a07b247dc40508020dd2471c03d0072114246fc757113a1d1a46ec5390f1d236644e874891ab14e43c548d1805600a414548b789d6211e12f85a6901313a42d3470388ba1c0a366c4e50a151b2612f85a7030a0a1a362c289051e097c0cf46c181ce0aa235ec4890c811ae6136803900760a9235ac02b00520a3a358c03d00761452354c28b0512082c0cf46a58a5a080c29a46a189ca211a00dc68900351a7633c86a88d3319b4352468d8d1a1a8234bc6910d391a1634286988cfb19d434b46538cd2194a327c6610c9d1936340864c8c8f199432346438ce2190a320c67d0c811ab62d888b68cbb0ca440440798cba01e2315c65d0c55187632d861c806f009c01b402f8caa00ba30bc01d0c2d195e01588d08087009c0214045804e011201fc07d006200fa03cc65700f1004e00980788023004403c400f801e01e200dc6c500351aa635a801a8d4b1aa400d46a18d92006a34ec6cd00351a66360801a8d2f1ac400d46538d4a006a327c69d0035193635e801a8c8f1a8400d46438d5a006a320c6b9003518ae34c801a8c3b1a5c00d406f80de006a036c06d003500f601e801a807700ec00d4037806e006a017c02f0035185e329801a80e301c400d40398072006a032c64300c9181632386048bf7191c2fd40078c9a001a309c64d0c39) (ReplayFast.packedGroup 6 0x2448e482980122402410c009121d01be004806e9027002447f406d801201b201cc009007101c600480708077002401d48018012238a01ec00900791ac600486b086e700241b947fb8012204a3f6c0091151154e00485528a8f00242a347e18012227a3ddc00910a11ede00488208f5f00243fd47ad80121fb235ec00910851ad600487ba80bf002402f469180121eda344c0090f5919f60a4813f05c519e61f283848ceb119406446718036002431587fa8cdb156c3d2466983fe07b2332c3e70aa9195600d830f0bde1954330c54f0b8119562f7830f0b86002432a82c70c56210c32085ef061e22a434e841d0b82191c4108685028e067c26c87e10519196e0a181768cab18ac2f7830f0caa091412185c10012208436281470b85195600485ef061e204c1b1465389c616a428a46478a86006a318c463021d17de12e834486f716bc28a437986f60de43d745dd8942171c47384408bab138c2b1850e885f0b0419488c0822f064c1278276803b0b04152400d89c615e433e400b89c613f2004c117003a003400580090ce90e6e1cd8452884303a41574117822e003400580090c8d045e006800b0012045a1a7c5ad10790c962b3852c84af11e4204852c82a315ec26085e6829f053c0a885d084430b0c10bc0e31001084e19d85e682f3095c210859e82d7124c2dd4155891e16ea02bc41d091e10ba015c33d05bd00a6230843e804f07a419e82e6803b009c02b80290056007433482f905190076006800b0012007432340ad8aba182a02ac5ef0b8100b6192829502aa174200ec02d0cca0072025c32501a60a5200ec02d00aa1a44336804b003a11741a78660803b0ad4125865b0caa00742dd85b711ee23c449b82f10a7e2222025c00d0016002400d402d8cda0ad41258027059e0154348800d0016002434682ff042e193c34485ef048a00b433c845b015e170c2418857085e09dc478893703f205e4318863d05ee012c099840f09a900b6006800b001200b42e186410906117425a85d1099e0c6c0b5402d805a00a40564115896a1744237831b022a0b820bcc65b0caa007426f860b02f205ec191821311e6088210bc00d00160024166811792f6006a046c5ef1065009e33680550ce2085c08b86610d22003400580090d1a21ac32982b5011a009a1a7c2cd12f5023618e865b0caa007419085cf10160232013c00b001200344358653056a1a4418e82530052009c34e80a9059a0a540678461021d045e006800b00121a3408b834f0d39045e004800b001a1a34435800d001600243298691015e0adc18e82530cb6195400e8277113a173c4058295052605e40aa88f301a21e7c2fb8116869f1a440168029001a002c004897f1139085e338800d0016002410b86b50ca5085e02a86910ce219b418e825300ae196c32a8029003a00ac145828d05620ba42dd82ef12960b4c478880b0526125c30082170c1501562ea897100a901e6145834705190156004800b001a177434685d500ae015403c834f0ca61ad43218829120a1af443082e0905312f42ea407980f220a22eec0790baa17ac2d589728bab01e433688a10016002400685d50ca623442ee85ab0bcd1776006800b0012092c013802b06360d2c1a682930346072432345d580ae00a4015828b051a0d3c1a385e485eb17ec31982f4869f015c014802b05160d3c1464079801a002c0048079067216ac26385e30bda006a276c45308be0e6a03cc079066e1604006857d001613b402b85a70baa177444b48ef85fe0b7a435c057005200ac43548d180ae0ac415a88d10cd101e603c800d001600242b8801a844f089c1234321864223ba4bec2b910ad25b6231844e927712dc2e64235836208e411a46b58cca217a2e5c2eb0b7116364b6847a84db06bc19882a480af0034005800900360034005800900ae09b42f7868c84db1634332826d0d22092432d8655003a16ec2db82e903fa14fc49b85cb097224ec33882eb05de19a42fc86110f3e096c35a85cf0cda0ac4479493b84da1a44332858d0b6e16ec0fe853f0b9612e449b800d00160024124865b0caa007412e82630ca619b415a88f7111317e43cf87a3864623cc2e745cb926e17342e8865b0caa00742e5821f116a2224267467d83d214ba332c00d0016002424184930f461a72136c5ed00ad02b6250844080af16344be82b1001a002c00482490cb6195400e80570f4619e4136868d0cca0b1c16686530c9e23ac05780ad04ee19f40c9849b12751a0627985b68cfb0ac432d8655001a002c00e8009058e0b34329864f11d602bc30082770326137c2cf84f789ee10c233ac2c10c8d1636016802908aa10fc22b867880af015402b867504da12c227ec5630c1913ce2cf84f3085909f613b84fd086509b6006800b001225f415886750cf209242c685c105d209f41368653058626022c6c00d001600242d2802d004e19f4340860d072616341d24889829e1ed233ac88908be19d24bdc027005625ea4bec027005625f24c1c1650215260642b864e92ff110425084b50c8125f6332897b848a074a4bcc57312ef0cdc2f0497589b613742f949738bc225c626384c5066e01e23d8c37b06f21ec24b7c57711f925b6200847e84db002c004830f05fe09b24b5c05b00b2155a4b4c315062e017a4b3c13f05c923e6170820105cd0f3640782e50456))) (q (q (ReplayFast.packedGroup 6 0x15fc45e49c584b60af44d649c3837220f422949c1861a05da4dfc147019526f627384e500711f863f080cb00b2067a4ddc50d03721b7a4dcc205048d26de2bf858110a1244e4898452936b0e3c22649b388ae1f9a056c55f015926c619c85e0935f030414449ad836616c415549ab861a0c2c02f49a988f611e409083bd00bd269e35286ee8ccb20141068664934b170c2df854d0011079e0f3801093470c6c3fb49878b02178217ec2fd05f6017a184c309060e017a324c5cf10161922482c2dd130d013e02789048847013c2114201809e080247ec04f11f9002602780089087013c42142ad809e0ab21f6c04f07d920f6027883c9053013c4144821809e2082409c04f102500460278010801f013c0074013809e004a489c04f12251fb602787ec8aa7013c2a94547809e151a3eac04f0fa91eee02787ba8f6f013c3db47af809e1eba3d6c04f0f591af602786bc8d6b013c35a4043809e010a022c04f00891f2602787c880bf013c02f4691809e1a42344c04f0d1126860fe82f4933f15b44cec3910a1d266e02786dd001e004c008803d0a1d266602784a3093e017a4cbc5e10df20aba4cac3e507ce1102181c04f0605264e107820d051d1b1606082c90d892646225845308c603aa3fcc04f00261fe2408c04f0b620aac28888110a19263e2018481050611e44c6c13f10e5262e04d80ea931308c40dd41ed8a6614b411681ec930f08ac0f649858b02179a439c15f10e525ee0b4897a93030e3c225497f856e1ca24bdc16108f525a62b885de81cb0394036483787ee20da14dc31d04a60a6a424c1af109125860d681ce87e717442e6846d043e0fcc324494b8e56094c394494387b20f1249fc48108f204fc095492d80b212c2439c09f02552146027800f10a1219642e848108f204fc1ef84b090bb0fdc1ea841a906b08cc2c1468d809e0044009800f0d1920ce1d383a907ba0e1a408c1650f911f5e02081d28df701040e846f984621b7237bc0e9089d1b7602786dc8a27013c26389130022003c444803b00720aba149c253052502a613780a886e716841b9437d84ce0df2287c5130a1d0de6011837881531724054416f80fe05ba379c67f12591a862d786a08d8315bc46046538b5e20d20dac4e703690df62d986c086cf15d4329426d858209b20fbc36706f903de0fb80f68ddf08a44a14669830619a2373c09f12c11b8e1d383f9075519360278011001e004c32646df90721ac6027800f00260044358422f809e08ba36ec01110651b5615d8335054d1b4618e88108c570c3c02a45f7896a1224266450584b616cc07182bf055511d62d980e3058606f2064c015019109ee16382868113060c0cf4087860a171a042c0e3103d020e0f5852e809f013c37d86ef0dc61bdc2d487d7072624c2035c1ab054d01a62b285ed065e1782028c30f00a1019e00c838680a7092c14b40518bd6170a027c087010601a4033805100d6013c36c8053010a1b5437786e30dba1b4442e824b011209cc44382e90dce09ec14a829706360c740d186df039a068432b826905bd09ee06787de81131bdc37186ef04f60224041860d0726158c43283a8810b013c02886d5059a18ac4394053810e020c23a404f809e1be42e4827b0112021c042808300a2014c49f86f30aae21b417486d50dde1bdc16381d1105e164c28285f70b4d24fe37b827b0dde13f437149038a6e164a2fbc06900ce096c2fb404f809e0d1c37b4871802e0322315c62b0341218e244885a8f8f06040cf462b810e020c0e9818103a117760e981d103020682294c5430b7d127624e85ba837b0aa40de82a48a4b0b0445d4501878611e2276c3ad08f109ee37184ed00a609ec4a5808901060eaa276c4ed0da21bbc28085a1106a1b8a280c6ef01ba1f1a276c6ef00a609ec4a58089010603b44318466868f17bc402427b868e014c13d893f0112020c1d483930ddd0d1e029896904f714a428086f9009e110421d827b09d613a431580b90da201ac0348067017e1b6415c809b0b4213b448185eb0b7e170c29283470bc114a628086f9009e110421d827b09d613a431580b90da201ac0348067017e1b6415c809d08fe14a42ee85c7049a21c24bbc0e7055d25ce20e85b709f210b24b8c53f0b6d13b627484e30b4213b24b4c45f127d21a607384528a03014c28086ef0dc6117c4a588688a031b8c37b89690b6a014402985570112021c041859307521404377496989c61bba31fc63f081d256e24785b692970dbc1c3493f86de0e1233cc36f0cf1144e2d08512923f16c42d3491d818a10f2487c2450b21241618986889203097416f48ff802e032a47ec25d050e0c0e180830300bd0b9e134826b0d3108062d182e105ce0524100805e91cf08cc1a280750b09238e25f812508f5108e1f3814900bd075e21181d691a316bc1c987df0c1a144c36680dd09ce00ea12cc2590b3d23060d8850c91530ce42f1489f8bd616044bb48898dba004400780130d3121ae2f782450b31218613084e30b46097c358825d11fa0dc42854673818a0a22149c31d0f4a0a4c2ad86728c9f1b440088013001e193a1a3c2e90636021c04182ff068e0cd436f86dd10fa11cc14981910346072436a485789c615d43064009801225a2428c00912b5210e004891e855b00241564519801214621f6c00907d920f6004893e9067) (ReplayFast.packedGroup 6 0x277241ec5a913091f762d787dc837306e441e482989d620a2188c5ef0621055e2f6815693db0aec4f6489f8b52227a211c20f08451f5e16687d6952b023c0ed4a9387b61552116c5990ca2106209dc1d3039e08e40df40cb845a19a4299409d813a04ec0654a9187ce1562547c06d00e201bc1424a67807a01c453349ef802227ba50aca150ea120d62d588a10bc6263c41a498d88f226342404a8d88060f121a0c5ad0682179a1dfc075002e0efc095848087db17ac1f64a8b87b211ea4c7c407131d2a26496847a8d4b0f043524a878b5a0cd42f3411182b605940884a85858e06641474a09858e2822541c2c705111efe1de87be950308fc1ac49818b5626020abc573066e179209cc1570272283a53fc3d909010c962a38324918f16ac4634a7d88821aa4145819b133129ee51c878c842716b41094285941e004c14245e18682178253cc33d104201ba53bc47b13ce110212bc4e90786095a53ac5a305110b2e2d180c1059529ce25e88a089870ce426185e494e3037401c4a6f88ae1c12536c465087529ae231811294d31a242e34a6788360e8a4b0c19d00bd200622e870e8fab118c01486ad07022002356c0290faa1ab433948c98b46232440049338942181248ec5ef0b8a0d8c0ba87b68fab119448e47bb84d20b92294c169126508ae11582e0893b077416f413d89421eec29485bf0f6e1f5409e89608623153c18885c483930b1c0ce81c886fb16cc160806b80d60df416a406b84ca01aa10bc5b3042d09ee49e849c83c301740ce825d04f5065e0cb81e1042126a627483c30d4925c60908480904313ac134882090b726644d442218b6608823fcc08108ba1b3a31ec00f0ff112761778610881f18f420742f385e6127228ec49712e102260ff808889db216c276851c94cb0e2c01e4a6393aa0aa2530c0bf088129761588a5d1215297e3ac87a50e911e5e232879681b7036c01c4a5d81820a3a52dc72d056a1cfa169c2eb049a0b4a52cc66b0e55295e17d820305bd2956249875e93f721444fd4a5194a21ea24b4c4c112d1294e19782de948b049c00843b988f611e409083b900bd13b624184ec8ceb110433a843a90d30b2443442e784c60b9a1cdc01310a20e6a192c3c1064914f61958a4485e30bc429e4a51877e01c2527c3bf002524b602e892c949b115c3af480f901e0b9411581ee9497092c44349f9807a27e2171c2fd05c529262498740948f0b7c111835a948b08f41af49878b52261a12bc0d704ae08b400948cf84d2233a521c03d0072114a520c24b12f928fe23c847b07ae048402f4a3d880a102428a49f580de01c403689f4946328c43b94a3b84ba0be43394a3989261dc20c7c18f002128de296822d0b0d28d60dc82a68b1b252c2c687e3146701d44f34a3189261e42517c4930f0d28b606f885084f726ac13d48d991b21d6204fc09f007128ae3ad84930ea1095e1e0825685ab00e401d801c840f081c18c421982a6046a0edc2d705aa08640ed4a298aca1792513c35b06be0b344624a258fc6285c26085e49447026c01c422d8a5a08b42994a21856a0ae43804a1f8eaa22743a24a1d824a01b246dc5a911b5286e2f38a1708f128660ce8286942f100c3f14935823e049449a805e929711e4509847e926b24d4036487d90fa252a50ac31d0e81284e0b189e6942316cc2284a0f801e04aa506c1e30a6528060b48a0093fb09744fe4a0b94161d62400c5a304be09844004a0b90be1cda502c14702920a324f9c07514090af615e89f280f3098403c49f184b627c2504c9ab0511281e4f585b70f21281603b8344940711344398480940301d40b087e3090127fe09f8161025527f6181828c93f700f414149f98072113208ec11d001d27de3e0836d08f127d62c286b08cbf03c432f436d8fc60db403849f384b60a2a4f8c2bb0d510b2e165828893df003c00d49ed84b620ea4f3c09d13cd27ae46a8790831f07940c749e9867a0cfc00849e7827604aa416c24d105906262d485150312169a339c2c90ce52796249842c938f0a1c14682cb0195206e2d4881a936f16bc22849978ffa11e24bbc05b00ba0c6234bc0110d2d198618a86608b1b16343f1847e92c3163423f87e30881244e1bf83a507aa0dd2434c05f135626ba433c19912c11ab61f189aa8bb7169414545d984c2097c4ef45d788c224722c0c19d051d144e06e84528053031401444218726143a0dac5d9098e13142c085db0bae06d428985a50d6106d626384c50d5a06e40da85a504ca277c28a41b583720abc210844703691ab6133800f037225da2c0c5d9098a131c2c080e704ce003c1a089968b03219c2ec84c5098e16043fc45d98d5a17641a746ad802a21a4356834106862722356c86904ce179c28389768bb317642f389b70d5a277c22945d986820d0c2ec89c71392266c03884e512260a8428a42a581c60b0c152498188be26024f1c38d0f31244e0098395122526762bf899c93c3037c15249df872e00f24dbc0e9136d108621082af12ee26dc4de891b007110861a1842093bb03a419982ae93a70e64199833113a5276e16089ac93b31f7c4ebc0e713791a5e00780130d2d2756199822f04b60aec19888510555274e00889c893a315e42bb8850939f15b42b78850939b15ac2f685e49397096c15e88ba93930e5c1cc800f0079271e0db84e70022)) (q (ReplayFast.packedGroup 6 0xab2015c02b07721ad208ec5730bd21792084c35b06c20bf44d5820f02820c62083c5ad0bc1006e00d81070aca047425189990a8e17b4084411d820e12f400d8565023e0db43d5811d002214044fd412b90fa0a543a5872910be1cf2084c2430b2103d607a86ce820f006c09e829f097a041c0ab85ed02560e041c181091356127423c848109462664121883f087204e44ff835e840f196c1af412b840e0a7c08384c3093e128c25e801b060216b4095857307fd04ae12d85ad093e128c00d829f0682179c1a182850256220405f899d078a0a7453e412b89460efc20a8797093e266449f812b151e0c0c1d6819b074a10dc15e804286030a7c08387970601081e14f81070f2e130c4cc84bd040e006a261c29f097a11e449a8604820f12f414f801b027a041c1c181570bda042424e84790902128c4cc8243107e283c5008896893b17b450b87e3082a20fc2c782430aad042600d85ed053e0e0c17e832f139a289423c84811332090c513871e820f12f400d836d021217b424e8571020e128c24f82850672225a083c01b08f6041c0b08a76893b006c2f6829f098629dc2518999093e090c41f828488731ac414243ff8ae20a1422f86f6878b06cc4ce4301897a0c020eac303090104261b684bd053e006c2f6832f078a17942f185710b460754251899904860bec290835f13d20d6c0098ab902ee00f408483a6840f081c18043c580360a7c33a888d025212041d6c41515450db600d84bd02ad0c0614f85ab08be28d211dc46512bd08462b5850e83130b14020823a803712f400d878482fb08fc0e6401b803616a410888db09c61eac4bd87c8824b15f42d580a3866e179a03cca2112fe1bfa00dc301097a006c0be87850b5201e4543825b142e169c23c84a3075901e614f8383107a16a421c8381078a128c21a80a310ba11dc50b87e303120c0c2f3899d06da0ea403c81c50375028e2d484810146049455f884700d9028e240829f127e283c0518015133a28240dd43c58b5211e450d8a170fc6177c52889ab0696098414443ad950e16b441e857f09ca140c4a1898d055e058450743018c0a120c34a8a0685af13b43c5417d82fa006c16b417d853e0c0400d843908be05f2181c3ff06e2250a0c4c019078a2a341ff818886030c04250887886030a7c25e81d483bf0b343e641d594da1ae200dc1d5097a006c0ef8435075a1e120efc29f07060c0c12e89f703be28fa00dc1d50c0a266424f8301003604a44fe430184ba0c040efc1df14a5006e0ea825d0c0a266418083b90a4212f414f89810026006a1dcc33d093900ae1dc802a8c0b181414f469592660a7a33ac45f053d148619f812711f10eb614f85a915661a5450b857f0902291452e41d58f0a19d425089eb090616dc25e8675094216a434a857f0ab62acc4f5849f0f1a1a3419f812709020b8c1d681d50a4119d625e8479053e1f0423d81210cea24d64c087e290f3120c503439b89b21e3219dc38d06e90b5e4f587910e6e172c3ac411f8a0211e423d83bd023e151c49a421984320b5a14fc4bd14e616ac3c281570bda178c4b483390735081e19d8206848309040ce81d28427103443c4207852216b4131821311f215cc2b88127053d041e2f6813d08f617942b8813914ee110421d811f129a041c10349e984d200440f289e905bd081e1ae820706c129ce3b3856b0bda29ca358c125128508462ba85a911b6138c4cc86a5107a0ce435841c3847e0d640e18210957f1394273806c907b0cdc41e49878bda261a09ec5e9027927f605f89fc957b09a43384a518b522a942738a50915b05cc4564a5d911a29741c08037007a2a5a52ec43b093e297420d838d074126364c683c51286016c4394abb8362143a4fec25d13fa0c040ff82e49573003c00980368cf3254433c85348983130440d4987866e261a460c57911812ade5528371154d1f863f086a8956b15e429a4ab3867a20f2425c84b00212ac620284090a152236094888d0f8129fe20183ff10ed223653f888c8f932a9c11787c90a192abe1198584807700ec01e8510955b004c0088a42955713942738a42949f01dc03a8a4f08f12aa6288850b04621612553c5110df2142a552c40307fe142a203c50d080e1442551c3ff07410806100847a87731f040f281dd077201ba3dac04503a51bc602d80590ab11a0e34186bf0de21ed2550c7390e96092c39c874b0e1e0ace1598886847708ec0d781d0845708ac1724a9f894e1eda54ec5390e692a6e0748850953316ec2dc853914f52a4611d81d0946b112c2278a35071e2a4254bc3a9074e0f7420d4a918dce250e240894308f529e61d3836f106528d6225844f06e21b9c240497187ca0e22173c30300be0484407429f8dba004c428888905ce0a7a4a7c49502db05b426748819102253a013c97104d604a401349718afa07a451a84e9078614d23d4c4c102a20f042bd87a9090224b454882dd0a610c961e089710649299e3bb879511ba17d2445c59711161642411c00f0026004434e4603882e208a2afc55f0c0506d62d781b48d8b0c3436248778b6221da18fc081063d297601b8a66948f0cac523480f84ba203a0c4c4e70311270e2d989c28d8b016436243cd84ba0f322c6ca5d122d10e621c858c831f09a40c74a358afa29e20e4c23f039127762d88a3490ef139c43b49858b66) (ReplayFast.packedGroup 6 0x164c1ea852c84e70e5c1ba421f8b6206cc10142118ade15b4007406989c615b42f685a9115e01a42008a3d134e1f2a101c4e312b1080655d800e80330dbc00c805d07ca07b209ac1930006045c139813509a5073607087de834300cc01a80530d4d05f62e6821f0ba1041e1668802810f097418282e5101e016402e8203095a021a01ec911152d00de18a85c0805f126c015c53b0b6d004e3fa866a801f003c31e401189b2070a007c00f0026004401582c7072100ae0098011001e1b6401582b505aa1a62015c6d904221a5c0098011001e187430b802f06ee190416a88890496068402583510c8600dc17d82ff05fa0ba434683c904e629042dc88f70d3a14dc0fd8601007a00ac2af85cf0b9a0c8c25b860a807b26641de885b08fe12cc16d85cd0ab614c201bc013001e0044108869706ee0b5444483510c86190401e86dd06e600dc015817d0baa041a0bec2110d2e173c10886970b9a0c6c10880130022003c259829f0b46080416f858703c6091442d81cd0d3900de1b98013001e0044108869705aa22241a88643006e1b7428b85cf0b9a0c6c259829f0b460b7c0f781ff02f90d461b987a485ab084434b80130022003c16a831b06a106860088013001e193c16680370dba06821c8c0370dba1fc4083437784220ddc34b416f926e05bc2674377896a17341b9c55b13361932108c0110026003c01e86dd020e084432641df88c6077a0e6c0130022003c01b86dd03a2073415882c705820b340c886d91112292c327436d8bde2062100c01b0d2e168c2d0831b0aa6078c100805f077a1efc4cb420180361a5c18d805b02421ff410043518026004400785d1096616cc521434b8eee124c3ca403981c203744258038868716bc285851315550d062d7844702ce2a9a138c9890a2107f6329860d01c2273a059c59d057209d2048c41d02aa16dc21681fd026a0f4430085fb0c320244059827112ea167a048c0910d01026e354809b0fc10cf6524874a8633241c3a5430991ba1e52181c77f0a721dea180c0570ed10a8e18482a305c10b7650c805e85af06cc3ee42a384d62af20b6c48b02d9082e265877f090a1dd20e1c24b0fa106860e881cf047e0682088c041059a0a8c12287f10fae1b740b982d7041a07fc10581c308c6044216bc04101b2091416687f10fae06b40d0428b882e0a2c2b683e50b250a162d28374830302dc32a40d988c6036209dc2cd008206040e840d981b20b34020810f03be02dc0b9813b050a0b74226838b13f10a1609d80d9136904ee020891101b2077c0b98041059a043c05b82dd14ca010416680d903be05cc08780b7050a04ec16b42dd8332209c00842d780820b3406c810f018a20ca09dc01900260dcc13689b70276244c4b042bd8b820f9c2564285859a0304089c175022506fe16680c101f20ab207fc19904be0c3c4e340d981c2118c06c828501fe0e3c42840ff88c60a1407f82390fae066406e838b088e290a06cc0d908c60b3402080c5018203e415e8a23037e0e2c1d342bd803206644138011071e20ca0dfca2306fe26ac02f823f037d036623182cd00820a8c06c885107220a141d480c507fa29e430640d9859a0104433846301b205940b9806d02260e3406083a9074e0f74156c9ab1502017a151c1b104720742145c39108220e920dfc28b03a20d6415081be851701dc039823903a208bc1ac4285859a010408983a9074e05d41ee81519356160402f40ff859a010453a80ff03a20d4453540ff82a20b342d1828b0382066453a8a09008205cc1aa80ff0c610a0e2e8831d0eb103fe02080ff050606c428486dd08220ea2141c2a3037e01dc11888e908922a5a0a8c2cd0082042c22281128273097414488fd018e083402f412b8f0a12cc00d87930e461d9c25f84bb0726041c3f58aba820f004c4f7402b8026003c0088684804f15cc083401b827212f4013898f118e0cd425e80270272263c45085ed0f0a009c09c84bd131e22842f681510b56112c14180cf118e0d241a5831b005601d400d84630dce262c050847b09060a240958a2114161ce200dc5ab08960a0c00d846701ba2aac2854151804e0e643c241398056009c2d5801b027215ec1e087ff02a21ea43e7812102520b7403885470f6504e60158027003604e419788c70ede15c415e4139804e0cbc4b1402b87da0a1401385ab097a1f0c09c802a850b009c2f584c083ab0ddc219414188ba29ba013c141097a009c2d5829f03aa0ce41428784853b03844b641d5897a009c0a085ab053e0ce446d4141897a009c2d5829f03aa231c2f1829d097a009c2d5829f03aa0ab40a089cd057b1e44437878a83ab05940b081d505050ab625e85ab11550a7e0078aac853b17b42c14139897a04e214ac3c109c61f2c35286ef0a190a162f68a28830f061c0dd41818fae06040df420f8e920ad439b414180361dd43b884bd0b52009c41183390bce156c276413d89ce1aa209cc5eb065e0bfc2f185c10b46295c35a8824824b07fc0f7411f89ce06b4203411d802e047a051c4570ea1009e25e8125097a055c01384bd0b56028c2ad8138804f12f408e83ed004e12f444f802b8bd620d2013c33d004e15cc4634027867a009c01588c70ab612f409cc2d70f2100ae25e802a823f0e2c4c8402b867a17ac17f85e30b4600aa08ec5730bd204741128591153e)))) (q (q (q (ReplayFast.packedGroup 6 0x298a222c3250e49110e29c870a887317b42b5858f07f622ca21bc4150b1d057e2f6856b065e233204fc09f02be005204fc09f02be005a1c2c3e3070910ce40882a6880f0ad4125802c8807091441b859287ff12cc14c43fd836616c409682ae87f309142f68335103e0fe4418815913810fe619a82c106b5053e05380a4812312e40a784ce80af024402b426789ca139c511426588b2253a096c9e3017f0994096406d817e01b2091c12300d9039e073806c817302e403640b7816e01b2094c12900d904b6133806c8117022c0364017802e04b200ac015025903ae00a80ea87db0e3c231844c87b701043ce43d1914e2024036422586c608941ae426b91820f42035c5b300d509a6134826a87a3003c2bb86de879b0c3c00485c087930c8c47985d2878f03044f64225844a26e21e2c0cf00a5018e03080630ac1037606e89bc82130e5c08443a593a60ccc28880ff0542270a03dc5a500f60e921dfc47901ae110c1d6c2110a1d09862d2825f04c1056e1b1835b02b6196a1d2c4e509ce01b21c8c3970d990dde2628571114109c60d687dc84c3096c13089df04e106f600780df066606f21b9c779083a1dba1b7c71d083a1c6a188c05d00b212b4188436b942a1dda039c07500e61622052c0a500d9062e09f867d05c2062c0f743538bc60ce400743518d8a1eda0dac71305721bf415a89170e460d4438b866b0bda0cd401381b508e90d4638982b90dfa245c1588216868b164c1a9858e864b14e4390431588c61e6a17dc0a90e2d0b762a685be85b7138c48f427184e2142a15ec2bd0b8507560ea83a48567097c130806c848f0d741b18225048d09ae135806c855b06cc45d89ad13ae2042142c2c513c10a062b38569001d08e612e82e4839314bc2018532838315dc45e41bf8f3226b20c0c4c7001d02f605e806c8297092c159413183d61eea085c381074104264db834112a50416106819e81ff2ac455340bb850a0a1a038c5a3050d0146196800e80130b1c18780bb027201c402885490d12152c0ba8009018221a41478a8513da0974130806d01fe17ac2de814b020a0d644828161068a04c41e18ab4820b08e40e3810902be042a07fc36306ba08e40e38983021101c618782c7048a17bc3db868f02862472028c2c701760364187803b00a217ac07f8993051229d45428a9312e2098403889df050903fe01d80bb01b203044b880b701fe01b402885eb058e04e418781810b5e277c1ba83db055a06fc0828450830302dc0c082c70382185414388e713e6168c4ef837b02e208ba0e0c28111e9060607189c480a30b1c05d8139007601440c0825b036620444e54051803601441f387c50959060605d830f058e1f140c0825d100a0f9c0a8805f047e0d8c1ad810302e627cc11781c883030b1c1878665050d04e62d284e509ce060441d40bb817616bc09c830f00760b1c40283e7137e0a3c1448a8502a216944ef81430a2207041b140bb82720c3c163826110760a1c05d820d00be0f9c40242cb8e220adc3a641398b5e04e214ac749056e1c3209cc5ef0bd60c3c16381390d920a542d2825b04c201c44ef8aa900ea2ac44584295861e0b1c36485ef0bd600ec41d85a7013a13941e68a2313b6090425988d90f250906229844f0726119a09cc4e30b4e1a242de81390176138c2f785eb04be097412d89df0a16156c52f879282e305a442a413989c62304344830f058e0a3c1448a8504ba098432389df021214440b881c105950426271800f156e25ba038c5a504be09844fa403b8076013c1f283e714c201c427388f4818f09140e540718076013c1f283db00da1394084406f8b6227544e5406d80da01ba027c2c7121a26ac16e403b858e16942d1825f04c200ec0278071018e0f944b58151018a0a0414a40c780e2013c2d1826104be169401d82c70aa2091406383db07ce0cec22080c505021ed2063c071009e1544122896b0b46098412f85a500760b1c4d5815100be03141208045071a0cec2858ab70b16031a038c04f0b46098412f85a500760b1c3d780710f8a04e42aa8151041a031416d413987b604e216dc555047e074c0e5804503620e3419d850b154a161400d83c680e30b1c1f287c50aaa054410680c5052901be038806f001d04e6130825f0b4a19c4084c9df06e9031e1b1815b0211013e027828104be168c06380c5017e138c163803b052a04e402f823f03a601141c6833b0a4e142a14ac3e50702017c022882a8273168c27188c107b621841ba833b0a0e01140e7404f89c60a542d188c1009e265409c4295858e0a245048423052904e61638993141215642b18860809f0b1c4c984e30d12013c2a487ed10760a3c53a8a8502720984338866908820e041b586790a2215dc0e086f902e20b2e0a5816106b10a561f284408407138c10f8203059614dc2a185470f2a0a543ae85cb0b7216dc39d82e90696091434782c706b624340b889f30b461f2214ac2cb0406158c12285970a861e542a3853709c622fc3c08121052a1e5445f878105aa120c23f42d58b6e1e52165c5630406163c271852d052b183441b42038bde080a004c05b00120b2a101c5af0f2a0b5429b856309c61b04101850b035a22fc3c082db15620c9414a42db917e1e0400789df10f6238a16ac245053e158c27185930b5e142c1fc860d08310a7e2b184e30a8a) (ReplayFast.packedGroup 6 0xacc049c0c50125029e12e8717113a12cc464403381b21ab438d845701b21ab416480330e4a20ec053842501b205aa019c0330d5a076a10cc4e70b5e0e4c40b851083b706fc27380d903b616dc39184fd0085076e249871a837f036438f41a180fa00c438d8663037d00ce01982c903420a220dfc0570e39068605b80a701b200cc356871b05920a1c044810502d61ecc39186bd03231c9422285f482d71c6c38e836f0fcd00ce35680d9061e1c94174816b0e3500c601886af00661b1c35d804300161b0a018c0310d761abc14c84b3072600cc36388bf0d6e006c28386cb0b9a156c55d869e81eb055c0074035808622fa019c0310f5e1b0a018c6b303221a6c22d869f01ea1b2c35d8035006200cc35781890d4e0adc14d81a1052e03cc35586a30492029c0ed418987260b0416b81bf10ea06220c8c6bb01ba1aba0aac5b1112608444dd40f58d3e1acc00d86b7090a03d4351841d0d76216434d84c30d4e0ad40d040f58d761abc42b86bf00361adc07a88630d8d03d62f583cc81bb0e4c23180dc81030d3c013c027008d01fe3a8875b02aa1d4a01fc49b0f41007e03e801f0bfe00fa03ec6ed0dc2064403e807f0b5e0e4c10c86e508ae0204259844b08a6118c07a42198dc21bb41c9829908be12cc06e87f883f70bfc1b641f3848a0b3437d41db85f22a0a07ac0cf01e9072e202845883231bd40c886d705721b3c15a86db0da6035c37041918da6091415881910d9e0adc36d86ed036601bc426899f0089064636980d90dc105ee2d6825b0da9054e1c0843a826f168c130411b808616da07bc25b123d02d63d6836c8133096c16d4093870210fa030c2b3009d0126163861480470bbc049802300920bac12687e50b9616ec0fd83d30bf613d4311859f01320184001817b0431026617585bb01260b4c416817b08d6018604985cb03f60bac2dd83d30092008c304862f0bf6188c126886d03b6026408d806102a6072a049c24d05d609e42dd8137004211cc07b842b0126064415c80b483230bac2dd85cb07a6012430c88eb0bf503de1758473057209342e580430a2e0bac13c82eb0b7604dc2e583d30042012412688eb12ca17ec30486230c3218bc15781db091e0bcc17585bb0b96093421580ab0b3e046c0a982d3105a064407b41cb83e60b4a0c8c06102350126175824d077e029c13a82b90d9e0ad436d804904f2064c0c882b10da6252437286930cb2172c2dd886d0a6e010c27a84830dea167c12281cb0dd211ac0eb862d03b5072e12b80b90356072a1dfc9490dca0bac2e585bb09060efc27d87d2877f10f415c84610d9d0d161c08871087d0ce64968a4e865b0acc2d343258b661f62120c5af048103ae14c87df02ce03aa191c5af0a15096626e8258863316c44ee8a2d055107ae12e83d103d61a4409843098b4a139c272806d02790c0e27284e700d90abe05a800315290a8627385a68477094c46941cd8e0e02bc3b6418989ca039a0c0c8f10abd015e247805682170e2c085414d8172043a096c38b070208ea06bc463008206244428173125224440074047898a0602021c4ed068a010c22e84570886122c0e68474808716d446a80470ad60c242ad834500860c640a6853f0b6a04b418187a50b9a173c15784b706360c8c15084bd11ee2a72023c34511aa14dc2da83f7008e0c2400d85ed06720c0c2c784b309122492023c34511aa14dc2da83bf0606011c2418493091612fc14c83250806035a023c5b5077e0c0c1a284370b76011c174832d024e0b842d1839104d110de1a280750b6a010c18c88d50a6e111415b82450886164c088883708320f7c06b43bf87ee16d40218319025b12d424488b5126e04b21a2c439001e2354108853707ee16d41df8309068a0c0c0218399073a143c27381bb086e142221cc8d5042214dc1fb85b5077e0c241a28303047a164c21bc40d0bed0fde22e84570886122c4688474877f17b421c84d2868b14dc46a8211068a0fdc19282450806164c2da801b06120c942d7804306320abc18e88d5042217442598047056e110c1a183990072003c20c844f03620f7c1df40478b6a010c18c82af04a60c743d1804687ef14dc46a85b50726111410882451576164c1a6c415001d0d1629b88d500860d14195800f04220d342838399073a120428784e707ee13040dd43458a6e235410885af07220d3413482e105fa0d1420b883707be11fa1a6c2110b5e0e4409484e7073a212a150c1270f4d04b629f88f10259011e40585d10a7e12e425e80470a720a82157c5390ead0a8635f8648845f21dc2d880e70542139428a41d58366143a096c17d0979010e23a88d50b620e4c43a804301d21382021c53711aa08bc09683931282010c22185b10fbe114c508848b0966115424987f5099a2a7420680af03a908be1c985b102e20844287822f086e10541a68592825b16c446a81b3025a1434074839302e20aba286c1b304221082284c8d5048a240a283c4bf0976003a280c5910ca21622276c5390f050ce619c89cc89c308441c880e689a70844007823d0b21095612a84e0899f066406344c3858a130a06ec5af136e112c07080dd01fd00e61cb83990b5e00e2265c2110b25130e07181bf135a0e5c05f44c1848a164a25ec5390a821a0a24ec383087d122e29c877088eb14e43b2445986620ccc007444984b6)) (q (ReplayFast.packedGroup 6 0x1fcc335402b892e00aa0e7c4e709ca02dc09e41198c4204620c3c12305c1043e1f780c1081d02c61148186815702ac058807c817302e4538810e8227030c08941af853216bc1c984bf01fd002618780090b8d06ae25587b682270b34089414d80820b140a6800f035e073c02f838307560f7c21d40df81be0f6a0a6c041058a092402f86e30702073c0d580db0299073e0e7820503a109261c184110755091e1c7800e847b0dc41ca8a36846f051c18b8288844f183414c87df0ada0d02112c25f0541088e036843c8433138c2bb85348413139419d415b8f6e17143f6824302b507fe0b380a083fb1cb42e5874e8333066402440fb8ff61a3a07ac00701e901f607d809480af01f448c4031806201f402b4181806201f40c041e5806201f41f8413580fa04d20eec03100fa1ec20ebc07d006209ea0dfc07d05e9066e03e80310c9102b6018807d0159061603e89a082eb00c403e83f282d700c40eb4157806201f41bc413980622512095c03109bd047603e80311271043603e80310c21040e018831e81fb00c403e8612800f00c400340fb806217ca07cc03100fa1e7a07ac03100fa183a060c07d0062182a05dc03100fa17f2053c07d0bf5013603e804c813f01f42fc409580fa180203fc07d0062157a038c30512ce0af202dc4e304d500de27284e701c900ce47f8a22802f1f54053803301b200dc02d801705f20c3418582e901da01c403f87850726094c174820b0b761dfc3ba841d08ae167c13a825909e6135c03282d506ce15d4377869080e3025410585bb0f0d005e164809f002e0e2c06040178592027c038828f002e118c22880fb01760306159828681770dfc1d183d50175027e00b805d01b206fc0cf406782e60384086403d8bda0ddc07a401780b6118c164803d027203e400b81730992244407e810314ea114200bc0f90272016c01e84630592019c08684510182168c038805f040a07fc0cd8359030a05a400b811d0991019e07c813900b600f43ea846301b20b2407084c912220fec20480fb07420a3c03382c9051e016c053803300b208144c981ff013e0d642c98279023b0b944f940f98272118c06c89530e3d00f623187d5059216ac07c84c5008e131c19b811d02ea017c11b835b0bda106c01e838b088e0acc1dc812f0256040c1c383aa82570acc147819b014900f6231845101fa00f208ec047066e131423187d501b20b241ae83590bda08dc20d805f0182043414784470742019e033819e81f316ac23187d501b20b24451829d023a113c1c7800f02ae0cdc1c3841b075603f41ac8237044e179a02dc463006e04ac02d89ab027205ac0538033059207740c281e5001e07f412485a31192114407c80cf047a226c1ac41fd859204ac02d89ab08c600dc09c816b03ba06140f2800f04461f540fe84b301f208f41ac831b046608244d7805e8413006c4d485d114cd07f60b589ab05920a2443489e71511079623187d50976232419c886883bb016c4d581bf81b20b2412f82190e3d05ae07084bf089904e606c813880b704ac01b801b08c60364164805d02d617c407c824705f204e402d4185816e29c4086405b80b611345018873151505ae06c81bf012b118c0fe83930d4226dc2738a7080cb01f401882530f4a227418e89230f4600b41fa861300ca025c04a862f0b3e22e416c81f50a3504ae01b80d9025604e40c2817308c60b240b5823d03ba105c1d483a101fa040c1f284510b320d5453a41dd82ea118c3ea82c9135612c402f81dd051e29d40cd845101fa21cc5388909074d07762318103074e214c4a5418582e606140ee816b8a0e003c20a816a83bb097417c82c9065608ac48081dd03d2079417382890252105c081887f1225061612e82f907160e3c007832b045624040f28128825700dc3ea80f910ca04ac0b5c463089a03f41d4412b87261e1207cc5070966006c01b85f1014e0b2407c82f904ba291a07cc01b05061e4a01bc0370d7a118c16480f9107604ac46440f98d7a0c3c23180d9059203e4464828702d6171c1308479041a2a4a0b5c30f0592118c46482870d7a1ad40cd80b70716254c3c240f98d7a04aa01bc30f0faa036411280d90faa05ac053803304f200dc23182c91076040c07c818512220fb20c2c037059220ec07c817301b21f540b584630992113409cc3930e3d00de09c82c901b200dc3ea816b061e118c2de8261030a16942d1825d056623241c5845101c2132447d89f307ca0d641048554830b036416480370b7a09843ea816b061e0a1c1068869030a1f1c1f283e105361c7c1c982af06f504e606c87d502d60c3c05380330592171c13c883b050e0304256805d07be0f8c1ec829b02721e120c2c185033d04e618780d9059204e41c985af0f8e022428a8533055f089c55783588537118c1c783a084f3118c2d282490b460acc464838b08a2033c07082970992068c51e8784806f0c3c12381db006d05ae18782c902d509d62cf85bb0735098618786c514d108962f786c5057905be018817d116a05ba111c32b1202088c1ac41a1883a26ca0b5c5eb057a17040ba835103b5029e06c871481270acc23280928067118c06c80330e2a03b40b5871b08ae029c393801b044a068439242578a6e22fa112c01b05920c3c2f582bd0b8216340ba83510449029e06c80a683b70d8c104824682d7) (ReplayFast.packedGroup 6 0xbd617a8078861709ac296423183e60914118813b0ada044203bc24500ee1054265813a85eb03743a242f18bde0914435854d0f6e1eb40a142eb824200aa173c26f03690aa62d989dd15360aa2139c4e504e50b7e259829c84730a0c11c42dd813a044a16dc4b5010d08e613a805e822708e4115811285b317bc16442d5815a173a169c27104b2003a164c5c10b7e09d43d642c58bde243a15fc1e5142600aa0d3c1a70fc628cc14e40db89ce139412d82bf01b626b409140278bd2009c44c42c3833e16da15ec03d0e6d0abe2d884e7036e10ca156c1b107590006127800083af0e5c0eb409388be024a0a3c059028d04f62d2813c845316bc11442a788d212ba152c46909910a8623484ac802b11a400a412f88d204ba015c47f00550a7623d802a853728740154129825200aa148c49f00550a36251802a8507129c015427b88ee00aa090c1210055049e093802a84f312840154275894a00aa138c4bf005509ae1e0802a84b312ec015423d876e00aa0eec3c3005504d61de802a8003000409a414d856a05320ebc4e9047906f62da8a9882ef14740eb4093812605da0d7c1af124d062e16181bc829316c41d241478292062a055c41d028d008601080aa804b00940ee424986622122114c4e5123502062f680808217117c08542238576112210fc56d107100661eb801882a30b1c0a8421589c62302105c4e315690816254895c8407139c13841ff807a080a0e6c2110399079623c802a83ab11f401541cf890200aa0e6c81d0383169415641bb89c60c8a009c26d0662004a0cfc4890e71061e0368223070a10fa061c461018624520c1c3dd073e10620a9c269030d02ee05d864a8203054c080401b803600aa0bbc2b311920e2c0ff87d8824b254c0ff89b6824716940e741138306049207ec15902ed02f63f680bc8107027c31f406589d6020a001c80b04a6019400180fc80d3166c27b40538b8e08540f187ec800f0944003402b8ef2048c015878111661df2015c0530efe01a439881130ef2008c3a9802b029a06ea015c0530efe1de40348731033e23dc33d877b00560bc404f80230ea6060447881bb8e8610bc38e418180fe12dc07c40638972018c2e64167865e236a03fc07f0b99048e091816702d212cc029877f0ef201a4398867b0efa1c743b083fd0e86008c3a9815f0f02173400581810ef5048e029877f02261de403487310b5e048c2648399081207943be81d5034624c43b08743008617d43b683c50fb1048e029877f00d21cc401187790ea6057c3be40538ef2048c0a9877d0bde014c264871d048a1ee2029c5ef0ef2048c0a9878100a605a40ae871d048a14a41b082ff058208120cfc77d0ef2002c3b0417b8b5e0e420a9c89f008d048e3bc81010f02014c0918743113a1d4c2e8877d06361ebc0bd40538966014c3bc85af00d21cc415a82b90e861c7438381b301c60a944e9845280a71de425982490ef212cc0808781096e12e4029877b0eda01a439887790cf61364091874304961e8c2cf80f90272045c0e680dd0ec1048e3bc871d03121d82080c5eb113e16a440d835280a712cc3bc80690e6216bc080878100a6048c3a18753003a02a2080c5eb0201014e03487310496145c259878100a612e43a9831d042d00762d784e30366070422c8525003a02fc07489d11235048e3bc84b302a6014e17f877900d21cc412582b5033e014c1cc83970245014e15a85af09c6114c067805303461442091c8cf04d20b8416f812303d21baa0cfc5af09c60c6c0288637038105ee18885ef05fe0af4412836d0ff614f40c5406980d21de2038c2f904ba0a3414482c7033d01a6038877b0efa158c0bd85a9130e17b403489b10dd505ee038877b09c605ec3bf81bb0e861e0411487530b5e22520ddc77d0ef201c43bd821f0e3905ee038877b04c21df201ec5ab0bda00f44bc8046807b17b42d588a9007903ee2f7830f01f501c638e877d02f61d8428b826b0ef216bc038877f058e046c436820b05d201ec11340718ef20a440388753037615ac12c41bb8bde1de428781bb03621c720ddc50f0a16139c1e681ba80e317bc41287af00e109ae3bc83930ec105ee0bd87430ef206cc38e417b8e8616cc15d817b0f02097c22c831b04b60aac2e7855b0ef20e641174261861e0db212fc2bb04b60a9a12cc66d0f01092614c87608453094c18e8113113a12e410bc7a3033508163a9889d0e85054e3a1826305b502f60a980bc83cb1de4210876083ab1c740ea8778829b092c3d1405186560142089c71d02261df43b08779029a1d0c0d9899f00dd053615b80d90e0d044e0f2873081bf1194089814d02e6037a0f2c2b90e0e0ad43a182b1042e008c3a941d18ac6164a05ec43b087a0e0c05e805e8357024449b81e482df02440b7410385660f42043c8b5099a16dc2dd8103079e0612038c30504ba0af40388a05027e060c0434147875e12342364143859a1fba02ac785028e06ac0a180548357050c3c2855b061e1eb417f873307be1d542ca82450151051e38f87850bde0914166891d05ba1eb20a1c14303a21c220a1c7850f6e129c0d58779096a1dbc1b981470846153c24181430eaa22743a289ed10b21cca0a1c1430bde08120e8c7850f6e129c3bc84b50286108c2a785ef03a21d54102c53d100e062a0e8c5c90bde22743a283c70586))) (q (q (ReplayFast.packedGroup 6 0x1d2a051c00900160642047c0430be901f600487390bea002439c804300161cca039c245059a082a029c1210a8e0322017c0230ea1009e12581790b3e00bc08b841f00f9007e0ee8272802309144274009803e002401e802700220234004807304c2080c029874d0eee08ec3c7405380a612d43fb889d11be0dac3378054811b050400b8a4c80e709842f7814480a71d1c14080ab0e81004600487af0012080c0298011028203745264011801200f4008872700a6002401e85ef004e004433580730a86002c472874e80e701cc147877080e70584008871b00ab12d42e6855d02fa1fdc242841d034206ac4ab846d0122095404783b101e9014e008871e804f0024013825b0576014c2f7822d068e18ac11b83e70541014e18785ef0ce624340ad4027801217bc013805500e60bfc194865d04c6075c11082030f5e231432b853d06be090c0f7818d11c226140c7839d0f12014c3b740738012009c0088a590012009c008872700220bea02ac00903f600243d780270022015452c87270a2e02a4051828f0ea101561018008803f1ebc0044011801203ec00487af001200f42f7801f028602343b58009003e050c00880730bde015445282c8811b065c1184073801200f405a876b0012007c04680b50a2e0b340a1803d048a17bc03980cd096a22942e8855b06360dac035835b02621eb2046c14305b101ce526828e803f0044004803d0f12002401e801101a202d4039854f048a17bc30187ad003e08e42e14073848a17bc30187ad121e14042e280730466081a00fc00901a209142f786030f5a0504008876f0022002400f82c11346023200fc41d00f21ccc3a2801f0e1102d612285ef0c0602d2068c763002300243d78009048a17bc00880dd0726180c3d680d10422165c55d834c81a321042948240803f02bc42c8491092a10c40a5819502ae007c06880f280230024080824503c601e40088777019a1d0408e87508023002412281e303be04042f781c302860bc416288370ab6084408388a50e761e3c008874c838709140f181df0386080e2f782048387080c39681c30c521c02102c2c90a9e1edc11c8844840713643b241e38582130c022884c83bf17bc2b18543121d03fe09082e280131e1408080090f25016e271805b072616bc13880fe8393116415440098e461e14004810583121d9a044c08908b20c62044c4e30112072410c810483af0ca4477419781c60c540ef826d048d04d62d988ca823b227425c80028013002404ec78501ba1d9a02fc4e30b5e04da004c0090e45014e20e8485022900ce18188f48013014c3b3811d00be236425984b50f0a00241018241050609d4019815080bf0474163805304ba04d441d809d0f4e0c6c3fb805e823b014c0b081d7023a236425c84b7032e1dca08ec1d700a605040b080cd023a12e425b819780f21d243c587370e1a136412580af0b3e053408b827a823b058403c87490f161cdc386824b079202bc4be804b110e09942e681f90aba0472067c141032e02ae25a848502fa02ac06741d783ae1d9c10281e309661e1402dc2030b5e0d5c02d86e701ca07740e741e383ae078c3b34205896a078e50f85cd0ab624ba0ebc51700a603340cb805e834f0b4c189829d024e003a0cbc141051d04d6187825d0c2a0b7441d40bd83ba075c1ba4003913a1e9418e84b30005017e05e82ff050609d4344805f03c608fc0cb8134817b0bfc2e38a6905d60774135852b04d2014447740538ece014c05e8279040a117c0d34205817a09e40298767040a117c02c843d143e253416f4205840a05ce107804e817b014c25a88d880b3138c0d7405380a607843f680090f09014e3b3805305fe117c102820900b20d1413487850fbe0a6437384b3111d014e17f805304f205cc1888a6880a71d9c42182ff08be02f42de84b500a508ee11d875c80d3099c21e4021804201a413b4137826e169a0a2c9a5060a09740a287b7140a04fc089428f890a05d625a841d012205d2140c4570e8109ee09c80f8819f1334048810e8007248c00180cf01da0902116c9a50cc208e20b0c61f0ccd051618285c0817702ec2b04007849e001a029c5d10b9a0c6c2ad8052826313a41dd852c819305840938280817b10f44a68131028a0c1c06480bc826329a40988059017908962d78224834f069c21e421994fe0862107c5a3012507de0fb8522834f0afc0d3843a8413155402f87ed087a05142e341ed8b3a0b4423741cb925614640e5889083ab0e04104417384f2171c534854902420bac20081dd00a20a8a0b4c5230a3e15741d940cb81960afc1474161824207b44148128820f05cc1228599045a041c1ef816902c20752106c403110507b60ee84e90a59079e1cc820c83bf05cc0ef4135826a072410741358b4a13a409482e48057044409a81ed005607940b181e6841f078c506805104f60b8a0a9c49509220bdc053863280cb003427180650a5a09ac0ee813500a2003c17e8152841b0fec1a1411189c615dc1854079841e245c15a820d00f2296c03bc11100ea01da15ac2f5056a1cca118c231121d084e2e682130999083648b8079041e0ac4122820b14b5050e12287b70bde050a105c0410bba08340e941e7801e079c105431780a20d6a0efc0e103bd0c4e13581e482870c4c0a1431182420a7217ac2f514b50c3625a848902dd) (ReplayFast.packedGroup 6 0x1e400387550e8a1dbc49e849305de23c428e893704a602ca03cc0270e3e000400387850ec6020c06c87890cbe001c3aa876f127a17d424982ef064224dc28e809f012a13e427d84ef01f205dc21685cf0b3a04ac10d821d02fd01ce135840a800f009c38f80790f0a1d8c00380730f1101e600080790ec605cc148895c81671e8c3794091800203142eb828d0522054203cc0790e3d021e24482da80e71c2422e80728103000412d8625101201b44f840798ec6000422f85b304b6013c010806b07060c9422580e9054a0fec1d0406b8002117c2d9825b04920084169844a804709bc0004009866a1492000c06b0012008c000810500f1008e011873280d706d4000402380d6008c03c800080471ccc040802304421d52040c04b00130004004807900ae06d2004c0090002020403c402187160e3c22c837c80131ccc010800900d7000415c87088013000403c85b30562038c4958221039622442028459101a02fc061808705a6062c0078009048a01ac456408780f209b400982e70e5501fe0d88a90805b16bc36082d3005901ce24484b5061a17340be8091126e03c405d807f010d00b61ce8051001e049c0e7829d028e0f64016403f807e01ca004c009054d02be00486f0815b002418040a980120d2a053c0090679028e0048a30812f0024515408b801228ba035c00912ed01a6004896a80cb00243454063801217c202cc0090e95014e004870e809b00243ba404b80121e42023c0090f2901060048768805b002425840258012154200ec0090eb5001e22f824500820b340f980df025a00b2000c01d000200f43c24001803a00043c2400580a60b84115805105a609ac0e74001804a00743c48021003a1ccc003876308be1c7c01187550b3a00040be80050f461d12002c2c1065204d41c5806a80030084214801d0e6623ac33f851d11ee029c003804d0e3e091400080050046025431d8607013e191431381a503b2012c03180468097166c29c852306d205a2023c7550cfe027c31a861b014e16740c0819b0de61e0c18d832700a60a5c04b80d5084e11741b2881504d203bc17082e90165000625a816b000211740344007804200740038732805b04ec0d480b8800f1d8c22f871f0cfe008c28e88f711d61d5402680070b3e13bc27885b704ee120c4aa40078cfe092c003874506ca0b04194806a804b00243c3801d804a007415e801b004600f43ac8489117e046c29b800d801a011c0b34025803a002401e8790803b00743b5801d0f26009401080730e4e007602c8025005a022c025801d0d0e008c475851d11ee16dc3ac809f090610bc3a488f1029a06040cd878b0636069c2bc81e90469007634385370086150429f801d0e92092c4768023012a1d64478814d00ca03042ad893a80970084122807300ee0084039805711d616dc28e88f709061cfc12588f1029a1fa404f818103fa012c3b2408b8012009402c80210f221da4039c22705320e4c3ef8037055a0b4a02cc7230156008403e87188097012c0d385450a8e0cac0f480fe807f117c02c4025801200fc01287950f2607fc0218009117e1e5202cc009001606bc14c87df006e099c21e843f04220a941f18415054e25ac2c94025804a00fc0108073117e010c02c876680fb002c113845f0fbe046c1338483087901ce1228073117e01de29b804303a2158c14f8921037501ce005803480d322fc2448537042500960048791007e015c3a5802d0042101c0a68769004a1c3c40084b5113a05b42e680690ab6043c1f783cb02f603ac24380f908e2022c08c4069801200840128801099a120c11387df08be01a201fc03f117e02aa01fc0090e4a1c8c01f8718805b01cc39d807700121ca439c802d0b6e002439b872d0e72125c24c85b911e2002c333802108521cd44a3807d015a18e404a81f903ea07dc27f407d8f4a147c0fa81be80ef1cdc03b800905861ce203bc0090e26091403987290e76199c39c8537008614fc0e8840d033e12d42dd889d09a204cc0c2402d80121cdc39487390a6e010c29c856300ca1cac43e831d005a085a039c7370e26015e0c4802e804300843c2805700e6008439b807d003601da03ec68708ae0684057803080ef002403980210f261c8c3b38a3101ba062408d80cf00b501ce00480210f2100960c4807300ed008601280210ebd009601280790562008439682e70ec6004402281b3039a0ccc1424025807a0084526872d004a0084526872d00fa008c249886f0ed61d3c08d85b702ea02d203ec00900421da2017c24503c50086004802100fa1cbc3ba82e7019a00ba041c0d7028101f601082b100f201f417380830572065c384408383820b5a010c02100af00243ba872f00461d44066871a807f002c021402180fa008422b8025807a002401388eb05e600943f48a2f0f1217d428e8091126e09f404180af00ae1352012c00905e623ac2ce824f04a20094517842c804f00243c3402188ae00f4004807d01521fa4051803f05e623ac010859f0016062408d8a4914f610ac01340218b36137401040b58a6e012e2b18064807f002405480a30fd201f43ca800b01ba06241cd870f0e962a842cf897d029a012c0c981950272000c07c8153126d008626d803f004102ae0048724815301f42ce824d0496093c12880a3015223ac179802513c902a6004875b085e)) (q (ReplayFast.packedGroup 6 0x2014c03b0001009602780008047078400040218c2a000200fc82f0001007612e800080330be40004017858e0002009c08b02350026004809c8023000420e800305f2097408a81fe8013002438c80010012005c04f871e801300040018a3b01da03640208003019a29340478031000f000c002c00105f2097400240038006001c01e87228007000c0088009000e00f414a4011800203643b3803d000d0026000800704b6002400883f90f0900460008085000d003e2fa871a800f001c0078722800f003c3b38001002600440078003002e014c003808d005600cc04940078002117c00381af06061274027401380020044007879304b6272c4ed831b0b9e156c4e9822e80231e14007c0010006006400780ab1216005c00882b1024603b439387170b5e0074046801f004612cc25b80130ac600840ee832c803b000400180ab0562242c09180c508c2175c01486c500ce120c4a882111026046a007c0010006006400e805300220ac401782450072011403b87f100fe074c02b8467004a016c0078037136e176402c403781ca00dc084405b8732254c4ad82d280b3119c3818241136e0b4c1cb89c9015a058c0a740578002016402b827f014205940ac882e80b300042d780570b4a0acc13f839d072e003c229817102ba20ba02bc001007609142d7804f00ae140c2d34057800200fc0bd859300da061c1ef8183088100fe2b684130b2500e60008003003200740298011059609142d78393001600fc01c85a50c1a0e74553855b02e21ff402d824080730004001802500160e4c02982b10b5e00e402c805702ca016e0ac882f05d206f202cc001048a01d410f899f1316176c50481c5051500e601c824080a7016415b80528073002c1c980430072015c4ad827080af084410040398016010c4ad8258803b000400880d90ed6000400182b1005e00e42d7801d00ae0aca01cc5af01c200e453882110d99007600080d900060ac4017801d008100be00081ad099d0076000824501b201dc00e85af00060ac40178211001e05ec4458215036202dc0638289033a0d240f88234805f16bc0178057872e235c0bd402f800202dc05288bf0535007600085af00ea15b41cc839d03ce047c0bd81bb068616942c98a71016e029412c8069025d006600880570e4e004402b80ab0022015c0018019056200bc0a0805b08ce008c00e831b13a604d42e8401d8002096c2d882a904be1fd400e81b701cd016e00180110032026a017c00104b616c440688930a0a038c18d85d10966270a00cc0010562021c00c40118022009a012c741056e1c12011c663004500460088003004a1c2415b8744804b000400880170ec500860e781e5027e204a00fc16f113a029a008c0110e3d007612c88c280231d543b1800104b616cc124801f048a0044244811b04ae007200fc0010b662a6c111401d882a159c2c940118002008412d85b3049201ac169845301d2003c1f584150022004e02182ef023616e405484931472125c17683210cee0092008c56700e5001e10780008007000c008804a800700f4008804b00220104008802f009a011c00e80070006107422b84b5090a05d43fb84d903da167a001c0470642004c00180588027000415d801f0312004c133813c805f004402d8040803300bc00c4025812a043416a40138b62004c169802480b70004003805b00760044055405b8022011c00e800700b612d4043889d00b1016e023805b00b20ffc44e405b80020aec037801986120062015c7730fb602e200fc0010576096c1ce814905510046008801f0035009600082bb04b616bc15587f508a60ccc0dc401981ee0002008c011004a1d9a008c0110032009452a811a803f006401a401180020064012811b0906175c38c8001004a011400382c700221fc40d1876b004a1d3c368873e803300943b3801904ae001c2b1802500ba00042d784e3044a02642978103016208a200cc001004a001c27185af0032007c000803b00bd006600080070b5e138c09b8001000e16bc02d802509c600ac196801b017a00641c4402b80020b1c05a85af0036138c048802b0b4e26ac0308397017a020c21a8124803f25c400f832c80b7016c003405d8ac6083202dc0010b5e158c27188b702f6040a019c0dd00b5009600380250036215c01a4025804a095c01940258066025c012807900ba001a03cc097006602bc00384e30a6e0b5c2db84830b720ba4040800109c60b5c15d85b10f26018c03c81db01fa1fd2040c0010576096c04482868067025c04080330127028c08d40338102001c02180b3000216bc22f8093006621ec21e40b38002096c2d889d90b4d01be000825b00de013c11e838308220a441f44081800e020402ec4e3000e025c3c987590b5e0e4c14987488057138c02e82910055020600380b30102050432f80b5012e02e60118792816b000415d825b02220722040c00709c60b5c2d880808167000400b8941000d025e01e80010166001c04d80170016001c08d80430152025c5248923016a034c001409b8002096c15d82af013e16c40058189008622fc04d835704b2088a05ac5f50e0902ce03e8006813f000412d80db02a9021e4ec8226800f001c3c240318fb600c2003c03d000d020e00081dd0195008e011808680f30c6c22c85d109660c4a003c027000201e4003808d0f12) (q (ReplayFast.packedGroup 3 0x75448983b5038e0c5a005c01300060334000848f0236123c0088004800f002c0024001800a000c0038000802b00a40024013803e00160028027002a004c3b740058012009c00a80030f0a05043b7808b12e6001200ac7630e3e1e14001801d004600e4012803b082e042c01840018032007400b802d005e13940108129000100362d4801b003a138c0068575007a02bc4108033067e0052014c0450005007e0018019001200740128245005200fc028801f05c1011600e87bc8083008c01d401f918a007a000c113000100f61e88000807701c400040398332000201bc049000100ce0f58000806301b4000402b80f6) (ReplayFast.packedGroup 2 0x1c0258001000e000c002815f008e002403282cf0156004c026814100aa0a3a000c0070156004c00040078016001c021800f00161c64391807d0009001e0058719000e1c8a005c00b00220014001801b001a00d2008c00b002a024c0058767000a000c00e80190072005c01b8025008200ac0188063071a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438090 : (runProg 6 (evenMask 217) (s2438090,get4 s2438090 0) p2438090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h50 h52 h58 h59 h60 h61 h64 h96 h105 h107 h114 h122 h125 h188
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u50 Z2649 50) 52) 60)
  have u56 := (R u60 (R u52 (R u50 Z2658 50) 52) 60)
  have u36 := (R u60 (R u52 (R u50 Z2661 50) 52) 60)
  have u20 := (R u60 (R u52 (R u50 Z2662 50) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438090 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u70 Z1091 70),(R u71 Z1999 71),Z3372⟩,⟨(R u7 (R u6 Z319 6) 7),Z1303,(R (R Z2328 u105 105) u125 125),(R Z3928 u51 51)⟩,⟨Z563,Z1512,Z2632,Z4017⟩,⟨(R u65 Z821 65),Z1721,Z2850,Z4139⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1132 u151 151),(R u57 Z2074 57),Z3443⟩,⟨(R u65 Z408 65),Z1365,Z2361,(R Z3946 u20 20)⟩,⟨Z616,Z1550,(R (R Z2724 u61 61) u181 181),(R Z4043 u20 20)⟩,⟨(R Z896 u114 114),(R Z1846 u116 116),(R u121 Z2936 121),(R Z896 u114 114)⟩⟩,⟨⟨Z187,Z1202,(R (R Z2168 u105 105) u122 122),Z3703⟩,⟨Z459,(R u96 Z1406 96),Z2422,Z3970⟩,⟨(R u70 Z673 70),Z1578,(R u50 Z2771 50),Z4066⟩,⟨Z978,Z1892,(R (R Z3206 u122 122) u125 125),Z978⟩⟩,⟨⟨(R u7 Z295 7),(R u121 Z1252 121),(R u107 Z2253 107),Z3904⟩,⟨(R u107 Z507 107),(R Z1477 u125 125),(R u57 Z2506 57),(R Z3991 u36 36)⟩,⟨(R u71 Z726 71),(R u96 Z1638 96),(R (R Z2829 u51 51) u56 56),(R Z4104 u36 36)⟩,⟨Z1037,(R u70 Z1947 70),(R Z3259 u125 125),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u70 Z1099 70),(R u71 Z2004 71),Z3378⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1318 u122 122),(R u48 Z2332 48),(R Z3932 u56 56)⟩,⟨Z572,Z1517,Z2640,(R Z4026 u51 51)⟩,⟨(R u65 Z832 65),(R Z1745 u114 114),Z2858,(R Z4157 u51 51)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u71 Z1148 71),Z2117,Z3501⟩,⟨Z424,Z1371,Z2372,Z3950⟩,⟨Z625,(R u96 Z1561 96),Z2732,Z4048⟩,⟨Z925,(R Z1850 u116 116),(R u121 Z3036 121),Z925⟩⟩,⟨⟨(R u6 Z256 6),Z1216,(R u107 Z2216 107),Z3824⟩,⟨Z468,(R u96 Z1413 96),(R Z2432 u112 112),Z3976⟩,⟨(R u70 Z679 70),(R u96 Z1617 96),Z2787,(R Z4073 u56 56)⟩,⟨Z998,Z1905,Z3211,Z998⟩⟩,⟨⟨(R u71 Z302 71),(R u121 Z1260 121),Z2276,Z3908⟩,⟨(R u107 Z519 107),Z1481,(R u121 Z2531 121),Z3997⟩,⟨(R u71 Z732 71),(R u1 Z1658 1),Z2836,(R Z4111 u36 36)⟩,⟨Z1045,Z1952,Z3292,Z1045⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1105,Z2038,Z3386⟩,⟨(R u1 Z376 1),Z1322,(R u48 Z2340 48),Z3938⟩,⟨Z578,(R u96 Z1522 96),(R Z2644 u116 116),Z4031⟩,⟨Z845,Z1778,(R Z2907 u116 116),(R Z4163 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1155 71),(R (R Z2141 u58 58) u170 170),Z3598⟩,⟨Z440,Z1375,(R Z2381 u112 112),(R Z3956 u36 36)⟩,⟨(R Z632 u69 69),(R u96 Z1565 96),(R Z2750 u125 125),Z4054⟩,⟨Z931,Z1869,(R u121 Z3040 121),Z931⟩⟩,⟨⟨(R u70 Z272 70),(R u57 Z1226 57),(R u107 (R Z2220 u105 105) 107),Z3868⟩,⟨Z477,Z1440,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3980⟩,⟨(R u7 Z695 7),(R u96 Z1627 96),(R Z2800 u114 114),Z4079⟩,⟨(R Z1002 u116 116),(R u6 Z1924 6),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R Z1002 u116 116)⟩⟩,⟨⟨(R u71 Z310 71),Z1275,(R (R Z2300 u61 61) u173 173),Z3912⟩,⟨(R Z550 u140 140),Z1499,(R u52 (R u50 Z2545 50) 52),Z4005⟩,⟨(R u96 Z768 96),(R u65 Z1679 65),Z2840,Z4118⟩,⟨(R Z1055 u69 69),(R u7 Z1968 7),(R (R Z3311 u112 112) u124 124),(R Z1055 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1124 7),(R Z2059 u112 112),Z3417⟩,⟨(R u1 Z386 1),(R (R Z1347 u59 59) u155 155),(R u48 Z2345 48),Z3942⟩,⟨(R Z601 u5 5),Z1532,Z2707,(R (R Z4036 u20 20) u36 36)⟩,⟨Z873,(R u107 Z1789 107),(R Z2911 u116 116),Z873⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1194 96),Z2161,Z3632⟩,⟨Z451,(R u60 Z1391 60),(R u48 Z2392 48),Z3962⟩,⟨(R u70 Z661 70),(R u96 Z1570 96),(R u50 Z2758 50),Z4061⟩,⟨Z942,Z1883,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z942⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1234 57),(R u48 Z2236 48),Z3899⟩,⟨Z501,(R (R Z1454 u61 61) u157 157),(R u57 (R u50 Z2493 50) 57),Z3984⟩,⟨(R u71 Z717 71),(R u96 Z1634 96),(R Z2805 u114 114),(R Z4086 u56 56)⟩,⟨(R Z1025 u5 5),(R u70 Z1940 70),Z3246,(R Z1025 u5 5)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z1294 u58 58) u154 154),(R (R Z2323 u105 105) u125 125),Z3918⟩,⟨Z554,(R u96 Z1508 96),(R u52 (R u50 Z2553 50) 52),Z4012⟩,⟨(R u1 Z795 1),(R u50 Z1701 50),Z2845,(R Z4134 u51 51)⟩,⟨(R u6 Z1074 6),(R u71 Z1991 71),Z3320,(R u6 Z1074 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u70 Z1093 70),(R u71 Z2000 71),Z3373⟩,⟨(R u71 (R u70 Z342 70) 71),Z1307,Z2329,Z3929⟩,⟨Z564,Z1513,Z2633,(R Z4020 u36 36)⟩,⟨(R u65 Z824 65),Z1730,Z2855,(R Z4153 u51 51)⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u71 Z1139 71),(R u57 Z2081 57),Z3446⟩,⟨(R u65 Z411 65),Z1368,Z2362,Z3947⟩,⟨Z618,Z1552,(R (R Z2725 u61 61) u181 181),(R (R Z4044 u20 20) u56 56)⟩,⟨Z898,Z1847,(R u121 Z2938 121),Z898⟩⟩,⟨⟨Z188,(R u96 Z1204 96),(R u107 Z2201 107),Z3756⟩,⟨Z460,(R u96 Z1407 96),Z2424,(R Z3971 u56 56)⟩,⟨(R u70 Z674 70),Z1579,Z2781,Z4068⟩,⟨Z979,Z1895,(R (R Z3207 u122 122) u125 125),Z979⟩⟩,⟨⟨(R u7 Z296 7),(R u121 Z1255 121),(R u107 Z2258 107),(R Z3905 u20 20)⟩,⟨(R u107 Z510 107),(R Z1478 u125 125),(R u121 Z2525 121),(R Z3992 u36 36)⟩,⟨(R u71 Z727 71),(R u96 Z1639 96),Z2833,(R (R Z4107 u36 36) u51 51)⟩,⟨Z1039,(R u70 Z1949 70),(R Z3260 u125 125),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u70 Z1100 70),Z2005,Z3382⟩,⟨Z368,(R Z1319 u122 122),(R u48 Z2333 48),Z3935⟩,⟨Z574,(R u96 Z1518 96),(R Z2641 u116 116),Z4027⟩,⟨(R u65 Z835 65),(R u107 Z1774 107),Z2887,(R Z4158 u56 56)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u71 Z1150 71),Z2124,Z3517⟩,⟨Z431,Z1372,Z2374,Z3951⟩,⟨(R Z627 u69 69),(R u96 Z1562 96),Z2736,Z4049⟩,⟨Z926,(R Z1851 u116 116),(R u121 (R u107 Z3037 107) 121),Z926⟩⟩,⟨⟨(R u6 Z262 6),(R u57 Z1220 57),(R u107 (R Z2217 u105 105) 107),Z3825⟩,⟨Z469,Z1415,(R u48 Z2439 48),Z3977⟩,⟨Z682,(R u96 Z1620 96),Z2788,Z4075⟩,⟨(R Z999 u116 116),(R u6 Z1909 6),Z3231,(R Z999 u116 116)⟩⟩,⟨⟨(R u71 Z303 71),(R u121 Z1261 121),Z2283,Z3909⟩,⟨Z521,Z1488,(R u121 Z2532 121),Z3998⟩,⟨Z739,(R u65 Z1670 65),Z2837,(R Z4112 u36 36)⟩,⟨Z1048,Z1958,(R u96 Z3294 96),Z1048⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u7 Z1116 7),Z2040,Z3388⟩,⟨(R u1 Z377 1),(R (R Z1344 u59 59) u155 155),(R u48 Z2341 48),Z3939⟩,⟨Z579,(R u96 Z1523 96),(R Z2645 u116 116),(R Z4032 u20 20)⟩,⟨(R u50 Z854 50),(R u107 Z1780 107),(R Z2908 u116 116),(R Z4164 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1156 71),(R (R Z2143 u58 58) u170 170),Z3602⟩,⟨Z442,Z1378,Z2382,Z3957⟩,⟨(R u6 Z647 6),(R u96 Z1566 96),(R Z2751 u125 125),(R Z4057 u51 51)⟩,⟨Z933,(R Z1874 u5 5),(R u121 (R u107 Z3041 107) 121),Z933⟩⟩,⟨⟨(R u70 Z273 70),(R u57 Z1229 57),(R u107 (R Z2222 u105 105) 107),Z3896⟩,⟨Z480,(R (R Z1450 u61 61) u157 157),(R (R (R u48 Z2460 48) u64 64) u176 176),(R Z3981 u20 20)⟩,⟨(R u7 Z700 7),(R u96 Z1628 96),(R Z2801 u114 114),Z4081⟩,⟨(R Z1003 u116 116),(R u6 Z1925 6),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z1003 u116 116)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1291 u58 58) u154 154),Z2304,(R Z3915 u36 36)⟩,⟨(R Z551 u140 140),Z1500,(R u50 Z2547 50),Z4006⟩,⟨(R u96 Z771 96),(R u65 Z1682 65),Z2841,(R Z4119 u56 56)⟩,⟨(R u6 Z1063 6),(R u7 Z1974 7),Z3317,(R u6 Z1063 6)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1126 7),(R Z2061 u112 112),Z3424⟩,⟨(R u65 Z396 65),(R (R Z1348 u59 59) u155 155),Z2346,Z3943⟩,⟨(R Z602 u5 5),Z1534,Z2713,(R Z4037 u20 20)⟩,⟨Z876,Z1795,(R u57 Z2926 57),Z876⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1196,(R (R Z2164 u105 105) u122 122),Z3661⟩,⟨Z453,(R u96 Z1402 96),(R u107 Z2419 107),(R Z3967 u51 51)⟩,⟨(R u70 Z664 70),Z1573,Z2761,Z4062⟩,⟨Z945,Z1884,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z945⟩⟩,⟨⟨(R u70 Z278 70),(R u121 Z1246 121),(R u60 Z2239 60),Z3901⟩,⟨Z503,Z1462,(R u57 (R u50 Z2496 50) 57),Z3985⟩,⟨(R u71 Z720 71),(R u96 Z1635 96),Z2806,Z4088⟩,⟨(R Z1027 u5 5),(R u70 Z1941 70),Z3247,(R Z1027 u5 5)⟩⟩,⟨⟨Z315,(R (R Z1295 u58 58) u154 154),(R (R Z2325 u105 105) u125 125),Z3921⟩,⟨Z555,(R u96 Z1509 96),(R u52 (R u50 Z2554 50) 52),Z4014⟩,⟨(R u1 Z798 1),(R u50 Z1710 50),Z2846,Z4135⟩,⟨(R u6 Z1076 6),(R u71 Z1993 71),Z3321,(R u6 Z1076 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u70 Z1095 70),(R u71 Z2002 71),Z3375⟩,⟨(R u71 (R u70 Z343 70) 71),Z1312,(R u48 Z2330 48),Z3930⟩,⟨Z566,Z1514,Z2638,Z4021⟩,⟨(R u65 Z828 65),(R Z1742 u114 114),Z2856,(R (R Z4154 u51 51) u56 56)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u71 Z1144 71),(R u57 Z2083 57),Z3472⟩,⟨(R Z417 u105 105),Z1369,Z2363,Z3948⟩,⟨Z619,Z1553,Z2727,(R Z4046 u20 20)⟩,⟨(R (R Z921 u20 20) u51 51),(R Z1848 u116 116),(R u121 Z2943 121),(R (R Z921 u20 20) u51 51)⟩⟩,⟨⟨Z189,(R u96 Z1207 96),(R u107 Z2206 107),Z3820⟩,⟨Z463,Z1409,(R u107 Z2425 107),(R Z3972 u56 56)⟩,⟨(R u70 Z676 70),Z1586,Z2782,(R Z4071 u51 51)⟩,⟨Z980,(R Z1901 u69 69),(R Z3208 u125 125),Z980⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z1257 121),Z2264,(R Z3906 u20 20)⟩,⟨(R u107 Z513 107),(R Z1479 u125 125),(R u121 Z2528 121),Z3993⟩,⟨(R u71 Z729 71),Z1640,Z2834,(R Z4108 u36 36)⟩,⟨Z1041,(R u70 Z1950 70),(R Z3261 u125 125),Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u70 Z1102 70),Z2011,Z3384⟩,⟨(R u1 Z370 1),(R Z1320 u122 122),Z2334,Z3936⟩,⟨Z576,(R u96 Z1519 96),(R Z2642 u116 116),(R Z4028 u56 56)⟩,⟨(R u65 Z837 65),Z1775,Z2888,Z4160⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u71 Z1152 71),(R (R Z2138 u58 58) u170 170),Z3521⟩,⟨Z433,Z1373,(R Z2377 u112 112),Z3952⟩,⟨(R Z628 u69 69),(R u96 Z1563 96),(R Z2747 u125 125),(R Z4051 u36 36)⟩,⟨Z928,Z1852,(R u121 Z3038 121),Z928⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z1223 57),(R u107 (R Z2218 u105 105) 107),Z3854⟩,⟨Z471,(R u96 Z1418 96),(R (R (R u48 Z2456 48) u64 64) u176 176),Z3978⟩,⟨Z686,(R u96 Z1622 96),Z2793,Z4076⟩,⟨(R Z1000 u116 116),(R u6 Z1912 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R Z1000 u116 116)⟩⟩,⟨⟨(R u71 Z308 71),Z1263,(R (R Z2297 u61 61) u173 173),Z3910⟩,⟨Z527,Z1490,(R Z2537 u114 114),(R Z4003 u51 51)⟩,⟨(R u48 Z752 48),(R u65 Z1673 65),Z2838,Z4114⟩,⟨(R Z1051 u69 69),(R u7 Z1962 7),(R u96 Z3299 96),(R Z1051 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1118 7),Z2043,Z3390⟩,⟨(R u1 Z379 1),(R (R Z1345 u59 59) u155 155),(R u48 Z2342 48),Z3940⟩,⟨Z580,Z1525,Z2646,(R Z4033 u20 20)⟩,⟨(R u50 Z863 50),(R u107 Z1783 107),Z2909,Z4167⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1158,Z2154,Z3608⟩,⟨Z443,(R u60 Z1379 60),(R u48 Z2385 48),Z3958⟩,⟨(R u6 Z650 6),(R u96 Z1567 96),(R Z2752 u125 125),Z4058⟩,⟨Z937,Z1879,Z3158,Z937⟩⟩,⟨⟨(R u70 Z274 70),(R u57 Z1231 57),Z2223,Z3897⟩,⟨(R Z496 u43 43),(R (R Z1451 u61 61) u157 157),(R (R (R u48 Z2461 48) u64 64) u176 176),(R Z3982 u20 20)⟩,⟨(R u7 Z704 7),(R u96 Z1629 96),(R Z2802 u114 114),(R Z4084 u51 51)⟩,⟨Z1004,(R u70 Z1935 70),Z3242,Z1004⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1292 u58 58) u154 154),Z2306,(R Z3916 u36 36)⟩,⟨(R Z552 u140 140),(R Z1502 u32 32),(R u50 Z2548 50),(R Z4007 u56 56)⟩,⟨(R u96 Z777 96),(R Z1687 u105 105),Z2843,Z4121⟩,⟨(R u6 Z1065 6),(R u7 Z1978 7),Z3318,(R u6 Z1065 6)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1129 7),(R u57 Z2070 57),Z3425⟩,⟨(R u65 Z399 65),Z1353,Z2348,Z3944⟩,⟨Z609,Z1547,(R (R Z2721 u61 61) u181 181),(R Z4039 u20 20)⟩,⟨Z882,Z1832,(R u57 Z2928 57),Z882⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1198 96),(R (R Z2166 u105 105) u122 122),Z3689⟩,⟨Z454,Z1403,(R u107 Z2420 107),(R Z3968 u51 51)⟩,⟨(R u70 Z667 70),Z1575,Z2762,Z4063⟩,⟨Z947,Z1886,Z3198,Z947⟩⟩,⟨⟨(R u70 Z279 70),(R u121 Z1249 121),(R u60 (R u48 Z2242 48) 60),Z3902⟩,⟨(R u107 Z504 107),Z1468,(R u57 (R u50 Z2497 50) 57),Z3986⟩,⟨(R u71 Z721 71),(R u96 Z1636 96),Z2820,Z4089⟩,⟨Z1032,(R u70 Z1944 70),Z3254,Z1032⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1296,(R Z2326 u125 125),Z3922⟩,⟨Z558,(R u96 Z1510 96),(R u50 Z2560 50),(R Z4015 u20 20)⟩,⟨(R u1 Z811 1),(R Z1715 u36 36),Z2847,(R Z4136 u56 56)⟩,⟨(R u6 Z1077 6),(R u71 Z1994 71),Z3328,(R u6 Z1077 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u70 Z1097 70),(R u71 Z2003 71),Z3376⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1317 u122 122),(R u48 Z2331 48),(R Z3931 u56 56)⟩,⟨Z569,Z1516,Z2639,Z4023⟩,⟨(R u65 Z830 65),(R Z1744 u114 114),Z2857,(R Z4156 u51 51)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u71 Z1146 71),(R Z2086 u43 43),Z3500⟩,⟨Z421,Z1370,Z2365,Z3949⟩,⟨Z622,(R Z1555 u32 32),Z2729,(R Z4047 u20 20)⟩,⟨(R (R Z923 u20 20) u51 51),(R Z1849 u116 116),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R (R Z923 u20 20) u51 51)⟩⟩,⟨⟨(R u6 Z255 6),Z1212,(R u107 Z2214 107),Z3823⟩,⟨Z466,(R u96 Z1412 96),(R u107 Z2427 107),Z3975⟩,⟨(R u70 Z677 70),(R u96 Z1614 96),Z2783,Z4072⟩,⟨Z989,(R Z1902 u69 69),(R (R Z3209 u122 122) u125 125),Z989⟩⟩,⟨⟨(R u71 Z301 71),(R u121 Z1258 121),(R (R Z2275 u112 112) u124 124),Z3907⟩,⟨(R u107 Z516 107),(R Z1480 u125 125),(R u121 Z2529 121),Z3994⟩,⟨(R u71 Z730 71),(R u1 Z1647 1),Z2835,(R (R Z4109 u36 36) u56 56)⟩,⟨Z1043,(R u70 Z1951 70),(R Z3263 u125 125),Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u70 Z1103 70),(R (R Z2034 u36 36) u56 56),Z3385⟩,⟨(R u1 Z373 1),(R Z1321 u122 122),Z2335,Z3937⟩,⟨Z577,(R u96 Z1520 96),(R Z2643 u116 116),Z4030⟩,⟨Z840,(R u107 Z1777 107),(R Z2906 u116 116),Z4161⟩⟩,⟨⟨Z88,(R u71 Z1153 71),(R (R Z2140 u58 58) u170 170),Z3524⟩,⟨Z437,Z1374,(R Z2379 u112 112),(R Z3955 u36 36)⟩,⟨(R Z630 u69 69),(R u96 Z1564 96),(R Z2748 u125 125),Z4052⟩,⟨Z929,Z1860,(R u121 (R u107 Z3039 107) 121),Z929⟩⟩,⟨⟨(R u70 Z271 70),(R u57 Z1225 57),(R u107 (R Z2219 u105 105) 107),Z3866⟩,⟨Z474,Z1428,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3979⟩,⟨(R u7 Z694 7),(R u96 Z1626 96),Z2794,(R Z4078 u36 36)⟩,⟨(R Z1001 u116 116),(R u6 Z1921 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R Z1001 u116 116)⟩⟩,⟨⟨(R u71 Z309 71),Z1269,(R (R Z2299 u61 61) u173 173),Z3911⟩,⟨Z528,Z1491,(R u52 (R u50 Z2542 50) 52),(R Z4004 u51 51)⟩,⟨(R Z760 u32 32),(R u65 Z1676 65),Z2839,(R Z4117 u51 51)⟩,⟨(R Z1053 u69 69),(R u7 Z1967 7),(R u96 Z3305 96),(R Z1053 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1122 7),Z2049,Z3415⟩,⟨(R u1 Z383 1),(R (R Z1346 u59 59) u155 155),(R u48 Z2343 48),Z3941⟩,⟨Z596,Z1526,Z2700,(R Z4034 u20 20)⟩,⟨Z872,(R u107 Z1786 107),(R Z2910 u116 116),Z872⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z1191 96),Z2156,Z3610⟩,⟨Z450,(R u60 Z1385 60),(R u48 Z2390 48),Z3961⟩,⟨(R u6 Z651 6),(R u96 Z1569 96),Z2753,(R Z4059 u56 56)⟩,⟨Z939,Z1880,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z939⟩⟩,⟨⟨(R u70 Z276 70),(R u57 Z1232 57),(R u60 (R u48 Z2235 48) 60),Z3898⟩,⟨(R Z500 u43 43),(R (R Z1453 u61 61) u157 157),Z2488,Z3983⟩,⟨(R u71 Z714 71),(R u96 Z1632 96),(R Z2804 u114 114),Z4085⟩,⟨Z1022,(R u70 Z1938 70),Z3245,Z1022⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1293 u58 58) u154 154),Z2311,Z3917⟩,⟨(R Z553 u140 140),(R Z1505 u32 32),(R u50 Z2551 50),(R Z4008 u56 56)⟩,⟨(R Z787 u112 112),Z1693,Z2844,Z4122⟩,⟨(R u6 Z1067 6),(R u71 Z1988 71),Z3319,(R u6 Z1067 6)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u7 Z1130 7),(R u57 Z2072 57),Z3427⟩,⟨(R u65 Z405 65),Z1362,Z2360,(R Z3945 u20 20)⟩,⟨Z610,Z1549,(R (R Z2722 u61 61) u181 181),(R (R Z4042 u20 20) u51 51)⟩,⟨(R Z894 u114 114),Z1836,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R Z894 u114 114)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u96 Z1200 96),(R (R Z2167 u105 105) u122 122),Z3690⟩,⟨Z457,Z1404,(R u107 Z2421 107),Z3969⟩,⟨(R u70 Z668 70),Z1576,(R u50 Z2770 50),(R Z4065 u36 36)⟩,⟨Z950,Z1889,(R (R Z3205 u122 122) u125 125),Z950⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z1251 121),(R u107 Z2251 107),Z3903⟩,⟨Z506,(R Z1476 u125 125),(R u57 Z2505 57),Z3988⟩,⟨(R u71 Z723 71),(R u96 Z1637 96),Z2821,(R Z4102 u36 36)⟩,⟨Z1035,(R u70 Z1946 70),(R Z3258 u125 125),Z1035⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1300,(R (R Z2327 u105 105) u125 125),(R Z3927 u51 51)⟩,⟨Z560,(R u96 Z1511 96),(R (R (R u50 Z2566 50) u58 58) u178 178),Z4016⟩,⟨(R Z814 u145 145),Z1720,Z2849,Z4138⟩,⟨(R u70 Z1089 70),(R u71 Z1997 71),Z3353,(R u70 Z1089 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438090 ok2438090)

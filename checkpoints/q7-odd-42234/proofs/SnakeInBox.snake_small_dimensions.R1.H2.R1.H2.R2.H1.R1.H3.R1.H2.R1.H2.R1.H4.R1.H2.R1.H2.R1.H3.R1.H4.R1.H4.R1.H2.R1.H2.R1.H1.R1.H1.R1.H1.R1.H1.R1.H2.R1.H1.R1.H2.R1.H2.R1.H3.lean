import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1657386792527724592) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 3473789) (lf 15235063971) (lf 15235063971)) (lf 103916399665325) (lf 16711885015)) (node (node (lf 1433745) (lf 1153061708313116862) (lf 1433745) (lf 1433745)) (node (lf 101716168335497) (lf 15301927012) (lf 101716168335497) (lf 101716168335497)) (lf 14161584323) (lf 6376087583)) (node (node (lf 47830433718291) (lf 3277089) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 138549740404776) (lf 11745452199) (lf 11745452199)) (lf 50032947060803) (lf 1062977070778040516)) (node (node (lf 981886983952621714) (lf 3211601) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228276263) (lf 139654083887216) (lf 4228276263) (lf 4228276263)) (lf 16174948557) (lf 68726792429645))) (node (node (node (lf 1089541) (lf 9445818464106941382832) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 1187973) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 8523341883) (lf 122610379350219)) (node (node (lf 1450129) (lf 3219847) (lf 1450129) (lf 1450129)) (node (lf 1342097980676988962) (lf 11275477032) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14295802051) (lf 140202699579599)) (node (node (lf 1253401) (lf 3195179) (lf 1253401) (lf 1253401)) (node (lf 11879702697) (lf 125356808634426) (lf 11879702697) (lf 11879702697)) (lf 5436448843) (lf 127008828350631)) (node (node (lf 14832378013) (lf 3440987) (lf 14832378013) (lf 14832378013)) (lf 12416622745) (lf 14698602707) (lf 139104396091565))) (node (node (node (lf 1368199) (lf 140754200232120) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 15301910628) (lf 1368103) (lf 1368103)) (lf 17248542909) (lf 6241869901)) (node (node (lf 12013723795) (lf 3178765) (lf 12013723795) (lf 12013723795)) (node (lf 3020251173) (lf 1917073) (lf 3020251173) (lf 3020251173)) (lf 14430036163) (lf 6913040483)) (node (node (lf 101715094462601) (lf 3408183) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840803) (lf 119861129461846) (lf 3959840803) (lf 3959840803)) (lf 14832738501) (lf 15638257833)) (node (node (lf 86441664369572614550798358) (lf 3539301) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584834534455803985946) (lf 119311307530389) (lf 69826438291503))) (node (node (node (lf 1286277) (lf 139104060407996) (lf 1286277) (lf 1286277)) (node (lf 1035920284480454790) (lf 1187975) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1153025970829459632) (lf 121510733455565)) (node (node (lf 86321931657363) (lf 3277077) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906349229) (lf 126454038577176) (lf 15906349229) (lf 15906349229)) (lf 14027382921) (lf 1876069)) (node (node (lf 50031738707987) (lf 3547567) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363446580124630417428) (lf 15705342052) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448519) (lf 130307900137643)) (node (node (lf 10805829789) (lf 3482023) (lf 10805829789) (lf 10805829789)) (lf 846779546229620890) (lf 1540282755446358038) (lf 140203773452495)))) (node (node (node (node (lf 548899) (lf 132507192107185) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 3383707) (lf 12013887651) (lf 12013887651)) (lf 139100906021021) (lf 14564368537)) (node (node (lf 1695879) (lf 17249067261) (lf 1695879) (lf 1695879)) (node (lf 128104984289445) (lf 1917063) (lf 128104984289445) (lf 128104984289445)) (lf 15235342531) (lf 8523604047)) (node (node (lf 47830836371475) (lf 3178789) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452263) (lf 117659824472116) (lf 16040452263) (lf 16040452263)) (lf 129206509478091) (lf 1062977070777794724)) (node (node (lf 4093878299) (lf 3424597) (lf 4093878299) (lf 4093878299)) (lf 1396149973103820838) (lf 6107603027) (lf 139104396091627))) (node (node (node (lf 565253) (lf 679987) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 11275378728) (lf 99517413499043) (lf 99517413499043)) (lf 8523341855) (lf 121510733373595)) (node (node (lf 1812111379) (lf 3293443) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 12483436602) (lf 102815948431523) (lf 102815948431523)) (lf 125908377182403) (lf 1144036915530088606)) (node (node (lf 18143619751945) (lf 3522863) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833321) (lf 16644522042) (lf 132503030833321) (lf 132503030833321)) (lf 6241787981) (lf 1044962122311188646)) (node (node (lf 8117414157133615939732) (lf 3375457) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 14698569875) (lf 9298240007368016167084))) (node (node (node (lf 9740061023700435124228) (lf 2072701) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154452519) (lf 1917061) (lf 3154452519) (lf 3154452519)) (lf 17248542897) (lf 68725718605909)) (node (node (lf 7748434236364146507923) (lf 3293453) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315267629) (lf 2031761) (lf 7315267629) (lf 7315267629)) (lf 15503909063) (lf 6913024035)) (node (node (lf 101715094446217) (lf 3522871) (lf 101715094446217) (lf 101715094446217)) (node (lf 12148170899) (lf 131955757547606) (lf 12148170899) (lf 12148170899)) (lf 1695823) (lf 16712016101)) (node (node (lf 14966595743) (lf 3457383) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 119311307415701) (lf 132507192090831))) (node (node (node (lf 1679517) (lf 210015244632158) (lf 1679517) (lf 1679517)) (node (lf 26940786663461) (lf 11275395112) (lf 26940786663461) (lf 26940786663461)) (lf 1153024871049330848) (lf 139103053766813)) (node (node (lf 117108525670547) (lf 3375385) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 138548666662936) (lf 4228259887) (lf 4228259887)) (lf 15638077637) (lf 59930162274341)) (node (node (lf 102815008792731) (lf 3293509) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996995749) (lf 139653278580836) (lf 103915996995749) (lf 103915996995749)) (lf 14966972619) (lf 129207851638955)) (node (node (lf 1335331) (lf 3424627) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 122610110881991) (lf 8855513644349823500462)))) (node (node (node (node (lf 1597573) (lf 141303419347177) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 3506559) (lf 29139809902627) (lf 29139809902627)) (lf 16980091053) (lf 1794139)) (node (node (lf 927837191354318982) (lf 141304224751857) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 2031751) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 69825364451407)) (node (node (lf 87421443301523) (lf 3211559) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695688745) (lf 15704948788) (lf 62125695688745) (lf 62125695688745)) (lf 120410416439491) (lf 1612349146651181126)) (node (node (lf 6241361941) (lf 3359063) (lf 6241361941) (lf 6241361941)) (lf 1396149972701069334) (lf 5839151171) (lf 130307900350669))) (node (node (node (lf 1613957) (lf 1728691) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 12483338298) (lf 125905692598437) (lf 125905692598437)) (lf 17114325179) (lf 120410684874907)) (node (node (lf 3422773267) (lf 3449251) (lf 3422773267) (lf 3422773267)) (node (lf 129204361715875) (lf 14362484822) (lf 129204361715875) (lf 129204361715875)) (lf 125908377247941) (lf 6376103969)) (node (node (lf 10330428900450345598984) (lf 3309873) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466419) (lf 119860995244116) (lf 1466419) (lf 1466419)) (lf 7315628109) (lf 136904835916005)) (node (node (lf 4228128799) (lf 3490145) (lf 4228128799) (lf 4228128799)) (lf 136901614182553) (lf 51132995624981) (lf 9298240007367613317292))) (node (node (node (lf 368657) (lf 1711436585126035516) (lf 368657) (lf 368657)) (node (lf 6912532515) (lf 2031749) (lf 6912532515) (lf 6912532515)) (lf 17248526521) (lf 6241820749)) (node (node (lf 46731190509587) (lf 3244303) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686315) (lf 17046839422) (lf 11879686315) (lf 11879686315)) (lf 127008023109831) (lf 15369789635)) (node (node (lf 7969822190145161576596) (lf 3391803) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 125358956118106) (lf 1482805) (lf 1482805)) (lf 7449747535) (lf 136905372803241)) (node (node (lf 12819095703) (lf 3211631) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 972894631594852500) (lf 132507192058031))) (node (node (node (lf 385041) (lf 1720444884026638398) (lf 385041) (lf 385041)) (node (lf 10920688686960707141640) (lf 12483354682) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5570601027) (lf 995415378645057692)) (node (node (lf 117110136316053) (lf 3522841) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 116559507521576) (lf 7449468971) (lf 7449468971)) (lf 15638143185) (lf 13134568224772871192612)) (node (node (lf 120409073885339) (lf 3227975) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 138553901154406) (lf 103915996881045) (lf 103915996881045)) (lf 16040845519) (lf 1062978719843958954)) (node (node (lf 6644080675) (lf 3252619) (lf 6644080675) (lf 6644080675)) (lf 68723570810925) (lf 999917878962176198) (lf 1974385)))) (node (node (node (node (lf 1335443) (lf 9445818464107210014928) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 1089543) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 12765570287955624935450)) (node (node (lf 401425) (lf 1157564759124410608) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 17046757502) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042086981) (lf 140202699612375)) (node (node (lf 711652314142883974) (lf 3424553) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11216124826914660876304) (lf 139650057355316) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 981897982156300482) (lf 13208364209366475784230)) (node (node (lf 12684861595) (lf 3490135) (lf 12684861595) (lf 12684861595)) (lf 3825541145) (lf 14430150867) (lf 139104396091621))) (node (node (node (lf 319495) (lf 141303956054201) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 14362386518) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866527) (lf 990912328639266970)) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 15302008932) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687948871) (lf 1585318752055590944)) (node (node (lf 101715094462613) (lf 3473717) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187603) (lf 131955623329876) (lf 3557187603) (lf 3557187603)) (lf 15906480331) (lf 16175145191)) (node (node (lf 6375596059) (lf 3391845) (lf 6375596059) (lf 6375596059)) (lf 33539064487963) (lf 1531274456545771540) (lf 62129856897071))) (node (node (node (lf 9887797121271134814212) (lf 139104127525053) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127004935774371) (lf 17046741118) (lf 127004935774371) (lf 127004935774371)) (lf 12416589985) (lf 8389369885)) (node (node (lf 46732801155093) (lf 3391763) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 116558433779736) (lf 11879686309) (lf 11879686309)) (lf 15637995717) (lf 15504007331)) (node (node (lf 1269787) (lf 3277117) (lf 1269787) (lf 1269787)) (node (lf 33538930286629) (lf 16644784218) (lf 33538930286629) (lf 33538930286629)) (lf 6375989319) (lf 131407546245347)) (node (node (lf 1318945) (lf 3375473) (lf 1318945) (lf 1318945)) (lf 102816351084699) (lf 52232641470535) (lf 131407411994831))) (node (node (node (lf 647199) (lf 140203773386943) (lf 647199) (lf 647199)) (node (lf 97318121824421) (lf 14362402902) (lf 97318121824421) (lf 97318121824421)) (lf 6644359235) (lf 1826911)) (node (node (lf 7822230220957683957892) (lf 3277083) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91277957943850287122169894) (lf 126455112319016) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1044953874094915720) (lf 130307766132933)) (node (node (lf 120409073868947) (lf 3244363) (lf 120409073868947) (lf 120409073868947)) (node (lf 846776247694688404) (lf 16913350780) (lf 846776247694688404) (lf 846776247694688404)) (lf 7583965261) (lf 62129722662989)) (node (node (lf 87650737709102135901454371) (lf 3375485) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12685107381) (lf 999917328870719638) (lf 1657386792662171696))))) (node (node (node (node (node (lf 155655) (lf 132507192107241) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 3506557) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 14564384921)) (node (node (lf 1695889) (lf 140203706269886) (lf 1695889) (lf 1695889)) (node (lf 128105521160359) (lf 15435874311) (lf 128105521160359) (lf 128105521160359)) (lf 15235326147) (lf 6376054863)) (node (node (lf 2080579607) (lf 3326241) (lf 2080579607) (lf 2080579607)) (node (lf 12819226795) (lf 139649252048936) (lf 12819226795) (lf 12819226795)) (lf 1486230763086635074) (lf 1062977070778040484)) (node (node (lf 1286173) (lf 3342673) (lf 1286173) (lf 1286173)) (node (lf 4228276247) (lf 16913465468) (lf 4228276247) (lf 4228276247)) (lf 1080978823360118928) (lf 68726792429613))) (node (node (node (lf 73733) (lf 9445818463007429755056) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 10200743941) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705583) (lf 122610379350171)) (node (node (lf 1712273) (lf 3227907) (lf 1712273) (lf 1712273)) (node (lf 1342104577880981547) (lf 12080021521) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 15369543875) (lf 140202699579551)) (node (node (lf 18143619768341) (lf 3244331) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849705) (lf 126456320278586) (lf 132503030849705) (lf 132503030849705)) (lf 5167996997) (lf 131407143297191)) (node (node (lf 12684861589) (lf 3490139) (lf 12684861589) (lf 12684861589)) (lf 16711622837) (lf 14430134467) (lf 139104127590605))) (node (node (node (lf 1630343) (lf 136904768684216) (lf 1630343) (lf 1630343)) (node (lf 25841275035683) (lf 15435874309) (lf 25841275035683) (lf 25841275035683)) (lf 12819308721) (lf 8389369947)) (node (node (lf 14161207443) (lf 3195149) (lf 14161207443) (lf 14161207443)) (node (lf 7315234859) (lf 16107044881) (lf 7315234859) (lf 7315234859)) (lf 15503777987) (lf 6778806339)) (node (node (lf 119309428007063) (lf 3424567) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959840787) (lf 125358687682646) (lf 3959840787) (lf 3959840787)) (lf 15906480325) (lf 136905372803301)) (node (node (lf 10805829787) (lf 3359079) (lf 10805829787) (lf 10805829787)) (lf 11584825526706189451290) (lf 121510330785941) (lf 13503521126143398363182))) (node (node (node (lf 1417349) (lf 1153060608667254972) (lf 1417349) (lf 1417349)) (node (lf 1035923583082487942) (lf 10200743943) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1153025970829459616) (lf 139103053766869)) (node (node (lf 99516071190675) (lf 3211543) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 15704719384) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15638143175) (lf 59930162520133)) (node (node (lf 10404224882845128286226) (lf 3178821) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464594523139899412) (lf 131956697071716) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966989007) (lf 131407411962059)) (node (node (lf 10805829785) (lf 3506545) (lf 10805829785) (lf 10805829785)) (lf 855786745484361882) (lf 1540278906820018198) (lf 140203773452463)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419363561) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 3408255) (lf 15235113123) (lf 15235113123)) (lf 12685058221) (lf 136903762026649)) (node (node (lf 1433759) (lf 141304358969585) (lf 1433759) (lf 1433759)) (node (lf 101716168319113) (lf 16107044871) (lf 101716168319113) (lf 101716168319113)) (lf 14161633475) (lf 8523603999)) (node (node (lf 5838659603) (lf 3227941) (lf 5838659603) (lf 5838659603)) (node (lf 16040583343) (lf 119858847760436) (lf 16040583343) (lf 16040583343)) (lf 120410282221763) (lf 1892455)) (node (node (lf 2214830101) (lf 3473749) (lf 2214830101) (lf 2214830101)) (lf 1396149973103820822) (lf 5704933443) (lf 132507057873101))) (node (node (node (lf 1122437) (lf 203416228479026) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 12080021509) (lf 125905692565667) (lf 125905692565667)) (lf 11732696719070832476190) (lf 122610245066955)) (node (node (lf 3422724115) (lf 3326211) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 14227767313) (lf 129204227498147) (lf 129204227498147)) (lf 14295867589) (lf 1144036915530023070)) (node (node (lf 31338296188949) (lf 3178801) (lf 31338296188949) (lf 31338296188949)) (node (lf 16174686381) (lf 138550948364346) (lf 16174686381) (lf 16174686381)) (lf 7315529805) (lf 1071984270166769830)) (node (node (lf 1302559) (lf 3408225) (lf 1302559) (lf 1302559)) (lf 12416524441) (lf 8043744303020015894674) (lf 8855504637150434525356))) (node (node (node (lf 11342651529) (lf 208915598770268) (lf 11342651529) (lf 11342651529)) (node (lf 56628003282983) (lf 16107044869) (lf 56628003282983) (lf 56628003282983)) (lf 17248542881) (lf 51133398294557)) (node (node (lf 1220629) (lf 3326221) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 16912449553) (lf 4094009381) (lf 4094009381)) (lf 118211393151171) (lf 13060754226330580041762)) (node (node (lf 119309428007061) (lf 3211577) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550824099) (lf 16644751446) (lf 12550824099) (lf 12550824099)) (lf 5436465227) (lf 136904835899561)) (node (node (lf 10671579287) (lf 3539303) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 121510330671253) (lf 132507192090799))) (node (node (node (lf 1679533) (lf 210015244632126) (lf 1679533) (lf 1679533)) (node (lf 31338833174565) (lf 12080021511) (lf 31338833174565) (lf 31338833174565)) (lf 1597507) (lf 139103053717709)) (node (node (lf 117110136283283) (lf 3408153) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 139648178307096) (lf 7449485359) (lf 7449485359)) (lf 15638143173) (lf 1603340847750594628)) (node (node (lf 120407194837147) (lf 3342661) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996995733) (lf 15705358438) (lf 103915996995733) (lf 103915996995733)) (lf 16040714443) (lf 1071986469458690250)) (node (node (lf 2617548835) (lf 3473779) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 122610110881943) (lf 9372026984762365821102)))) (node (node (node (node (lf 1204359) (lf 132507057856689) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 3539327) (lf 55528088969251) (lf 55528088969251)) (lf 16980091037) (lf 51133398278171)) (node (node (lf 1187857) (lf 17249050873) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 16912449543) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734412128323) (lf 69825364418639)) (node (node (lf 118207768879251) (lf 3227943) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 131953475846196) (lf 62125695672361) (lf 62125695672361)) (lf 129206509461699) (lf 1612349146651181094)) (node (node (lf 6241624093) (lf 3408215) (lf 6241624093) (lf 6241624093)) (lf 1515577) (lf 5839151123) (lf 130307900350637))) (node (node (node (lf 1105927) (lf 15168323762) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 14227767301) (lf 125906229469349) (lf 125906229469349)) (lf 17114325167) (lf 999920078253867210)) (node (node (lf 5570256915) (lf 3482023) (lf 5570256915) (lf 5570256915)) (node (lf 129205167055019) (lf 14630469649) (lf 129205167055019) (lf 129205167055019)) (lf 8412670172895966150788) (lf 6241787937)) (node (node (lf 10330428900450345582600) (lf 3375413) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 434227) (lf 125358553464916) (lf 434227) (lf 434227)) (lf 14027432139) (lf 15638257893)) (node (node (lf 6375612447) (lf 3514795) (lf 6375612447) (lf 6375612447)) (lf 1116994424494424216) (lf 46734814781461) (lf 1957999))) (node (node (node (lf 630801) (lf 1711436585126035516) (lf 630801) (lf 630801)) (node (lf 6912598055) (lf 16912449541) (lf 6912598055) (lf 6912598055)) (lf 12685025441) (lf 8389369941)) (node (node (lf 46732801122323) (lf 3260687) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611234469) (lf 92369177608216) (lf 11611234469) (lf 11611234469)) (lf 8486466157489704943750) (lf 15369789603)) (node (node (lf 7969822186296669536392) (lf 3440955) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661834789) (lf 126458467762266) (lf 33538661834789) (lf 33538661834789)) (lf 5302214727) (lf 16175145129)) (node (node (lf 14966579351) (lf 3285391) (lf 14966579351) (lf 14966579351)) (lf 105015911276715) (lf 990909030104334484) (lf 140203907735759))) (node (node (node (lf 647185) (lf 1720444884026638398) (lf 647185) (lf 647185)) (node (lf 10920724715757726105608) (lf 14227767303) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6644342851) (lf 1135028616763703452)) (node (node (lf 117110136348821) (lf 3162395) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 117659019165736) (lf 4228243495) (lf 4228243495)) (lf 1044953874766020804) (lf 1603340847750348836)) (node (node (lf 102815008776339) (lf 3342663) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163571364) (lf 139653412798566) (lf 846777897163571364) (lf 846777897163571364)) (lf 8781650092566125297862) (lf 1071985919098699946)) (node (node (lf 3422871587) (lf 3449251) (lf 3422871587) (lf 3422871587)) (lf 68723570810909) (lf 999917878962176150) (lf 62129856946257)))) (node (node (node (node (lf 1597587) (lf 9445818464107210014896) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 1106053) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 12765561280206010400794)) (node (node (lf 663569) (lf 3162371) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 10200743953) (lf 1400875) (lf 1400875)) (lf 11953868503918561476612) (lf 122610245099679)) (node (node (lf 963853893275631750) (lf 3457321) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 97318524526761) (lf 116560715481146) (lf 97318524526761) (lf 97318524526761)) (lf 1053955576194228418) (lf 131407277777123)) (node (node (lf 14832345243) (lf 3539287) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 14698586323) (lf 132507057823949))) (node (node (node (lf 581639) (lf 136904835801273) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 14630469637) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019321196232862) (lf 999919527894007962)) (node (node (lf 12013707411) (lf 3178761) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064430763) (lf 15435874321) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12027664488512300269574) (lf 193520355377184)) (node (node (lf 119307280507029) (lf 3506485) (lf 119307280507029) (lf 119307280507029)) (node (lf 483379) (lf 16644735060) (lf 483379) (lf 483379)) (lf 14027432133) (lf 132506789404841)) (node (node (lf 4228112407) (lf 3424613) (lf 4228112407) (lf 4228112407)) (lf 34638576115739) (lf 1531270608053633044) (lf 69826572574799))) (node (node (node (lf 1286289) (lf 140754468831452) (lf 1286289) (lf 1286289)) (node (lf 127005338443943) (lf 139271) (lf 127005338443943) (lf 127005338443943)) (lf 17248493729) (lf 68725718556749)) (node (node (lf 46732801187861) (lf 3522835) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 117657945423896) (lf 15906250925) (lf 15906250925)) (lf 13356277897) (lf 15772442819)) (node (node (lf 32437539397651) (lf 3309885) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538930286613) (lf 138553095848026) (lf 33538930286613) (lf 33538930286613)) (lf 7449731143) (lf 131407546245323)) (node (node (lf 2214846489) (lf 3408241) (lf 2214846489) (lf 2214846489)) (lf 855787295844221098) (lf 47834326425623) (lf 131407411994799))) (node (node (node (lf 647215) (lf 140754603065566) (lf 647215) (lf 647215)) (node (lf 101716168335525) (lf 14630469639) (lf 101716168335525) (lf 101716168335525)) (lf 6644392003) (lf 6376087639)) (node (node (lf 7822230220957885309060) (lf 3440927) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 15704850472) (lf 11879702699) (lf 11879702699)) (lf 1044953874766020744) (lf 130307766132901)) (node (node (lf 837756402579759250) (lf 3260747) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163456660) (lf 17047568510) (lf 846777897163456660) (lf 846777897163456660)) (lf 12396716465226540220432) (lf 62129722662957)) (node (node (lf 11208532131) (lf 3391869) (lf 11208532131) (lf 11208532131)) (lf 12685107373) (lf 14564384981) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 286739) (lf 141303419363565) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 3539325) (lf 12013854883) (lf 12013854883)) (lf 139100906021045) (lf 136903762043033)) (node (node (lf 1302663) (lf 141304359002361) (lf 1302663) (lf 1302663)) (node (lf 101716705222821) (lf 15436144742) (lf 101716705222821) (lf 101716705222821)) (lf 13624729795) (lf 8523604055)) (node (node (lf 47830836387863) (lf 3391779) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 102266661453876) (lf 16040452267) (lf 16040452267)) (lf 113813212455107) (lf 1044961022799544484)) (node (node (lf 2214830107) (lf 3375445) (lf 2214830107) (lf 2214830107)) (node (lf 3422871575) (lf 17047683198) (lf 3422871575) (lf 3422871575)) (lf 1728595) (lf 13429734148748914294828))) (node (node (node (lf 172037) (lf 811091) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 10201636888) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705567) (lf 121510733439179)) (node (node (lf 1204243) (lf 3260675) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 12080783412) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 1144036915530088654)) (node (node (lf 13745439023113) (lf 3260715) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686383) (lf 15704997946) (lf 16174686383) (lf 16174686383)) (lf 7315497035) (lf 1071984270166999238)) (node (node (lf 14832345237) (lf 3342685) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 14430134419) (lf 139104127590573))) (node (node (node (lf 1122313) (lf 1153058409375531192) (lf 1122313) (lf 1122313)) (node (lf 2751782947) (lf 15436128358) (lf 2751782947) (lf 2751782947)) (lf 17248542905) (lf 6241869853)) (node (node (lf 12013756563) (lf 3244301) (lf 12013756563) (lf 12013756563)) (node (lf 3288703013) (lf 16107315312) (lf 3288703013) (lf 3288703013)) (lf 14430101703) (lf 6778806307)) (node (node (lf 101715631349909) (lf 3473719) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550840499) (lf 126458199326806) (lf 12550840499) (lf 12550840499)) (lf 15906611405) (lf 16175145189)) (node (node (lf 10805829783) (lf 3408231) (lf 10805829783) (lf 10805829783)) (lf 11584834533905444192282) (lf 121510599237829) (lf 132507192090855))) (node (node (node (lf 1679493) (lf 2089087) (lf 1679493) (lf 1679493)) (node (lf 1035923583015338118) (lf 10201653272) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1153025970829394080) (lf 121510733455517)) (node (node (lf 117108257235091) (lf 3227927) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 131951596797976) (lf 1433647) (lf 1433647)) (lf 14564253833) (lf 59930162520101)) (node (node (lf 10404368998033204142098) (lf 3195205) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608667668) (lf 16644866148) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040730831) (lf 131407411962027)) (node (node (lf 10805813401) (lf 3359091) (lf 10805813401) (lf 10805813401)) (lf 1548349) (lf 1540282755446259734) (lf 9372026984762366017742)))) (node (node (node (node (lf 1204357) (lf 132507192074417) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 3441023) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685058205) (lf 16711884953)) (node (node (lf 1695903) (lf 17249067257) (lf 1695903) (lf 1695903)) (node (lf 128105521160357) (lf 16107233392) (lf 128105521160357) (lf 128105521160357)) (lf 15235375299) (lf 52232909938767)) (node (node (lf 5838725143) (lf 3309861) (lf 5838725143) (lf 5838725143)) (node (lf 8781505959783715651750) (lf 125356405981236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206375243971) (lf 61029808365639)) (node (node (lf 4093911069) (lf 3490133) (lf 4093911069) (lf 4093911069)) (lf 1396146674166186006) (lf 5704933395) (lf 132507057873069))) (node (node (node (lf 1220741) (lf 1859795) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 12080685108) (lf 125906229436579) (lf 125906229436579)) (lf 12819325103) (lf 122610245066907)) (node (node (lf 5570207763) (lf 3350935) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 14228267092) (lf 129205167038635) (lf 129205167038635)) (lf 15369609413) (lf 1144036915261587614)) (node (node (lf 10330428900450345598996) (lf 3211569) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16174686377) (lf 139650460008506) (lf 16174686377) (lf 16174686377)) (lf 6241755205) (lf 1071983720075411622)) (node (node (lf 2214846491) (lf 3440993) (lf 2214846491) (lf 2214846491)) (lf 16711622825) (lf 1744981) (lf 9298240007368015970476))) (node (node (node (lf 6198790635083801870468) (lf 208915598770236) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6912548903) (lf 16107217008) (lf 6912548903) (lf 6912548903)) (lf 12685090993) (lf 68725718605901)) (node (node (lf 29138736029715) (lf 3162383) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 16912621692) (lf 7315234853) (lf 7315234853)) (lf 127007486173379) (lf 15504023779)) (node (node (lf 6789122479188201341064) (lf 3309881) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824083) (lf 138552827412566) (lf 12550824083) (lf 12550824083)) (lf 5436465223) (lf 15638241449)) (node (node (lf 12819095707) (lf 3309933) (lf 12819095707) (lf 12819095707)) (lf 103916399648939) (lf 990910679573217476) (lf 140203907735783))) (node (node (node (lf 918828892453732484) (lf 210015244501054) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 22542605918217) (lf 12080701492) (lf 22542605918217) (lf 22542605918217)) (lf 4765294659) (lf 139103053717661)) (node (node (lf 99516339658901) (lf 3424537) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 98967321215016) (lf 3154468903) (lf 3154468903)) (lf 14564237449) (lf 1603340847750594596)) (node (node (lf 102814874558611) (lf 3162439) (lf 102814874558611) (lf 102814874558611)) (node (lf 99517816152213) (lf 131956831289446) (lf 99517816152213) (lf 99517816152213)) (lf 14966972615) (lf 1071986469458690218)) (node (node (lf 2885984291) (lf 3506547) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 118211661586583) (lf 9372026984762097385646)))) (node (node (node (node (lf 1335431) (lf 141303419347153) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 57349) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 12765570287955625001034)) (node (node (lf 139273) (lf 17249050865) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 16912539772) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530505150531) (lf 69825364418591)) (node (node (lf 118208171548823) (lf 3375401) (lf 118208171548823) (lf 118208171548823)) (node (lf 11215841098488869093392) (lf 16644472884) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314800843) (lf 1612345298024710182)) (node (node (lf 10805813403) (lf 3424599) (lf 10805813403) (lf 10805813403)) (lf 3825639465) (lf 6107586627) (lf 139104127639757))) (node (node (node (lf 73735) (lf 141303956185305) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 14228168788) (lf 125906229502117) (lf 125906229502117)) (lf 17114325151) (lf 999920078253867162)) (node (node (lf 82814444134824463330082835) (lf 3514795) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167022243) (lf 14630920282) (lf 129205167022243) (lf 129205167022243)) (lf 1630279) (lf 193520355475536)) (node (node (lf 88520954929301) (lf 3391797) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857203) (lf 126458065109076) (lf 3959857203) (lf 3959857203)) (lf 13758980293) (lf 128108608659625)) (node (node (lf 2080595991) (lf 3195235) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 51132995510293) (lf 69826572574823))) (node (node (node (lf 368669) (lf 141304224653533) (lf 368669) (lf 368669)) (node (lf 88859811084653856798556166) (lf 16912523388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17248526513) (lf 6241820701)) (node (node (lf 29139004497941) (lf 3293455) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 98966247473176) (lf 12684992683) (lf 12684992683)) (lf 14027382981) (lf 15772475619)) (node (node (lf 7969822190145161576584) (lf 3522875) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661834773) (lf 15705260122) (lf 33538661834773) (lf 33538661834773)) (lf 6375989323) (lf 16712016041)) (node (node (lf 14966841503) (lf 3309935) (lf 14966841503) (lf 14966841503)) (lf 105015911276699) (lf 990910679573102740) (lf 140203907735727))) (node (node (node (lf 253959) (lf 141304358887647) (lf 253959) (lf 253959)) (node (lf 10920724719606218145800) (lf 14228185172) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5033746499) (lf 1135028616763637916)) (node (node (lf 6641530511650192507012) (lf 3195163) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 119858042454056) (lf 7449468967) (lf 7449468967)) (lf 972891882010476680) (lf 130307766132963)) (node (node (lf 120407194820755) (lf 3162443) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571348) (lf 16108044400) (lf 846777897163571348) (lf 846777897163571348)) (lf 1712209) (lf 1941613)) (node (node (lf 6644097059) (lf 3187075) (lf 6644097059) (lf 6644097059)) (lf 11658617006051033448476) (lf 972895731106496662) (lf 62129856946225)))) (node (node (node (node (lf 1597603) (lf 8892402629997261095088) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 1187845) (lf 55528894341157) (lf 55528894341157)) (lf 4228341807) (lf 12765570287405265141786)) (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (node (lf 32438747504683) (lf 10201735192) (lf 32438747504683) (lf 32438747504683)) (lf 11953940561512599404548) (lf 140202699612367)) (node (node (lf 963857191877664902) (lf 3522857) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11879702701) (lf 117660227125306) (lf 11879702701) (lf 11879702701)) (lf 1053962173398221003) (lf 131407277777095)) (node (node (lf 10805813397) (lf 3359067) (lf 10805813397) (lf 10805813397)) (lf 1405154423310975000) (lf 14295916739) (lf 132507057823917))) (node (node (node (lf 1122439) (lf 140754200363224) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 14630821978) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12819341497) (lf 1810525)) (node (node (lf 14161191059) (lf 3211529) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064422562) (lf 15436226662) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12027736546106338197510) (lf 193520221159456)) (node (node (lf 88520954929289) (lf 3522869) (lf 88520954929289) (lf 88520954929289)) (node (lf 417827) (lf 138552693194836) (lf 417827) (lf 417827)) (lf 14832771277) (lf 16712016103)) (node (node (lf 6375596055) (lf 3457381) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051498) (lf 12544200348022960848916) (lf 69826572574767))) (node (node (node (lf 1417361) (lf 140754468831420) (lf 1417361) (lf 1417361)) (node (lf 127005338427555) (lf 1187847) (lf 127005338427555) (lf 127005338427555)) (lf 17248428193) (lf 68725718556701)) (node (node (lf 83417800140907063963435012) (lf 3178773) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 119856968712216) (lf 12684992677) (lf 12684992677)) (lf 14564335815) (lf 15772442787)) (node (node (lf 50031738724379) (lf 3277119) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782372) (lf 139652607492186) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449862223) (lf 131407546245291)) (node (node (lf 2214830105) (lf 3441009) (lf 2214830105) (lf 2214830105)) (lf 855787295844221082) (lf 52232641372183) (lf 140203773485263))) (node (node (node (lf 9961593105864873607174) (lf 140754603065534) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 92919941079177) (lf 14630838362) (lf 92919941079177) (lf 92919941079177)) (lf 13356277955) (lf 6376087631)) (node (node (lf 1237015) (lf 3178785) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 131952670539816) (lf 12819243183) (lf 12819243183)) (lf 1044953874766004360) (lf 128108474179749)) (node (node (lf 981871590655615122) (lf 3342667) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825623063) (lf 16644964464) (lf 3825623063) (lf 3825623063)) (lf 14027448525) (lf 68727060930637)) (node (node (lf 11476967587) (lf 3416479) (lf 11476967587) (lf 11476967587)) (lf 12685107357) (lf 136903762043093) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 548883) (lf 132507192107217) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 3359103) (lf 15235080355) (lf 15235080355)) (lf 139100906021037) (lf 16711885013)) (node (node (lf 1433735) (lf 141304359002353) (lf 1433735) (lf 1433735)) (node (lf 97318121808009) (lf 1916935) (lf 97318121808009) (lf 97318121808009)) (lf 14161600707) (lf 6376054815)) (node (node (lf 5838675991) (lf 3457315) (lf 5838675991) (lf 5838675991)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 1062975421309026468)) (node (node (lf 1946378261) (lf 3391829) (lf 1946378261) (lf 1946378261)) (node (lf 4228177943) (lf 139654889193596) (lf 4228177943) (lf 4228177943)) (lf 5839167571) (lf 132507057873125))) (node (node (node (lf 303109) (lf 811059) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 11274616837) (lf 125905424130211) (lf 125905424130211)) (lf 8523341871) (lf 121510733439131)) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 12482723857) (lf 129204361732267) (lf 129204361732267)) (lf 125907840311491) (lf 1004422578034032798)) (node (node (lf 31338296188951) (lf 3309867) (lf 31338296188951) (lf 31338296188951)) (node (lf 11879686313) (lf 131953878499386) (lf 11879686313) (lf 11879686313)) (lf 5436448837) (lf 1071984270166999206)) (node (node (lf 14832607389) (lf 3318163) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 14698569923) (lf 9298240007368016167116))) (node (node (node (lf 9739988966106397196292) (lf 1153058409375531192) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56627600613411) (lf 1916933) (lf 56627600613411) (lf 56627600613411)) (lf 12819243169) (lf 51133398294605)) (node (node (lf 14161240211) (lf 3260685) (lf 14161240211) (lf 14161240211)) (node (lf 4094042157) (lf 2031633) (lf 4094042157) (lf 4094042157)) (lf 15503843527) (lf 6913024067)) (node (node (lf 119307817394325) (lf 3506487) (lf 119307817394325) (lf 119307817394325)) (node (lf 12148170915) (lf 15705227350) (lf 12148170915) (lf 12148170915)) (lf 8707854109071898132676) (lf 132506789388457)) (node (node (lf 12819112095) (lf 3424615) (lf 12819112095) (lf 12819112095)) (lf 105016045559987) (lf 121510599237781) (lf 140203907735787))) (node (node (node (lf 1417373) (lf 69826438225983) (lf 1417373) (lf 1417373)) (node (lf 1384489) (lf 11274616839) (lf 1384489) (lf 1384489)) (lf 1153025970560958624) (lf 139103053766861)) (node (node (lf 99516339626131) (lf 3277079) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 16644243480) (lf 3288719399) (lf 3288719399)) (lf 14564335813) (lf 55531981545509)) (node (node (lf 10404369013426501156891) (lf 3227973) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 101716973740181) (lf 138553766936676) (lf 101716973740181) (lf 101716973740181)) (lf 13893198023) (lf 131407411765419)) (node (node (lf 725166411895472272) (lf 3391859) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504365) (lf 12617996332616565440534) (lf 9372026984762366017710)))) (node (node (node (node (lf 1335429) (lf 141303419363537) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 3473791) (lf 1351717) (lf 1351717)) (lf 16980091061) (lf 1117012018962530456)) (node (node (lf 1695919) (lf 17249067249) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 2031623) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8338874188302428700867) (lf 69825364451415)) (node (node (lf 84023517438318590189256710) (lf 3162407) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 126455917625396) (lf 1450033) (lf 1450033)) (lf 129207314784459) (lf 61029808136231)) (node (node (lf 4093878293) (lf 3539285) (lf 4093878293) (lf 4093878293)) (lf 1396149973103722518) (lf 6107619411) (lf 139104127639781))) (node (node (node (lf 1351813) (lf 1859763) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 12482723845) (lf 99517413531813) (lf 99517413531813)) (lf 12819325087) (lf 122610245001371)) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 14362001425) (lf 102816082649251) (lf 102816082649251)) (lf 15369674949) (lf 6376104017)) (node (node (lf 10330428896601853558792) (lf 3244337) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8855234388183685070992) (lf 117661971955796) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315497029) (lf 132506789404901)) (node (node (lf 2214846487) (lf 3473761) (lf 2214846487) (lf 2214846487)) (lf 16711622809) (lf 51132995625029) (lf 9298226494919463764140))) (node (node (node (lf 237585) (lf 208915598639164) (lf 237585) (lf 237585)) (node (lf 56628003266595) (lf 2031621) (lf 56628003266595) (lf 56628003266595)) (lf 12685090977) (lf 68725718605853)) (node (node (lf 46730922074131) (lf 3211535) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 17046683665) (lf 7315365933) (lf 7315365933)) (lf 127008023044291) (lf 15772459235)) (node (node (lf 7969714099905612644488) (lf 3359035) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 837768498751226002) (lf 139652339056726) (lf 837768498751226002) (lf 837768498751226002)) (lf 6376005711) (lf 16712081641)) (node (node (lf 14966579355) (lf 3342701) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 990910679573217428) (lf 132507192058063))) (node (node (node (lf 253969) (lf 1720444884026638398) (lf 253969) (lf 253969)) (node (lf 10920724719606218145828) (lf 12482723847) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5033730115) (lf 1135028616763703500)) (node (node (lf 117108525703317) (lf 3490073) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 102265856147496) (lf 4228243499) (lf 4228243499)) (lf 15637979273) (lf 1603336999258325028)) (node (node (lf 120407060603027) (lf 3211591) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447573) (lf 16644882534) (lf 103916265447573) (lf 103916265447573)) (lf 16040714439) (lf 1071986469458493610)) (node (node (lf 3422855203) (lf 3539315) (lf 3422855203) (lf 3422855203)) (lf 68723570860061) (lf 122609976533143) (lf 9372022478413690945710)))) (node (node (node (node (lf 1597575) (lf 141303419314353) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 1105925) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 12765570287955625000986)) (node (node (lf 270353) (lf 17249018097) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 17046683655) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042021443) (lf 122610245099727)) (node (node (lf 118208171532435) (lf 3408169) (lf 118208171532435) (lf 118208171532435)) (node (lf 11216124826914795126800) (lf 138550545711156) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 129207314768067) (lf 1612349146650951718)) (node (node (lf 10537361557) (lf 3473751) (lf 10537361557) (lf 10537361557)) (lf 3825639449) (lf 6107586579) (lf 139104127639725))) (node (node (node (lf 188423) (lf 141303956185273) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 14362001413) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866543) (lf 999920078253801626)) (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 15301640209) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687883331) (lf 193520355475488)) (node (node (lf 84122774184073) (lf 3424565) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187619) (lf 15705210964) (lf 3557187619) (lf 3557187619)) (lf 14832738507) (lf 136905372803303)) (node (node (lf 4228112411) (lf 3375461) (lf 4228112411) (lf 4228112411)) (lf 34638710399003) (lf 1531274456545771588) (lf 62129856897103))) (node (node (node (lf 630813) (lf 141304224522429) (lf 630813) (lf 630813)) (node (lf 96218610196643) (lf 17046683653) (lf 96218610196643) (lf 96218610196643)) (lf 17248526497) (lf 8389369933)) (node (node (lf 46731190542357) (lf 3326223) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218155) (lf 102264782405656) (lf 15906218155) (lf 15906218155)) (lf 14564253893) (lf 15504007363)) (node (node (lf 7969822190145161560200) (lf 3178813) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 29140480991253) (lf 131956025983066) (lf 29140480991253) (lf 29140480991253)) (lf 7449731147) (lf 9150666052579048063144)) (node (node (lf 8191210140627843104918) (lf 3342703) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 1761367) (lf 140203773485287))) (node (node (node (lf 385055) (lf 141304358756543) (lf 385055) (lf 385055)) (node (lf 10920724719606218129416) (lf 14362001415) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5570617411) (lf 1135028616360984732)) (node (node (lf 7822122132367603810436) (lf 3244315) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 125355600674856) (lf 7449600047) (lf 7449600047)) (lf 1044949476048404616) (lf 128108474425541)) (node (node (lf 120409073901723) (lf 3195211) (lf 120409073901723) (lf 120409073901723)) (node (lf 828761849185206420) (lf 2031850) (lf 828761849185206420) (lf 828761849185206420)) (lf 7583965263) (lf 68727060930661)) (node (node (lf 6644129827) (lf 3219847) (lf 6644129827) (lf 6644129827)) (lf 11658900734477227884572) (lf 999917878962077846) (lf 1657386792662171728)))) (node (node (node (node (lf 873787397950718084) (lf 9445818464107209818288) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 1089553) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341791) (lf 122610379350227)) (node (node (lf 1319057) (lf 3195139) (lf 1319057) (lf 1319057)) (node (lf 32438613270563) (lf 11274616849) (lf 32438613270563) (lf 32438613270563)) (lf 13758931139) (lf 140202699612319)) (node (node (lf 963857191810515078) (lf 3162411) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132503030849709) (lf 119859250413626) (lf 132503030849709) (lf 132503030849709)) (lf 1679437) (lf 131407277777063)) (node (node (lf 12684894365) (lf 3391835) (lf 12684894365) (lf 12684894365)) (lf 12416622761) (lf 14295916691) (lf 139104396091597))) (node (node (node (lf 1237127) (lf 140754200363192) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 15301640197) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819341473) (lf 6241869909)) (node (node (lf 10403111059) (lf 3227913) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 1916945) (lf 1417261) (lf 1417261)) (lf 13893165251) (lf 1859683)) (node (node (lf 119307817394327) (lf 3359031) (lf 119307817394327) (lf 119307817394327)) (node (lf 417811) (lf 139652204838996) (lf 417811) (lf 417811)) (lf 15906513101) (lf 136904835915945)) (node (node (lf 6375858207) (lf 3506533) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051482) (lf 1531274456545656852) (lf 69826438291535))) (node (node (node (lf 1679505) (lf 140754468700348) (lf 1679505) (lf 1679505)) (node (lf 783718705347707014) (lf 1105937) (lf 783718705347707014) (lf 783718705347707014)) (lf 855787295642878112) (lf 105181121517887267174711324)) (node (node (lf 83418980732527781374738436) (lf 3227925) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218149) (lf 125354526933016) (lf 15906218149) (lf 15906218149)) (lf 15638077639) (lf 8634112179769926238370)) (node (node (lf 50031738740763) (lf 3350935) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782356) (lf 126459138850916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448523) (lf 130307900334251)) (node (node (lf 10625473221738958618640) (lf 3457393) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844155546) (lf 1540282755446358086) (lf 140203773485231))) (node (node (node (lf 1302673) (lf 140754602934462) (lf 1302673) (lf 1302673)) (node (lf 128104447402149) (lf 15301640199) (lf 128104447402149) (lf 128104447402149)) (lf 13624713411) (lf 8523604059)) (node (node (lf 1677910035) (lf 3211553) (lf 1677910035) (lf 1677910035)) (node (lf 16040468655) (lf 16644374568) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 130307497435301)) (node (node (lf 981886983818403986) (lf 3178833) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228325399) (lf 138554572243056) (lf 4228325399) (lf 4228325399)) (lf 16174948559) (lf 68727060930605)) (node (node (lf 12013838499) (lf 3441021) (lf 12013838499) (lf 12013838499)) (lf 16980091067) (lf 119311441764505) (lf 1657386792661942320))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0c1d78a229a6330c42ef4d2f93e62652696c233052934ae5ec85de9a5328244c84cf7982a26da652c7490e7a33dc6524d278f6a26f443588b3141d33de5218cf7147d257646989d312b934962cd88329a471b3c4194d218d9e1e1c38145518a9e15421c1c383149d32f61cf8cbc98ef0e7c63b4ca3805200946514d1f868a0fe41b948d7873e0cb422f48ad80fa22b446b4383820e0e0a68ec3eb077d346e3da8d0b1a1e21a268cc58f0cf6185a66ec82f0ed933560bc863a9237290c6858a3e870728dc48d838299a3180461ec3931081246e300839310861d541cc8a26870728dc300838291d724dc1df88b112a50e0e1c18a3701fa338c515833311d622cc49c8c3c91d720f448d8cd119490e0e51b860119aa106c51b80fd0052009c01280231126225c5298a4b19ba28cc32985bf130e26244c688af116222d4475891713fe24ec099884f109607641f28777147e0e0c421845f0e960c3c13b8a268707009c01283a314560e0c1b04cdd912e292c4468a57181616642fa84b50cf2132466e8a428e431c844194cd5946e03f4449888d112e294c52b8a4b0c0200a4013802519aa28cc32985bf1312263445888b513fe24ec4258777147e1d2442183a314560ccc1b04cd59816309433c84c914861ed44368a0d1162250c4e38cd49a2f10144304cf799ee342a68ac17907c5344e3cd806c923b103c42f48b7916e247266ec7b510d2283445889c719ba1c5a66acc25096a337466a4d118f7e21a248cc9f31231343e62989b69a1b34144274d0b8052009c6254d09895e1c02683c79f1045337e3cf8cde9a0b2e5449b4d03972a2622680c7b519ff1b043884cfd8d821c5267dc6c10f6a1c4a67cc68510d933de4dc891699eb1a84679c7e110f533c6264872499df21a4676cc53135133ae2a5850299d30c1c0484bcb9796281a673c7371079339625a87108aa31544434495792ae0fda652c02700461d546524ce387462102670c9fd126930f60138025187a2102668c60119a126e64fe89b899bf1e840364cdd984a1324521824d144e333c66dc3ad108533664d988ee99af1d3c41e4cd58712209c38c4cd389561732668c83d199f09046108cce91e727d44794ccf94861d541268a26999b21b42ae886a999718f41f2885e99930d141ee48cf80fa059446788f593ee23d2663c7771821331665f89329987177c2ad886899831eec4344cbf9172281c4364cbd865a119a65dc40507b932e61b88706996f00a40128cb0996b08cc3a68702996712c40364cb18b0e16ea657c8b3123532b6415893314122792655c6971953145431d4ca78f4a01b2652c273144d328e32985be9943223464fc73f193b0eb441f4c9b9172281c4344c99875a325e3aa883e91c723d44fb88e2992b19e44344c938cd6216a648c9fd13f5323e2fe8842991b17f44204c27805200946134c8b8e62210a644c3a3107d321e300883c990b2eb44994c838eaa3162640c431174d31fe45789c498fb1d5462b4c7b8cf217ca63cc69b0bf131de196846898eb145c31d4c73916e24f2638c3ad065a0a5a637c8b9140e21aa636c41100d931763aa8c5c98d722d44c64c6991262102633c5bb18cb26f44f0898a98c70d84630c98d18bf26cc49d4c5d875a316262dc9fd130d3166300884298af0e9c4214c5597c224e2629ca09140d314634c85f8989f229c0b24c4d8c86213a625c6c10ddd312644e891f0541244e4f88912988f0ef44a7c8b9129d3116444885a9887009c0128360988313246124c3f895e13f261ec3a306c228aa61dc731107930e63c7885c986f181c41e4c358972177c2ae8710986721cc618c995185f27cc5064c2d874630ae44b883e98531324394497193e225c2346c58f0d1a12e42ef4c278b1216ea612c5990bf617d2492c40f08d1229e47c88a7124a0a82611c40f10b93086264873d0c021ca441685f4983f274c4924c1d866a0fac1ae4c1b8d8e16444154c1986660e5412683610e2a305e4998c159412270a609c54100d9304636086ec981f069c33a85370a8a1dc2606c77d0efe01625fcc53717f1302e2cc85fd0be53026091838a97ff15bc5ff4c078fc615bc0484c05856a1dca601c7c50ee530062b58bff861602425fec88b10f52fee29c863897f314e442d4bf790620f3c31a4bf5854a0f7a5f9c7d3110e21ea5f8c10d02162e7a5f7c3890e262fb64a289c993c227225f5c0cb0b712fa6060883297cf10e4351888297cb0f740ea863497c705e431a4be1916626f25efc10707152f76126838897b7041c06c85e10b722f665e5899097af15c43194bd58a8a1daa5e9c75d10ea21725e8c8af126a0d7a5e7c6d510652f3606985b8979722e44c24bc98e0e1c043a58236975f002c10e8bae978f16a42d3801e978b199c0364bc388122eaa5e0c34b069a007a5dfc76d0ee60b8429c806c977b233c5ddc059114322844614bb99136002a5dbc6db0a2e1dc25dac6db0dba007a5d9c0db1763002c5d7c059113627d44604bad941224fa5d5c7970f2a01b25d4c5150d3a18ca5d3c34507f20f725d2c42110d52e8e26485f0974314442474b9f84a2094c5cec00b00fa227c4fb88ce973722845ccc8cf00f92e5e4258b95916227fa5c9c48308fe1daa5c8c2590e512e3e116834906da007c25485d0971b08941bb4b8b81e217425c4c02d0172065c0bd807f00d9) (ReplayFast.packedGroup 6 0x28404f805d00b621a443687b30f6a106c5608abd08be1b543b98419079a20ca723c6b7109e391664889aa9c871234041807f0cc61aaa459c05b00be1a6433a848d11662b2271fc6dd180922ce44285fd107a22cc3aa8aa0916722142fe883d1c4622cc6e9c749157122ce55e8885108222cc6e98aa50436390c43e8d358d820e4c442843d10ba093419987751c7e34d47184e43954a0e4c44280a1013e21e423283e506660d72720c1590c2d374e4428ce2937b1dd442e48b3910a22cc6718aa4916724e445989bd126622e44e186c1110a028c04e821b1c621bbc3ba8491158213d46ef84b51ba538e60658e389c7f24fc4e183890e26106c3d9887c9c7b03ac1bc4e3b910e376a71cc4910ba138de6ff88329c63086c6084e1f9a6a24fa246c05f00b6123470f86990ce1387e6f38e1f158a2b04718874f159138d63b283e29c67181469f4e318f12028c0508895104538be05180a11042215440e4e2d8e6e208270fc48d1c3e379a715c7b310d138a613487f89c3f2b4433c8e1e9c4f028c04e805f144213d427d84911c361d244e18ab9096622e45c989b71c4b1dd43754e1f9592387c55e8e2381460274710c4c90e7a180427d4e1f8f6a21a450688b1138e2b2470d8601112620f270ec0d906c1386e3a4875515722a8470cc6c11c2f09343894e1591722794199882a98ff0934415871318fe279a709c3891c232834707c9f3128538365068e0b93e6271a704c78f0ed51fbe3c487ee9c071b543b54e018f122b026f3c05f00b619da246c08300fe1ab402f805b091a19da6f2c18b0d6d123603f80830d4e18846f38de50cf212345648aad1562161c31e809f013a01fc530805b144238147018019068e03e4552811f029a380454e4e03910a20fc4178ab10c7a298451084e30c1a13ac2478a9d1c06007a702c3af1c09381e02e8a2103fe08da702caad15622a746f685871c01380e2c38349154a38066e78d8c9aa326644d98946891b37944198d51091a37ee3678ac0891b22246f380a1013e37ec5648ac11076119c2348879086221642464dff8032006c36f4dfd932627f44f34d51979e2b024c3cd51130d37ee051809d1bee37e6244848309ed37de051809d0106298402f8a2109a612cc27b4ddb9bb62b025dacbb5158137d66f08a9c9bcf2b24041807f00be016c6f386ad110a19da6f3cde7108137ce1f2884e916b22d44c68dc69a5734ac6e34df184360d926f7c21b189537a625a84f49bcf379c6f28ab10cf218f4041807f00be016c3568677110a37a46f6c3a3154937ae4c888b913521ada6f4c83d155a0e4c04f809d00b628841a88bdb153a053c1d880cb01f202ec5508dc710660ccc4c688b512760d841af821b07ca2ae437a885c97b7161c5ed4de780fe2984564811d013e027403f8a61023e02dc1d781569bcb017c02d861f0ce1378e2c38de1820e17826e7c985020e22e44c885e09b13373c1af448d90b6020c040805d1b1212326efc0830102017443e887b10ba216c24683c91b130adc104820b1b121daa246c08300be1dbc3b68621091a14626eec43d1081376e05180a10f8e1e2440f4dd98f6620726ebc5870b6d375610088329ba71ecc3884dd1990a0e2a6e7cd29126537362d4817a9b970e9c41f4dc98d0a2b426e3c5870b7137160ed86ba9b87146c31d4dc1910e21726dfc6df106536f628d86389b771a144344db98b0e194c2dc8d0310a136de0838a9c9b6b0cec1c54b95972a26ea6d9c41b084211941ff8aa89b63164444e4daf849a1c526d6c58b0b1a2ec26d5c3470692007a6d4c131127e28244744da781960dda6d2c3e506e5368e442885a9b4312d427b489f93ee227a5decbbd00f9367e083838c9b3b0e9c14c4d9b81aa0d7a658c0d9196136662e383789b2f09043894d958e821c926c9c6790c69364646080589b1f10c42324d8d8c0218345588a9d18cf161c5cdc0d90b71230e5cd88c29773319c375489d913a2ee26c5c0d906bd32ae2d08caa93ab01f43e188d5134e27526c4c833091635cc312885a9b0f31543764d8588fe14d42594d838b3618d2649c8951b0631b43cf8c929b07217c42e866d19bd36063608b6f0f8a2dda6bfc84f1afb27e445c8a07174935ee060811898db104c6364d798a7e14ec3804d778fa235d612e87269ae72fe428c4d7190f621fc21a8bfe9a9713446a54d6f8a8212ca3d7c05d00be028c3d788229ad335943d187a51ad135b636687049ad735943d0879f1ad32f140368d678826217a6b2c85b10ba10445e24d638cfe2d626b0c5f309ba17e26afc1c503a211925e2c669178935763e9857f1041356e20783749ab3131c3924d57905a17426aac7390e4d354e25187049aa322bc4d586b69a9f08946a6c2570529352e3e787249a931dd43804d4784821cb26a2c42119f1350e16e806c9a831afc12087269a7f0ea44204ca58daa1c9248dca4f194a246c1c18a231a7b183461e4d3b872620fa69cc84b1a4f314c4fc491b949e32941c98d39112e292c4468a5706fe1cf448d8d271485246e3a4873d123534e61c18a231a6f18344214ca5949e32941c18a231a670ebc3068840999f1f1c5fe4ca5949e329469983831446223444b8a57149618343428ccf1085346e4ff884a999f1d2439e8a3f1a36290a652ca4f0706288c07e8a370c0a34cc4218ccf194934d650489b69a67)) (q (ReplayFast.packedGroup 6 0x212c427886b15521dd41f287b31cb23b5474f4e758106017c7604e618b4217cc05f8ee89a1b2e3c6f38ac904d22ac42d085f300fe2984041805f0c7a343473a81191af6174405f8e6115a23ba64198ed90c761d8c773c88d10f539862d085f3017e020c02f8e611d83106c2108ec1155139862d085f11cc23b9644b8ce29d8339641f188330ed218ea730cacd096a3b0443583a310860ddc73086fd15713b0656285a10f6a3b4455e84cf1d813b8e3bb8e691a0139b62fd8e6c831b063435b4ee181d60dd276fc96112913b764f98a0d10d53b6e36787009d3f20cc3b5876d0a2e082474f4ed9803602fc6e14ed7911e21ea76ac63b0ed20f82769c76907c53b463da8ecf957a3b3636a8ac09cef09a473b4ecb80fe016c764c0c502f53b1e00d84cf023217e2762c7d710f53b0e3d9876c9d8328845308dab10653afe3a682969d7b0eac22f4ebb938a1ddc7324eb9817e0f725dacbb510652e3e02d805f0ce22e3c5644eb784360d82759c5df0e223abe4e489969d1b028c04e8a61010613ec27e84a109a538be1a78832971f3abc5c78e8d04d23acc7178ad110f621fc73c8d35957a20f44208ab90eaa2a841d18d35154938be7578eb31d1a09a475b47ef8146028404080831c5e1fbc4114e01814602847004eb7956a19fc4928aa510820e4c1998db310da28344f98943071622bc07e8c0b156136ce050809f1b653ad62c78c2f8d821ed44158869185e27a2759c8931d5d3ac66808e0d10d93abe02d805f0ce93a2605180a10eea3a2440e4ead84b21c9a5c7c05b00be2e3c33a4eab88820dca73fc3451a4538263988726987f1d2461f4b8f9cfe2e3c44a8ac4971f3aac5688b8f1d1a2ad402d805f0c7a19c461f87331c122af2755c8891cff2e3c7468ab504d2016c02f863d0ce239fc5628eab187f028c04e8c3e9cff028c0508e7e9d573aac3998abc9d5721ec5688e098f6a028c04e867f10d2283450589f313fa271c4cf84af09ea12d438886bf104a185456084ff1c113aa64f089de9d4f0d144194e9f97820ada5c7ce9f1d463a34051809d0102016c041805f171e1e3c3f48671095e1ccc27e4ea38102020c36786cd0fd12e3e02d805f171e2af433887331a112e3e02d805f0ce2020c74f80810e161fa474680a3013a01745108a61095e1c0438384f50e9a3a8c11b8ea7090e2e3c4194ea79442298404184d3003e1664752c34910653a8e041805f003a07f428c87709d3f3a7c5644ea18e8a342274fc79901460284448874310453a762cc85f098bf1b3411987350e0926364c68c5f06bd3a6e24885b69d331e3c5604e97872e3a5a492c0a1013e0e8c49245ab803200742d54e97820e03641998dc707163a565d689849d270e2c5f8838891a3234403e4e918a46140a747c72f0e01230602c88c112eb27d44ba85029d1b016c02f8e8d0ce138063d98e009d1b181c5644e019c02207a745c83b08cd3a263e28ac09d0f26b44f989951bc13a162c7867b1bc13a0e03e88d313a624040ef4e8199da1ada73fc799103d39f6210833b1cf721b4708838a9cf31f5c5604e779caa21fa4d8c9b3136139d603f8a6101e203ac08c4e6d8b322e8a72cc01b02f2370a72ac88d1591390e3e388829b6f20c428b8bb707b218ea686c09f013a0ea43058e549167163c6f048b18b0a20ca246cd0d06b909a67218ac9111a396456688b31562123431e8269083610c4554833b116239cc4278aa507ca22e61d18e74916327e445c893f115e181c42048af87260ebc6db838a84d322cc5588e43159222347368ac50142027c233846507260e8c1d683af07ca2a945508a9d10fa0ccc08387b31cee27e44fd89ff117222bc458893f13b624dc1c6835d049a083c10d8269157a2ae43fc87310d9a1dd43814e7787ca3964566863d109d39d6050809f08be21dc2344e7387d6213a738c59d106539b6721888f1c862b247318e6c9cdf34a44d44e6d81460284735c74f104139a64e188b913f2212a733c7751cc6207a732c8af13f6212a731c7c715813966459848d010601fc33186a69c8722cc602c08300fe1ab2459c48d180a22cc6468ac8916730144598e43159a2b4424686790c7a39645644e5f8f6a21a2727c0a30142393a72cc5990bfa20f472f85f5096a396455c87430e621d2c5628abd15421ed412688691c1a1c5a72cce611cb237b2730ca07141a22e445889f9138e212c3bb8ac50ea21cdc5508abd1b5f1b046d74e5f8bfa20f41c980fd1cbe2ae43a78e23158a2af43bb87b51096386c60a89f89cbf1d0c398874b158a2af455087b5049a21a450688b11286271c1c68e5d904e1c4a72dc07f14c204e405b81189cb30ccc1c980a1013e21b420d8465075a0f94550884f04362814639835c980b22cc721848d0b3219e431e808300fe1aac3108623159217f46024e49940e276650489d8980b2b445668897158a392441b83ad074611142288aa5180a281c45c89f9109e212c1f587750eee2aa455c8ac107ba1b3c7038702980b0204530886910da1ecc3da842115822af455486d50e4e301412f4e49958a2b4456688431cb2212c4fc88b9140e21b4724841b08422e9c5544e59958a020c04087750eee2ae456087310d9e395e3f6876a9cab03c40ab4e538142027c233846908360f944368e519a4e213a727c82310421dd43d98e4d9096392e69388689c93) (ReplayFast.packedGroup 6 0x8f275cceb90e9a3d1459d8a750bae210c306811b069a030c79a4f639a4e213275ccf6308aa29d47a285d71d72046c7ae8d3716753d8e7ae8f450bae3d8c59d4f6593fa27ec4264f63966603f453a8a35112e224c59c8b3d0eee34dc56c811b023a006405f81c5174e117c58383e507f60ccc1cb884d047a27fc14889f30482250c1c64f6185a60f6a7a1c7b5155628cc4498b3d0eee36ec5068a0b141e3d0c4f989fd13c2259c4dd89c713f6277c4f88c1119f621343fc892f04a60b2c18a4f5f8fae220a7aec75516753d6e36a8b3692bb0944364871288571edc3dc807d12ba10aa7acc7550c0221127abc2ad07bd3d5615a83da9ea70f747a0845e9ea313042fa4f4f868a0f6a7a6c2331a3d3d167a28b3a9d730d3475c4f4b898217c27a4c69911053d1e2d088329e8b320c5974f3d896a3cf27a1c7b50d82283450789f313c226ec4e389df0dd634043fb852708da126a7a0c1c3032a079a79fc4911e7b15d427a4f3b8e9620fa4ecc8250e25270e4ec89c29e731d544224f378eaa210a79acd23166d3cce289848e9e631d343804f2f8b1e2cc2796ca0d10d13cae3fc884d1922276a794c4ad0e01344e1f183db03322efa3d4c07d119a22ea3cec79d1a251e9e3d3806b0f5138de0638e3692db27d44b64f27966a1f5c59b4f258dda1bcc361849a9e4727cc4e387129e430cec21083be9e3f01a403387aa9e3b166c331885f1b063c6e31982e103322fe40364f198d9a3c5e26387289e2b07440ea8c0a831b27fc4d68659031a213a789c4290d2a21b276ecedd138d3c46336866b00d90a2e146828b09f93c3e34186bb0a9a177a786c37706e6068c07b4f0b80621c124f3c9e710553c26113870297df09345f74ce9808233a2783c7d5086e21f2782c3230faa2082781c88b1df13c0639586d900820c1c12f4eff8faa3bf6219887c9df700b401885d09df3180466b4ef78e861c22776c75119393a7e2cc85fd0b9d3a5e29e885a9c4f086c7138e309cc72a440484e5383a217e2245c6350c6e122c28d4e4f8d822daa466c9f51199389e62a835c9bfb11fc28d4df58c0e2d6269ac71119ee1baa5e3c82b1bfa177a5dac02d0062174a5c7c7cd1dad281e3f78ac893230cd41ae49898b6e319437747ef8fde2b144c88abd140e2ae43608989176a2e3c5e38663155a161c1348081010634d456887ed0d0a1ed475984b51c4e2b0269ac8851a6a21fa6f3ceaf0bbd281e4c48bb51322175c051809d14c2020c5034989976a2e3c5e38663155a09a431e8989110a21fc20d8925154a3a5c3068a9c9b1b18346fa4989978e224c4c88abd0fde2b1456887b5171e2f1c5da86850c7a198c556892510d22a9450689f3131236326edc88510f51fbe5e388911bb62f1c44889910e9e1fba6e4c9ff10a12f1e5e38ac5159a2ed4134863d1bce372441d88351582333c56886851ca537265668dc915a2225c3428e4e9c0b222c41e4de7978e2b145da89911bce175c6f4c74f1d1937267318bfc978f264455e82691bd21ed46e48bc69bd32ed44c88abd159a379c70285d7187e3a3455c86c10eee3a7c6f484910dd626dc50489c31c353a7e566877713222af4360863d1cd339a43884de9814602746f44e77849a1c5a702c6071bcd37264468ad0916b036445a8a02978f1ecc3da887b15a1281e3a484fd09f6128c2694991958209a474f8eed15822e3c36a8e9f132220c45108a61178e18943138dc91552281c331805f0b4e12cc5da8aad0b0e1cf456886851a8a028c04e8a0d13e626546d085de9b930ad43b8885907c126465c78e9f0cc6281c39e8ac10daa2ed42eb82690c7a20cc4c885170c763b2c6db83d510aa39dc41e883f1b9238124c8caad1442017c2598dab154a161c051809d09fa13dc3068d8d096a2a744c28107141226442f14dab944229846d54e9f940e1cf456086d5171e2ed4134805b1442298402f86770b3620cc1988e9f17822aa430388431dee2b446a28421141a383c4574e9f8daa017402f85170c763b2c1ec8db718061ec2503cac10e7a1b545c78bb5010201745108a610c7a3be456686630f1e2ab438087030b0e12442db89851412281c74f87b30fae3b066dd8ad09d3f1b543938ec11d3d3be602d805f109230fc33b4ef7958209a477ac7d71dcd30fe3038c3e9de727cc4c44ef187b220ca5cbcb9713113bbe3fb8e6513b53bb64428ec49dd331943754ec183f62f1a730c9f3137534362078378976b2ac45648601176923b64f988ec976b09a45c78ab115922ed42d085f1096a17cc3318aad00fe2984041805f112624944208aa5075e0eb454e81191af62a8406c8ed910661afc36786d515722af460cc21b18312ed65da8ac91562016c02f85fd0ced2ed65668ab115922e3c2d0826900ba016c31e85f301fa379c6868aa5176a398455484191ce627fc4f989431d822b44774841b1dd7223443f4ee986660e2c1c98ed5911a2102760caa91ce627fc4f989430666028404f808100fe2194210843b07160e4c22f4e61971e09a455885a10be617c4050809f144229845e0848508fa18ec2e883cf07aa396c22f4bb58c7a2e3c5648acd04d22ac42d085f31a1a28845308e6102262ed273ac89719cd398655283330b4217cc07e808100fe01745108a610106017c54e8119072e02fc7308ad11cea0e2c4a0894913fa25844fd8a131ce6))) (q (q (ReplayFast.packedGroup 6 0xe45cf4e37818a38da76cc5a91db13b1e00b8ec69cb316a472c4d71808635c26b5c8951ad5226e013889a9f271b3c7c94de98c0e37a23d7c0a10f5d377e4428dde98370ec460d4f198e663c6264ec74b193923be1d888ee99770d1465d4d778db235da603c043180d043e01b810e862f026418b4c038daa300a18cc0990631077e04b81de81bf009406f431581320c52110c0270441087e013821e84ab00e412a44bb807612ea25ec03b09791276014849c893700a424d40478046011a2bdc09b0af50126011804881bb009406e4fb38e923162387c2d30e1d34de4498d369f630e8c68f4f4d873e3d32492c893124935be0188d6e9af700fc6bd44d38086134a2c1c0a30b0503d601680f481ef00b407b40f9805a03e2197c0a1065d013601e804c83cf027c0f34bff80862ffa08cc03f0231047601f811c823700fc08d42638082098a12fc04104bd047e01f811e81f700b407d423f805e08fa130c04104c109960208264896700c4259423d805e08f211cc02f047108ee017823a846f00bc11b4f41813e3d0249ac02d126937f629a8dfc9b0b00c46c2489b8d821b1c364800b043e226c4fa89089f5f19ec2c78de10c1a2b627d5c6cf0f221c0a600c04b02a92f5e28a8632978314543b849fb8afa13d2143c2871675277e3c4885c932b15c42b18820850f32641438b3a92d3145436a87d90ed5250e6f08ad8850f25a4143844508622cfc53a8aad085a10bc048841b155628cc5398a35112e224c59c8b3d12861b347a68b0713be27cc4ca89fb096a13442668b2f17821a1441985850bbd27ee39f8fab0e49277e4ff8a0d118621aa4a1c28708622cfc44b8b39088a224c59e896914ea2ab4216842f01222ccc3bb873f08363164597868519f2283450589f313fa250c4ca89fb109618f43218b311086131c20d8a75155a183456c81071bc21614414839104821cac6008bd692d325a459d49c78a2a15ca4ddc5a10be125a659a8287088a10c459f841b04ce2aac519889711262ce459e87b510d628345058a0f13e627f44f089bb1286271c4fd89df12d22ccc3a58f4d10862c1c1998c590c1a2cbc56c8fad872e2f7a4b4c7b519f61b043bb8c111a02094c375884d059625a2676cced0d753eae3ec8b369f5309f427b4fa7884e21aa7d2c04b02ad3e8e3ae87029f431d8431c493793e624da7cfc2310e053e760ca84629f371a147ae4f999f0627527cbc4a3091d3e5625687089f271e443b585350e013e460cd83dc9f1f073c1ee4f8d8f161e340364f8597562172606c2ad07b5230e3dd87bd181a3e044618f84919b233403e4c0d9f023e1c6064f8b8a121daa7c4c2d705713e1e32c83f3109d3e16426884b07e60fc432b80589f070bdc17a83889f0310a47bfc68b10d930364618c0c9efb1b543964f7b81aa0fcc1af4f7983220d7a7bbc1fd07b5232602c89a711913dd63478f738b1e177a7b8c8250dd53dbe3218b309edb206c29f88209ed7277c4f089ae9ecb07242334f5d8666041c1cb838d1aa217927adcc9113253d4e3a58842850f0a1c1d68b3a9e8b1b04599496988da25a244fc89f001525a63fc87f7062a149c498849b134e25a2450c31500b222844964cdd99ba0f6a4b3c9f112cd3d0e2648ca49e6b0ba417383889d731ecc3fc4e498f6a36ea4b2c9f712c934de1ff885c990b27cc4ca85e0850f0a1c64b8b3a98371d54422c60d108924f63aa8d36926b02e40cb80f88e1f07f411e46b380960532143ceb91e8a1c3c190832708aa24f45998949050e2cea276c20504060f6a143cf4d160e1d341968b3908ba0c3c446889311de210c59f8b3d15b21acc49a828709da1c124a4c82f0d9e1b4c15c83da8d6709e435987750e061b3c59b49358e9a2aac5198a73052a083c4a48b350d9a1c9c39487b309ae352449a4949872e041c34283330f6a36ec50689f3126e250c4ca89e906c20e341c585e51836033421484b9173d24f63878eb91e8a3d7449e8b3a927f12d4392493d865a2ce422e830f04ce22344498b3f167a3d0c3bb8b3511de2b6435989350f663d6c39349359b761ea672487f88d67041c1968b39061e099c5558a3314e6090413c8d1f160e0ccc1cb838d128225143d489fd13c227ec4ef884b0d662002477c04b0c1a0552474c64310951c3e7a28aad146a3cd47a68b0711de0f941ff83fd07f62cf403684ad16760ccc3a6888d10862cfc3068ad9020e0e5c49f84e50e1e090413e838d0e1225043ba8f648e1f1a141998291041e0d7449e893512c227f44cd8a13128217946dd838d0e1e1ecc474493f86660a6414b820f04820d74642838c91df3cd47a68b071e8a117c0ec8b3b06661d341338aab146629cc446889710862cfc59c860d15b2041c1cb87a9071a090414b804509ca04c447789b3142236ec3d987b511d31cac59a47a9820e1a1449f8949141225844d488e914261aec0988dbb1e2615dc02487bd0f513cd67a28f5d1e6a0f941fc83ff160e2cf47a98b3a9ed3041c56c4f5386662ccc44b8d3716722b643bb8107072e21344ff89f3126e250c1ae838d041e09041484f359676117c5998f5d1e8a099c53a8aad146a223444b8d37167e2ce47a08f43166a3d4c79a4f67986237827a9c45f1e823d4c1ef882f10622f0442184c309da1ca4392848f04b615ac3b387ea9e6b28d414c829703f62cdc1ef8ba7055a) (ReplayFast.packedGroup 6 0x108c2ab8b98a07f216c42f841317551b9e19a90210dce28fc53f8ab716d22d0c5a8863f0b1e40f462d8961133216dc6e386170c2a11cc06c80d302be148c81f85df20b3154c821c49d12c625b444e86c9097940fe4828d29142226a44368423204934ee6298fe691cb239446846e7866a408481f858920862c0c54f8a2714ce18fc81e8c5b133216dc36086e715f240ec39e8d3aa0af26645055043a042412c821505597f2123c2a1854110b5414619a83611322036c06983e507ce228c42f88c50c7a40da825c5890c7e412c4c989ab0bbe178435a86b7123606bc1ca809b0a9a00ec10d858920a21b0c3629053130a263c4aa8c730c2e18544c8815d02c2148481550538d8a1b0c360803b1b8e034c82350518136086c2c4833511b623ec41589a118d631cc30b86151b8e26440ae852101b20f9c827c1df209b22ac480504b8c7e162419a8c5b12c2266461385b71b8e185c30a86c10d861b1424c80db01b2034c0af90490bbe34a44d486b50d6e152c0ef850312f62402824c03b0aa6411e25e9045801625ca821c21b0b122d3c81e904194ee2abc51b8335133240ec3608393168a1cf441f503fa0422d7457a8b41072a161c10d8ab314f628ec81d903d94163f9a81dc33518b633844cc836113221b0c36280db01a60f9c44e8d912073194481bc4990b6d40d63608c7ea067140c45189789fff21fc7ff5031961619ec584502f966219ec597502d8d8219ec814cb470fae2d127ffd0211676293c5478b6516b22ca45a58b150c7e162419a8fff141a282c5088ef311b625844d890291b8d40ae1f38bb0a0531b0c36286170d6e02a40c380d9113a057c813c8fd03bd40962c4863f0d6a1adc2a888c71202077c0c2818b0c2e16e477989a0a04723d45cc5021a04219fc3428b40a0432d3c33d8b5ca03f0cec1c4501d854e1dba80dc64316b140662b1856d09f5405e7fa84890be9344e15a8d12a02b293c5478ac716fa2b9c35b86b503ba076c809c5790aee2ef2808c5e1020e2b8a807c0f3081a0dd2806cfe7169d402e08385e4a013190c5ae50078392079a802c4b10e0d400e18283090419400612e872c9fff2ca47f38b849ffb0ad47c6876c9ff7023c2b48ff98ee6285c15b4ff78e721c927fac043007e17d27f9c1d302393fc67f38ad69fdf3f9c5924fed8ada134a7f5c64316a93fa60e7817a9f8f3f1c5ba4f0b805e3c2a7f3c42110d936be5b48b031b5e2dca7f2c5710fda3f8e04586ac9fc300bc01683769fbf1b74354c34710651a96354808d0d493f7604480850d593f6e40588110ed53f662ce86db10653f5e6a8838c9fab12ac27a4fd383a6047a7e8c6d70e493f3e1a3883304020dca7e6c37506f60d1c11c4fcb8ba2173c2a0867503423f2627781569f8f1ddc5b04fc5801a003c1a74fc3820e2b727e0c64316813eee36d86dd003d27f64fe8fbb10953efe7de86750b993ef62e881a50b9929c61a4859f106509a6134866114e13eee42683eb0c862c2a7dcc32f05b63ede168876c9f6b190c4d14f6b88fe129453e4a6d80320d245364ec79ce6212c3bb8b0c95331c9c271872c952b0fac3bb8a75152334144264a8d80d205ea544c02f005a0dea542c04300821cb2540c5db071929f63b58a170f6128260fe8a0894f31b3c3b687030412282253ac21b183929c63108665142e01b2536c0eb14d30ddc1ba82dd047127f64fe884a94cb181c530c73d1085297e28b848e94ab181c50dc7491085285e3b582d70ee52826169823693fb190c58f49f7843230424fac6b91ed620024f9c5a31d8d007e526801e93e328e44f849ef946a27ba4f6ca5513d927ae52889ea93d329644f449e79492279a4f2ca2d13c9278651289e093a729144e949b5948226d24d9ca291365269e51889a6934728f44d14091944202424cfca21133d267650f899c807b00ac01e4033943200ca4afc02112bd1c3e017870e809b00ac0264047812a011a024c0950091011e01a8046809300d402440919436024200bc0170121005600a80908027004c048401f951a007a4f8ca79003d27be53a801e93db2a5400f49eb9522007a4f4ca99003d279e544801e93cb29b400f49e194ca007a4e9ca85003d26d6540801e936729a400f49a794e2007a4d1ca7d003d267e530801e933b297c00f4087810e007a042c085003d010e021801e8083010400f403d807a007a019c033003d257e50b801e8113022400f403f807e007a02cc95f00b1002e4af800a9207257c481407d934e01f2454c9a71151231e4e988c69157274c45548a593a622924bdc9d312f5228e4f888a2921727c448548e593e2239246fc9f111bd22fe4f888be8d9727dc365497793ee25da490c9f71241247e4fa891e921f27d448748db93e6236a4ccc9fd13cd234e4fe88d2816b27f405a496193fa267a4a8c9fd12a1236650488d892ab28244ce42f992c20be2465c961119524a64b0895491e3258447849079366268a482c9b3133107e64f081f8905727bc41548fb93da20aa46dc9e9105523664f2882a91ab27ac41546cb936a1b2a17cc92905f107e648381f891a724140fc41c191f6070205ac8d90169232e46d80b480fb235403e48c791a601f202cc8cb00b1231646280589157231c02c400b9156002a454c8a900152296452800a9147228c005442b8f6a10aa69ac6c11a692fc601b8bf0973f)) (q (ReplayFast.packedGroup 6 0x3f9c5068d2f0bbe12d43038c3f095e1d2442384f9075e0132841ca45157a25ec5b550818d9a1cc4392507f8b3a12a4247502b8d9a1c021ddc6a5076a0eec8158b6714822ae44bd8b60a0571a941da83bb205641f683c8b82a0ef28e483b507b884a108c5de5071947a2ad4838507994a22b244bd8b76a05740848158a39169a41de558897b168d41d609186b6a05740ac839ca3d156a2d6c838c97b16a941be39b883ea05740ac834d069162d41b6506833b11b541a65528a2d12f62c42833c161176140ae815904b960228a4550897b15f541261c9835ea0570cd42c7904b2056419c5c38cf9141a412446d5067866a163c83489991416419a834d04920cf21b482050498d8a1b0c360858f141a282c69789610bbe178430b861512360584824502b866a163c2d6902b11b223ec4d48933120a40b483385e0a0571904322863d0436163c36186c520d22a4c5658a53170e33e4506906b126e34bc57485e1073604048158990a0d3410410d8cf9141a24dc42f83e520d141ae3059022a0d30e544c850679236086c19a858f0c8a19041ca8de1021626441b080df07ce414646f88c4a097412c2108b86a0971084820ca5915a225ec5bd502f8e7a20f2816c09b012e1aea4bdd03f0cda19ac373cbab0b6b31b442e43bb8776106c37385b516422c14595897b16513c9e4e28e1692f7376c7938b1b163e16244bd8333133125ee6ed8f27163e2c7433d8b1b0b1218fc4c989ab0bbe178435a86b70666153458d8b1f0b1218fc46c88fb130a241c2db86170c2a126424b906111f225ec2814f278d822c8c3eb8b248b6b3c9c817902d0b6a2d6433d8b4aa05b2d0c33d8b508b6b40c419a841b0b6a2d345798b411bb6086c2c4863f205a410446c8941130a41422dac3350836161c33d8a3b14f62acc57a8b5b043616d27ffcab5002e004c00a89a29e4f3c9c7ff8b64a08726c42ef90299f5e1ad27ffcb3b16962c545ac904b15fd3c9e7938b3316ce28fc53f8b0d16862d446ed863f066a161c8148c5b12c226642dc85b70c2a11ec06985232086177c69489a90d6a152c7ff5065893a4176005896aa08718fc2db85230b72034c23d8a7f147e154c7ff50298b0e0cd431f89931356177c35a854d2052236447d8985120e16dc30a846d0a4e25d624e897512c540a631f86b50a9a29fc51f84791f5e26144aa86170c2a05842908fff9ffe1b248194fff96be1f5c5b04faf88f215342dc85b701a6149c8214f279ffe2cc45978b07167a163c19a8ddb1e4e23ec4828de115b20ebc7d788409e4f1b047934fff88363ffc5a68af316822c246ed821b0b120cd431f9041128241444c288d90d8240a2828c5b901b22b6c3068841107a0e4c39e8bdd16893ffe20d85871ffe28ec53d8ab315ea2c2c5ad821b066a16d66ed905d11b220ac4db8985126616d42db8497072a414412290639dbe0e2282ec6c116a61f5c5aa4fff8b0e106c7ff8b171bb61ecc831905d20bf0cec4cc505d94d628ac31f8587132626ac4e285df0bc21ad435b854d20be261463589550c2e18540b084750a42417447d50638d822c3c3eb8b10a0bf29ac51585b90b6e029c091818b092e037446e896d113a257425e4fff8c7e161c19a904b1602376c82f899911f62f1c4a089ab18d61ad42a68ffea0bf1b0457c87d715f53ffe5338a27153e161c2dc85b701b2125c569860d108220f41c9873d1d262be22dac63d10b6217c3ba83e50de216d41b146e7a0421b9c7ff8b8510da28345058ef31a5e2d645b28b4b0b1e177c2f08b3b12c2309c31f85b90c2a16dc05384750a4600ec82f5059866a2662373d02116362cb45178a6f16422c1458f8b1d0c7e21b43738589141a316c4b08d2f1bae371c30b8615092e036c06990629fff40847ff8aad167e28d45998a3316622cbc5838b3d10da163c19a8a0d141634bc46d89610d821b0c3628b37207e18f430b861502c241242ef4fffa0423ffc5a18b4f15e62d04584886d043616248208a0aa0470ebc4204fff8b0e3ffc5ae8b51147629ec5598af5161621b410d8a0b072a40ea7ffc5871ffe28fc53f8b0d16d218fc19a886d141a282c7798d2f11b625842db8dc70bbe11e430a852301a641627ffc5871ffe2c645158a6b10da18fc5068a0b1de634bc4b085b71b8e177c2f086150932125c053905e9fff3ffc436904b16053ffe19a8587141a282c7798d2f11b6258461385df0c7e18542a9905287773ffc43f902107762c6c5968a2f14de2a9c5908b05163e2c7431f85890dce316c4b085b71b8e185c30a849701b6034c83189051a5228444d4886d10d21adc0d8855705ee408c0b150638bbe178482d81b51332058c19b88a311ed1b9e58d8b1f0b1218fc5538a6f132626ac50585df0bc21ad435b886d10d215340d782f7115a231c4b9898311f2418430b89a11de616dc37384990f6a15ea830c1af015e06140b146e796362c7c2c4863f0b6e125c25e43bba0421b9c58c8b07161a28ac5358aa316162c2431f8589207a316c4b085b70c2e185424c849702be058482f85df120a2844436886908460eec2ab8b9913321b1444f505f8aa6416c4cc905d868240ca82dc6c10d8a4122373c33520421b9c59f8b33165e2cf4598858f14e62aac5198a35155a40f44b089990d821b0c3628b37207e18f430b861502be058444f90490bbe2414508886d10d2) (ReplayFast.packedGroup 6 0xd7c0c383bea19b39b45b850a38e0a1c040fd90a2a19702a40b24f1b8d9a1e1c78d50838d9e1e4c38350698d9a3c6e3978702971341e45c44d938ef215e43fb4c0984361b0471887c1210526f610d86f2934b104c6368bf90a8618e486585d28cbf0eec30889bd167a2c045c3859b072a197c33c868b0d121a145a685fd2162302c07e89a518122d9c3a1873116fe42f45b84c09872a294c5658a93066a086c8358ae908422e941c5894119c238e41b086c30d8a1b04066889f16e22e6439b87bd16fd269619a8a0d1c1e422232fcb01072a197c5b38fe7167a0cd45068e0f134a2d34210838b20d6041c57449a5a1621cc4849465f96020e547f38b01167a086c19a8a0d142224dc70789b113220d841f483e70cbe108406581d918122ba430583af0ba23f24423465f94a62b2c35b86bb0a5201644d2865e98130cd460449bd876a26f45688f1d167d26f64de8b88919f0bc44674c0590be216c78d8634971328d45568b370dcf40fc33386690dcd26f619a83b50b36198c42f885b05c23c7402f8c051d3e26f45c48d92a08315a46fe4c058cc6217c1f28ab1180a360c6d9815919f241a41df4f1d8cc6217c42d82e10b362ed478e9041034601b45fc8639219702e47f450418b36198c662c6070b9d26f617083e5176a17f474f85cd1082032c0d18543072601b41af8db319890eee1dd9041137a2c6458a8b071616432c6688b0ca1970cec33f8a6b14563f9c31f8589141a282c5088ef311b625844d885b70d861b1430b86150d6a12640b0854b206543263239036a18f1f1439250699252284a4ded041077626f45ae90691709431610d903aa0d32cfc31f8589160641a46688b68a18718fc2c4833518c62e6c1088217130a316c4aa88d91356185c30a86b502ba058423d8521176141a619a821b19d6408c57549bda0820eec4de9068a18319543288bbaa1430cd485050bf86c242de41285b30ddd26f64de8b3d16b62e0c33f8fe70cfe18fc2c48a5315260cd45068a0b14223bcc46d896113622e6c30a861715d205740b0815f0c0a28f485a49bd937a3f9c33f8b3116b242dc5a88601107a1cc43a18b5316ae42f63da8ba4a177084410b8daca16f42ec33f90b704360cd41cd80d906c224cc46c86c10c0240bc5a950bb8cfe19e419a8585216e086c1cd80d906c224e44e48601205e3be42f88b5316ae42e625a8d0098ab31541b050b398c216fa84ec63f0b120cd41cd80d9173626144c7895518e6185c1db835e99d70e6c631c0d918c62e6a4deca111362282c4b08a0d1de60cd41da89bd1676293c5478b590b1218fc33f88db1736185c30a86bf02ba05840af84ff147a2d945bb909d0f1e217442d8771034e0b541828671056e15040fe8706947b11ec362889f001623fc4be81df0d72148467549bd937a19fc51e4cd18e92321a4dec9bd147b2cc451e8b5119a22d5255ac58b0b1a227251ecab5147a28347798335216620945aa903f0c7a2e6c85bcadd2047181481150b38436283450589990c0224dc730884107261bbc2d98360937b283477989bd2166162431f8b9b0c0242d641e8841075e2b7c398908f15c142ce5998b3719a31d2484d49bd99a226f2839c601108126f610d8a0d126e26441f289bd0c021b044128a0d126e0cd41b08c431416210483980d9075e2a6c531903aa0e740bc59a49bd941a39844de86eca0d32c0457f8af50cfe2bc431f858914ce289c54f833515f641a44c2895518a6236430b861510da21a40b0815f08f6108c3d98557213a234457b86c5114541a68398841075e41a2839c60520d316e406c8ad2a0834104834504b8b2e228a820d041077641cc82550838dde2e642978bbaa0e7420c33f9072a107423c8418b8321662dc2841d079210642ce2fe902ea16317f441e50af95762a0c5de50ad843638e2820d041170d38e64dc8ce10dde38e41b050ab8b2a2662854c24b048e2e72853ce6d188233c42b881d30d554296382870121470b7c11b50a187ce085c1ae509f92da258a814c78f20523c4442d507d8bfa41c63a4883ca0531e94367885d05ba0b54383876d0ee212a42b58d729183236c30a86170d8e14842a5815d11810eee81083bb0dc241c48148b3d16b62c5c5498a53169a2e1c31f83351fce410e2c38a0d14223bcc697904311b540a683e8b8520fa2d2c810907d162a2d6419a86e1205221a43d9909d16ed40a62c78a0d14223bcc69788db1362177c2f0803b12362cec31f9028a13b1b3c3c7876b10b621745fc9098a0fb41f43a4909b16f541f683e874921362d1a83ec74921362c4484d8b552136408483e908f15f5426e367878f10b6217438085412133069c338507da0424264370907d0d9a163c19a85df0bc212d448d90810e521ecc1848869141a236c23c825f061200ec36681e903f6042c381889f0f1e1e644b787eb0a9212f283ec58f14863f9c83e8d30a13324145088fe6a0fb00ec19a8b350c7e41f47f35097986221a284ac0d9212318fc2dc507d941a284477988db136240a2838c3bb204241f48388b5b169a2e1c2c79090a127423c5b850918e923f9c5068d2f1bc220f43058ae8a11f3f9c2108395049a4232838d07115a229643a48b7b0d9e1e3c381885b10ba0b74788508d9c22407a845c7430e0542161d78846a0e3408483b908520e14226210838aa10f282c43450858b1e)))) (q (q (q (ReplayFast.packedGroup 6 0x253c88483be914f194c73989f918a621b4344868b10d60fac19a894f077a0bc41df89ff126e3bcc3088ca3179a229c54f8a67118e2e6447c816501b60d8c2dc81ed21fd229e1ca88a6a217036c1b148a790da1a2c43582f1126e18444c890a1221208444535109866a2e241af80d302c92f362c68bcca11b272446a4cc38d26330a698c55b0bbd239e3498d311a21124e34488e6877723342498b98835b0eec0d6908c934b198c42d885f0b362694602510796261ed4587510590be21743d28bc4a2071ce4678508da11a2c5a249cd910926227a87cc6c50d86227a846caa5145a1b9c588503b8d0a436232fc745103506b61dd865f035a2c045c3903b15d22e0c06c839b14a62b2c5498335211a0d7c499893b129e314c63590f90422085c7f3868b0d1244045cc8423077a0bc44355101a1822e6c87fc58b0b1a227a87cc0d9066a0e6c3088b83211a0d7c49d8cd91266314c4a78acb152610841df83bd19f221b443581b905e22d3433c86890b422e6447a86b1025a03f430085f28d6306e40ee86b102ca1634675508d873643e4210908d169a1a142c390fd9ece33e2846c21b16ce423464350fb8d9e1c0a846c7430e622dfc5b887b5049a423443550f98736036419a8361127631ac4998c53175a0f9c1f48a5315962a4c210886d10d61a2c344838b07123e0c07f8245119a2e6446888a31b22430424950f784060ada81dcb01072a40ea87ac5a10c0a31ea81dcb0117060ebc81d821b16ce43ce3a4883ea07743cc81d8990a1e72e0c4998c53204635145a6503b960240ec5c14c7b9282282c1c5886d01fa31ea81dc3e707d2294c5658a93066a408c5a686850b0e10844368a0d1416383c69788db218a17842ef904308f219446c88389048a042c44e41ad8cbe0eec0d6903aa0e3183483850ef8b0e2d3a872c98d1b8d437646c89b70dd940ee5688a5921e235945d58b7a835b06b481d50d58c0613242fa503b959229448788d6517562dda17ac095013209da14fc29f07850bae17582f504dd3b462df8ab50932364274cc8cd1732364486084990b7d124e2c584930b6d380619a8a8f158e38044998bad129e0e2c47280af077d380619a8b8906be034c5478ac711ca38044a048e587163e0c472810e9c0325441df88cf077931262db86bf09221c1a473c5510d6906b686a839521aa0ed40d68e99207619e434586890d0a219c4738c490fde38045588ac50b423b4431a8ecb1065312619a83b51892217c1f289911266253c1df81590c6a18dc2d08bf9147231b2624cc490eea18f486e8a392046439451250dd8c7a31243ba90f121ba439606c8ceb06c220946c350dd97561ecc5a38667178a2eac86e8ae291cf0cd442e885b21ca0f94208863d0fde24cc5e28bad129e008450c8a1f077e0ef417888c711a2239c1c58389015e043c12288a30b1633aa81dd0ef189240ec3f78db310be21b41f28a0d126e264281dd0ef1fce1dd48788335141a282c5088e61126e26c462186ed104a40b481d8a1917562a1a877c85d07ca264469d8932a1d71b543b650e18c0240ba74cc20f0436312442e885b08221fbc5e2803114821c2477b8731149a1ed45224c49a1ce312474c8ab8989343c46b490ee835b43540d6868b21e62e9419a8a0d141e24dc7548c43171242844c883e510be21743f78669189243ac8704c49941a24dc4c883e510ba1dd442f87ef1cc219a419a90a11712310c5078ea9141643d450c8a1f189143d63ba8d6b17562dd45438abf21bd43ce5d290d5042e086c01381ad0d0a1a2c33c8335141a282c507893712a23aa45c490e521d643c487087ef1562217c2d083e50c6a05646d983bea1e319a46b350eb8eea286450f8a410f32437c52650e590ba216c1f284110fde0d7c5e290e381b242d651c9023144906b686a833510d228345058e61126e310c85090e500de01d40d6899106c20f9406c885f10ba18f43f787751892410c8718d691472289430290b4a1c72b7c8118b4298931bb4412903a835b1094434807700ea01bc506893721422e2419a8c43142226c45058951042243ac871885f07ca0efc1de81ad0d6e19446248d90a1c7086c19a8869141a24dc6218a0f1d5218f43f7866920861dd48788d690f3200ac01890e2a1e32904877cbab16c143ae21290eaa1db15e435c50eb941625445068e0f066a21741f283bf036a0e2a872c42121c9439e520878f1491439630890d510d228345058951126e2e2419a90e507ca26441af83bf0436034c0b288f711f2104420990e70fde2ae474c885aa1cf086c506893717120cd46218a0f1d5243ac108821b041e283449b8b89066a310c0188a19143e290445188ab0b16194446d90e70d7e1c1a875d0e1178a216a872d0d510d2283449b8b89066a310c42f885d0c7a1fbc33490e721ca0d82874c60d205d439606c8775142226c45068e6121ca1bcc24c902d209e1ada873ca0d126e2e2419a8c43043643963ba8a0f1d524384015803114322904821879921c728e452687f70aea1d2430084fca1c31dd466f8d6914fe2adc5b190df8ff21fdc1889012a1bb168430285f30be20454089817b0c76159c242851b1fea2eac86dc6dd05561db286aca291542435286cc5870bc1435e2c388daa1ab1b9c57d4b89866a0fa406d835e8cbf0eec32f8b891705434e0e48464a1a3005c0098040a19f) (ReplayFast.packedGroup 6 0x2c1c53c89ff1c1e456c7f3515d8f0627da8adc6790d0a2c242fe8c0b108203f41c991598676422253ccfe714f22e928abc5011629454e4368423084a213c42586b509260fb42958bbca2231d14381507d8c12447a453caa314560ed432988a7161619fc2c488b3141a282c5088c9112c226c44fe884f0c2e1854167852507de0ee402c88db12fa11ec281854b0d6922ce585867f1fcd229e57688b307322c543298aa314562b5483e8a0d141628447798d2f192226c4427884b07da0fbc8118b090d0a161c453507d88422b5458a8cf920462c2253cc84f10960fb41f78a7891672c5421088b313f232446298cf91612168419d860118f522ce5768b150842194c5518a6b1456213c42583ed07de22cc83e886d141a28447798e0f13621adc35a852b1b220cec1c5901f0246091455a85b8a2132a940098017002a279283ecaed162a22cc329884f07de0fb44258421154629ac515868b0d120cec53c886b141a3bcc707838b203e03fc1228249077529e63428b090b421a243458775154629ac51587b320fa2e645dd87810efa2c345898b110e861b3c53c8832a0fb1ecc3e087bd161e2c4458986d50e6e33c2459cad50ca6213c1f783ed109610845518a2b20462c24342858719f228345088ef31a5e26c4453cdd70bc21adc29788ab120206bc0ef4501835a229c8848b03072a2c0c1f590091ce627e44a7833511662d741df815d02c2444459f8a03136225544ff8e0f126e2644850835f14ea08445b48b8520fa140483a838a8a032b3c54b8a5715d6037c81188dd11c22d3c44e88ab0b1e140430a48b396060e545819111167e40247398a03136227fc697893716ba0cd48508a7516d22e1483e906b15d63dec20e841f159e2a5c52b86b520262e043a190b111662d3a83ed07d2041442645381ad22a60e548845155992239ca7b7c6531edd442645381ad2212454e57a915188424522899c6cd1a11442645381ad0842433c8a48a3b14f62acc5ac9109126631cc6298a05226621b2884d149156629ec51d90cf22120cd41f583b513224284108906b15ba44d44368a0b192225444fe8e73077e0ef42988bd0a29f40b424986b7204f23340c59026a2973dec066914aa29b16642e8514b8cfe124c35a8b991776227c29085950c29442619a83eb0842452451d8a7b15662cc43298e7313f2253c62983bd10d621b466682f10d1644228a4c6430cfe39cc8a3cd2710d9296e281897d00b2296c00548cf8aae11ec5ce48a7919e2c0c1ca88a6a28306d40578164914f229c4678b3f0b362c0c19a81ad07d62e148a089ff126e0d7c53a8b6901962cfc3039143895e17428a0cb3f1606166c5c283eb1ce6450449c8be1167e181c8a15145837e1a0c5cc51438c7a1734248911f205e2da46f78b72a28318f419a835f01963312627c2ef0541233e4538611035a10846278af10b36233c1c98aff227a44fe1cb8ad2a27b182c420513b802a26ca467ca27153e0cd41f590cf119e21b45068a0b126e32444a8899106be39cc1df83bd058207b40548657119222ac49388f922760592467d0cf14ce2a7c19a83eb0d161a2489e89ff13f224dc4a78c5306be0efc1de886b0152233a89ec68515e619e4739863d15fe44de2fe90b10b9a136474e4c4f872a313a88ac3630152037a6e8c01513d5313e89b859b0c220cd41f590cf2272313c623d0cf066a0fac739884d0cae311c001886d141a282c508893712a226c46218991077e0ef4108902d17a3232488a40039ce618f419a83eb0d0a37440018aaf0bfa3a7c63d80cb17a1374648d8dd11885000e34583eb109a311c7398657219e0cd489988ab000600dc47c838b02ca25044a883bea19f0cd41f590cea273184419a83eb189e184419a83eb1ce6213432b8c47158e44e489e5115a22a249c89d5139949e44e2627c9ff13f224dc4a78c53132242841af83bf077a21ac436821101520bc43458c4ea27b21b45068a0b126e25446218991077e0ef46c88211222a247c89dc077054144e65479132a26f2cec87ac395066a0fac87a90cf9f0e27fc4fc8937129e433a87acaab1466184419a83eb21ea21b45068a0b126e383c6488951071639cc1df81b50cae445287aca73155628cc30883350d0a44cc89a8b2f192243d456c4f7b9f0e34147bd51358d121a2c19a83eb226627fc4fc8937129e314c1af83bf077a21ac06688cea2671a24345833507d639cc4268657188e2eec4648b99139a44cc4358a0d141624dc4a89115077d44ce19a83eb05e21ef41de878512a624dc53a4c47866a311a828d05101bd44c650189b10d6d44be0f682c1054144b60658362a2572e544265129814e164c2f0512797762e6434484930aa2195c82786ba870700940118383025d44962578708a24712bc2e9512192763364097511f895e173288ec9912142446e1088bb0a233164c05785e0a22f12a42e65115866a42841af88ab015223e40b248a7835a229c5819111872a4442889c1b10d6d3c3e0ef8f0ea223194c73989ff126e3bcc19a83eb13220d7c53a8b85041e03645b48aeb20462d3c2c38dd7221f236c248910d8d7e1d2438248a7835a10844534055866a27fc4fc893711b6253c1df83bd03ee0a8402a821702ca034c1b15109866a0fac46388cd11f24424739884d0cb619746c88c47a1420b0c6238932a2130cd44ff89f9126e)) (q (ReplayFast.packedGroup 6 0x1b54866c73d19e143161ca838aa18725bc25d4a618c1a2982847c47909792e8e3008ba2a11325544d4504d8d82236a823c5610b0540561218335035a108480a9047141a383c8268ae9075e0e541c4824d14ca2dc2826c33507360e2c1c480fd020e09345a68c4116e1411e67c8b4d10da19e44359047112e2dfa823c7b521994056121889303593a6e7f486389ac7181c88f49d9a2ae18ca121c24315fe0e544ec4a3d8f0e1c024eccac7151e293c57f83eb066a27645ac901b0cfe45247398425084627fc4fc8a03126e255462989b1183a0d7c85082112296453a4ecc421219e108489c424395fe0e5412148c18e0e28243b8429f94121c0a121c243053e2cec5638a8f149e2e0c57f8a111362282c4b08a0d126e3bcc19a8b891182358c5ac85890c7e430c4cc86150c2e1afc27f816102be28f45bb8b650f1e1dc45048e9b0e0d230614f824315fe2e0c59d8a0d11822b1c5478a4f07771a243458937171242847078ef3066a10841c4824504922e648608bcd0775230657f88c113b13a6685d85af0af21ad2460caff1676283449b8b89066a3a6459d88c115fd3c3e0d7838a91832b9c3858a0d126e2e248508ac7151e293c7078a0b066a3c3c5a58587218a2302787c5a11e1d23065068d2f1416161c2ef90431332430423c88c09d332b1c5478a4f141a24dc77980d906c2083c10d8b650d9a380424891670e0d38062df85bb0ca242ea121c29f141a24dc19a83b5048619e433f868515fe2e0c5ac8b4b084238041cd8e9884870a7c8b58aff1706090c4ecd08f16dd090e0d6889504862b9c57f8a0d1c1e0cd45be89d916961664787839515fd3c3e82390d493b327645ac4de58c8a456a4ecca0b066a163c4cc870b158e293c5068d2f0bbe11e41ca8a0d1a5e163c2ef85e1142226c449b90a11bca229c3208bbb118323fc4b784bd142226c45068d2f00f23c3a453c6b70d6a06bc0ef85792099090e5ac8aff035a22541218b6f066a283449b839b0d6242845be87b5114e16640908ac7149e28444d88a0b12c2382c73085fb22e218f480a86b50496276446048a796fa2b1c5478a4f141e3aa45068d2f14162d2c2c785e11332040408286c90d8e229c44e83111b2215e43ff424395fe28341cd8b591c1e0cd438582431882411e07e908884872df45068937073642843588a8f149e34bc48c8a0b066a2d2c2c785e11332177c080810508f2229c03d8311208e0844121826e914f2df41cd8121158e2a3c5278a111362283449b90152026190435d8d910246229c44e516b9706166c14f8a0d126e0cd43318aff22d62b9c1ca916ea2e3173488f84911bde2d928b7c6090b9e447c0658eb716c9379650889b1141a24dc19a83e911d637941af516b853e2bfc5068e0f066a0e6c8b58421211e0e2c5b7916d81fa31028b5c29f15fe0e6c5068e0f066a2d2c8b4c42117bd459e3c78b76a2bf1b74419515b82ba185a14fc29f1fcd455e0e78638a26f11e42ef509d832e02e407a429f853e06b433c868517062d2c210886b112a2df43da8e6d16dd40960cb85d29c0319fc5ac859b0d0a2d2c33c8ae7072a17fc7008f7999c231ea74cc5fb1c013a463fb87ff05920c52700c59b0cc62ed42e685cf1b0618cc0658197017205ec23f853506be023403f83e50a362eac43048eb866a23aa280c73319e10a7e0d6829f1ac62bfc2808b3b10da42745ac4501967614046cdc63f16b114064368423084a21a419a8b8316b22a3c563889516fa1eec8af89770b1240944d689ab1de6236c4b085b70c2a11cc748429f835a0a7c2808fe694f31e3c43048eb87d23de2472c1df20261aea280caff11ca2cec563839b0d0a1a2434586790c7a0cd45c18a4f151e2d2c2d0863502b21404435889516fa1ef45cc90c107ce23ac85048e59676184456386850d121a2c5c18a4f151e10841ca8ba51c020f9c860889517321ef45be429f835a3f9c57f88e516760e6c344868b066a03640998b83149e2a3c210829f1749239659d8ac70d0a1a243458611066a2e0c5278a8f08420e545d28e0107d20f9c44a8b7d0f7a233480988fd03be1af44d68ef31c1e2f3447248b3806e00e41c848a784220d82365c78f0e0d1ac619a83e91b350a7e44a8b7d0f7a0a7c7798937179a42845c4836104220eea14fc679073603640998a4f14a22b2454789530d0a2d2c2d0868b0d122e6414f87b3066a1ed45b78b770daa1ac40c183e91756229c1de46b196de2ddc36a8a8f073603640998b9911ea26b44a98a4f0c220cd480986bd0d960d84358893b078a31ac14d8e990eda1e3c5b246cb924223d419a821b04220a8487f9101078a26140b288d9000e1b2a099c09b012e025435e813311da26b214fc335057e0f9c10b8bc519d618d487f8159053d229e14d876c8a03219c5d241ad835a140458c8aed114e2c1c53c8b0b0c862c544598a0d1416383c8ad4a798a0206b458c88a7160e2a8c5158aed0c22455c53c8a0d1416383c648895122b6195c32c833b0842458c6c888f3123e44dc1cc838b203e4504122824922cb0a841e2516387da213416183bca2c31efc4ae515f884a108c5cc515b992244dc8ad8b0908420cec1cc8bdea2b717f485888410726108480f824d161e339c3988ec7162544de8358ad494f314040d68b19114e2c1c8ab859b14f23f9c31e86790d0a44dc5844a79914e) (ReplayFast.packedGroup 6 0x45ce3bb87f6939b23244e64a0593f2255430a4929925228128b8cc6b11f545be43487b516d545ae5f088d4a2b7086c1395157813602643ff5139884644de3de886a994f1e8c653513585ea086c55b5133807600dc2f148bb919a22ec023427784ee09cc1738316a1eb01644c14eb789321de44de45018d9a140273bc0d91d6d08860d690f5112e43d41088b1915da2c4c11086790cfe1a145858b090b4239da896c8bd2216364432b877d1095442e32c90cd87de213a73bc6010be212d42648b0f0f6a108473b4221a216084458990f51632088457648bd87da11e63bf884c84432a8c5358a2b084221b45068a0b141e398477989191c1e34bc7058c911d524334623833b22662c3c862824d1c521c5c389912d203e0e44586847907323ecc584810d021612e4454889f121a22f45cc8221008e0c441385133867644cc1c983af225a0e2c56a824101fa041c6108b08824734bc77990d90246371a714ccfb0eee38a460851338e7a2994583865310963b1c3ba86cd1f661c0458484911bad43363d987b516222c3c36a873d219a1c9c3928b09048212d48968a651d322c1a896c393203d44765068a1120eb3bcc69789b11b8e41d486c51159c8a212a887c3ed1099275e4eb87c2a21708440d68b17112643d273bc86b141a382c73b50f584222c52867c24d203d431636482470e250a7e36a878f0e660a7c3b650a18c6a42742e94f7b8e6644ca108c1ad00062c0c7bd83950421355e72286b884232c0c5c2821116d22a548624211970a08446398a051ce618f43298b3f201224062cd8d6284232e146ab8b3f0ca639cc50189b113fe0cd41f58b0313fa2e2460e820f159e2a5c52b890121420844862c897170142867798335221e16da480cb030ca639cc4ff8b8921420fac19a8a031362383c4fe889712022e0285dd1311ce53f2e4d886b89aaf2e1460e820f07d60cd41af80cb0c0e1d242578d570e093dee00181ad170e224c7bd4fc1917e23127bdc00317093de635a81b30d79307e2bc852f0fed084610890bb156a15e447e86bd0366077a513c5890b6d24065678a57114e1adc35a8579115624040ef81b1071523962cc85fb0b99230e2cd86630b9d0eee2fd85ce83ef07dc15042438c1a286a02ac77d0fed000e19a83bb10920fac0018a9f14ce015457886531ce627fc4fc8ef3129e314c2109149077e0ef44368cf9199a21ac0dc82f10cf22bcc5cc88f515ea16840ac8af10c6a18ec29b867703062f340b2405580060eec12181ad0842015444b8afc916714d431c4055a2922bd42cd8a67144e2a7c19a805510da33e4666886b0cf21a2c57987bd0f6a17f474e8c0b11a22bec57c84cf01fa244c36a8833018226cc0f482550722230c099cc911281015657a859b144e2a7c1f58335141a282c49b8c9112a239cc7c3884d077e0ef48b1863d0cae1dd43bb81590536231445588c915f62bdc48588f9124e1b3c3b68d830c7215ac02a8165000a02a410f836280ab06ac03b86ad05423a7c0f6912c80070eec12181ad0006108444b914907d60cd409988e50d161a243428f790ca639cc4ff89f91922383c629886b116601545598a9b155e1684302839518f5015619a89f9129e0ef417883bf13fe24dc60f807d118e2e6449388f900aa163487f81650422442a7bcd14921ea2cc2472c3eb066a21b45068a0b142224dc64889511362307c7398f87109a0efc8b188e50cae194c3ba88c51672237c3bb8b3716661b3c51d820f222928ee3a48702826745241f58335147621b4099865313fa2f466828e7282670e6c09983351ef645245198a73226928ee1cd8133066a3dec1f58a0d141624dc6488951183e30748508e73077e0ef4108865717a127f61cd8d8a91ff34141af41339556194c06c813291cb2aac329913891c716642cd9020821f16442ef400384860eec1f58849066a06b4472867f000640842cc85fd021e44dc56e88431f96032c21083951ef20d7a087c67f156629ec51d833507363dec47f40038d0a1a2c33f83eb066a166c4fe8421072a000c86789ff13f224dc707894f06be0e2c1df80a9021e238c8a04c4786261dfc3fc4c1f804a009c1b149fd8b361a2c33f889707d60cd41cd8f7b13fa108400189ff13f224dc4a7835f183a42841df83bd019a08440b288f9183e314c43587bd054127f619a839b1ef619fc5458a4b158623fe210913491cb0eec1f58243066a0ed46238fc1223a3f9c5068a0b1422383c6488951136239cc7c389fd0cae190c3bf8a3b1566364447988e5077e450486248e58cae190c5598a3b177623fc53d8425084623928a5cd2f0bcd44e604d80970d7144de1d7842122922b7288ec1ad04860eec623889722a22d5a7e0c3eb066a0e6c7bd8fe7141a282c49b8d2f19220d7c6218e730196033431e86570c863a7c53d8ab31f8244742c8913711b5424e7398e450d6940563218e72988f090c1dd8fe7141632442cd861108420e5462350138136404a758c8c9043627364e687848777090c0d683bb11262c02700c4b51d610eee12181ad202a224c59e889716fe294c5658a93227228347008395077538067008ae9212644361d78a609d33161c2ef4e01942226c450689371de6294c5658a93066a0e6c06c86b106c2083c10d8e0116ce124474c910d11b544e67f38685169a225c5bf842110d61ecc3da8b7916e2))) (q (q (ReplayFast.packedGroup 6 0x64e0c9818f1b8d483630185f2a4170f3415b520991122172785c76107bd219e50f8a190042219c17b818d1e161ada903c2b30ed9481664886e3109516be4128a1f1432008432d865d0b5e1bac3778783042636b28e8c7c522051b8e62d89990dc616da839c3610dd216fa785c1b117793066015802f183136f60ea81cf07bd30661968298976b18f45da865314692a26008800f001a27ac7858dbd1512296444690729513306451683451462003400780111e162a2420789ed07ca36f48e88a350ca6213c4fc894f18a60194030867710623f9c79086790cfe056431a89a29e1730641d18a2c98330044007800d183227b44498f0aa4071b0c362889c9e1736f47858c86a3ab26342df50e387622102785c00d001e004460c89ed1b7a18043a487550e7a210452089b313a6086c78589c11c621dd48ea885c9e170e4c6de91d1146a175c1988c7321c60d8260ccdbd23a228d42eb83310022003c0068c191e161d243aa873d0e9e29044d989d3003e086c1c08777182229644e08c7306c2223487151f58f6a3caa8f7c87d0d461a8421980909e173c2c1c98c191b7a0044007800d108247bc51283951452466c44b874b0e7e29648fa801ea3df0e6c8f78a290e9629028f7c011001e00341cd8a29111a225c39f8a5923db47bc00f4f0b9b7a0044007800d0c0a0e5c4f04c19905e3c2c5208dbd23a228d4018802b0022003c006860109f2210c25a84c913a6306406c91ec98331b04008800f001a0eb460c89b2a4030ebc4215177a2ee04ba548ca9106bd47fe4ff884ca3fb1cf452251fb8e7e47d652091ef8702274a8f3c6351f8b05647904d898b0e03646c48de09b7b0044007800d23ce27b46de8c691b7a28e4006800f0022479c4f686071f8a29148f2c73d21cf224c41f4fc58022003c0068a351f8a20bc30689e121ce290436091f49b7b28e4006800f0022479c4f68dbd106247948f751f9806200ac03291f789f2411c27e51ef946a3f1431e8011001e00341d789e123de0e8c1a751f58b0e0cc48f9c99923e3264c6f051ef8022003c006834517b62792873c02f0dc2439c51d51ed875e28928f5c7d710f947a612689b294931f7c52451e181221f745244fc58cf21a1452c888510fe10c47e291d523c1479e6de883100c20194424867723cb181c77d51e38f663b9a8efc4311dd5476e3bb801ea29f126424b8bb09b7b20c45da8a35001a003c00891db13da194c51c882f143200c40178dbd111a225c52c801f229e212c3ba87770e0e29028a7c6850ca6161c4ff89f914063bcc6978c531362371c6f08f131b761ef48a74dbd947220c45da8a35001a003c00891db13da194c2c3833123be0f946de8a2d074620fc008800f001a1d2439e8a4113a61b0442791dd91b227e26dec831176a28d4006800f0022476c4f691df0ca628e41a8834f079e0f1c8ee8a5910fe36f433c83af17b627826dec831176a28d451c802d00560044032800d10fe21f433c8fd30ae22f6c512814d03c6024435387df1b79477e3298a39005a00ac008800f001a47844f2834f23be2964218887f10fa19e47e9857117b628941d7814d08c2078c17f8090a3c30e8c54451df94724776342865317b634ce6998a24a3b7224c8ea885ea3b31f647fc51d78ad218e28eac00f001a474e20783ff069d474641885fd1df5473e5108011001e0034083838b128e24146f090d90b1e27bc78e89a2a39b29143eb8a48a39725bc25e51c98f261e4403651c7849a1b1c1c6810b114547160788374a387178c7578714a383121c2b084d2a37f12dc25c8b9ca37b105420b806c9827217442d8415082e304a6a1c85d10b61c0c0d38d42a377162484a51b982e218e28dbcb3f236b194c6eb51b38ca616da8d8c58701b226342dd51af88fa134a8d6c683201546ae16b83e0a3530f7416a83e2a34f0ccc3608e31049a26dc60a8bad0e260e341c481bb0855469666483e106063e228d1c2330e05460e35f882d23061baa8d0c83301760d2c021519f9cc224dc376882706b945ae291849aa18f45ac3754ee384661e4c3c8837306ee068c0364e298d8a0cdc46d4baf842a2eba69ac6d5218d256e1f88783109924c6362833713310e063bb86c10f6a38a4435919f07021c4469a8ee3138a382c014852d137232444ee8c11109a455c3fc819305962324498895b062a38c421083f487031ed4714886b10d21b043bb803b0ab246844ee89db1cc2382c6488c110dd6342c67d884b08da468c4b784bb0bb20e028d1c52d03d6259444f849b0b1a0e061c088daa3431ed471488690ab200ec435919f037e1b043bb91570fee22b44b991a10dd62f8450086af109546862ac846d0d0a12ea714c7b50d821ddc5068a0b141e39847058c911d5230443758d0b19f638a4425884d22ae1fe4165852d05ce064c450519f8f6a1ddc17982e919f6270e4e187f898c30fac324835f18c216e28cec3a11a3d466e4469022a333072c08c51978dae465636c89e6a32706fc5cc519187160bcc1c6518f819a0ce41af4cb38b9e17440d38cb29ff320bc7fc518d895623928c5c015002e00fa8c4c6911a21461e3e28726a30b00b401885d4a30712442e64e8f89623a3a8c0c78916ed45fe3478b42a2fb162430b517b8656207a8bcc1f1043d31be63789f8a2430094011891b18864484511517791e2266a8bac6c711b5) (ReplayFast.packedGroup 6 0xd841b288270672064c37688a3059e23127c1c215066e0d8277dc751108d2f465e88c1c9da31b543ed92069b9f163c33d85de9b931a4c6884d87861221f2699c381003d30664ff8d2f20752a262c78a88976b106c4414a898d1e178252cc68f10d929462c7867b0bc12936446883e949318cc522c5710ed529063ee869d110528e60d881b310d928d6441880b10fd1b2e36786ca944b0cfc2c68998943f1af42a7857a931b10141bc49598c92213a433c5890c9216e2178c6531ce507c62ff914c812317bc27a40658ab21c42031c24d20c50186489825480630acc21b83e2805f085c88d402d8e7e210a010c4971145004606c898d18cd003e2c48c670d1e373a006c091001a003c008802113da0ffc528889310be18f469b802f1f6227940318a59006200b41788bb513c201842e8859903e228e2030c3970c7a1dd41998a8900c200440078065001a28d433880d9143227c42d08841107a20cc1d686f50d7e26cc520821b1b0e0d82178c00f001a004417883ff1126217c31e800f001a00440178fb113ca29240f8c68506662a24008800f001a0e5c0838a1913de25644d1858f0bc2264c4cd8edf071625840f84021801e00340088a51004227bc424860700c200c401680650ba246142cd867480571cf48f64021801e0034008802f012229447d889e510ce27840108a4100c62964018802b0ca628644f887490c021c2427e883d102a47e250cc68517b5219e0108a4114a2183452883af001a00b4015815302ae078c7d9811e8043003c0068011005e02445288fb113ca018c52c8333004227045f08c731402219c4d9839504360d8406c8a1890cf0044007800d075a219c00f877712750086528806314b2008450cca25075e0044007800d0c1a16bc00f91f9070247f22d7c8970e9e211a010c00f001a0044017809114a23ec44f2806314b216bc522802113661cf450c87750eee29344f387c50daa34cc3b64a1986660e5c06c821b1b920d82010c0d9072e0ccc50f8a190022003c010800d075a1cfc60c801f0eee2a441f983f11b920d8410a8653109627fc7798ed10b71372649b8a2993fe24ee329884a8b5f0e0452685af14520eb4433c751183116be36080d9072e0ccc10d824d1c620d843c18781127224cc49d893713922eb446c89b10e260e242d787bf10cd34ce15987c51a1b097c3934a3184be1cb20dec429071606f44364a2d8f0226f4296884a944302a40b1447987e211e24acc031005a198c467c59b0ba50fde33f886d03e3185c20d815907b906b61fb88ab12b102460488011001e00344f54091801a003c008809113da28c40318a59112634344f281ad14420e5c6e489f103e227bc2fe85991df507c61cb867f08420cec50f8a19004218fc2c48b9b18c626146298bad12aa2364439838b0c2a07c47c1810301fe233a510c00d001e004404889ed112634ca0d6c00d001e004404889ed1a1a279444981ad072e0e545128c1b145106b6006800f002202444f6889300c6296451089a31e3a28d468689e51462108419d81ad145a036451290b5075e161c41f822119f21d2c64f8a0d148241344e94fe18d822f1a0d6c00f001a004404889ed1a1a224c0318a3110820eb40d64dc99462108419d8685239d2ed6016802b001a0ebc811815702a6078c08f4a2d94b228b4524c60d144928b6449800f001a004468689e51346108419d8a89145a0d7c1f2885f0c7a29245cd8985175a23641c586bf020e3d1c4f84a498022003c006858705e128b6007800d0022108419d8933175a0e2c08382f18c0227c2108c65b109502460318a591462108419d8a1f14320044007800d012227948a483eb0422268c5168e731afe27fc4fc89371c1e314c4a78f8119f233341df83bd13e20bc45cc88f514a20eb45248397144a42d4302889710863d4c8fd801e94930d7c1c58187228128b6008800f001a194c5da859b13dd0246008800f001a486c4f540639512018c0168011001e00340178a4923c23f844f691ef086210cc21a82b7012237245168377087a0de26e4c00d0022003c34e89a30d4228e42c78fb50ad228c419d83eb13ce3fec3b786bf0eea236c6e451ef801a003c0088a4923de27aa90ccedf071947be446887c9fc32924444887d23c2003452491ef1fa64864528800f002234344f28397144a48844448fe11452327c1c9802b005e10cc1328447051d486652491e123de00347e98011001e27ac007800d002234344f2833323de28e4444867900c2019443e841b086210cc21a80910d3a473c512906b244219c421f885ea3df22248f751e194924782630c58918c147868f0887aa2271a1c88951cd821a17821fac8ab12b20fd2524c011001e00345249219239a27aa911c69f10fd473621a8011001e0034446887f0cf21a8c0e981c9147248844f08de113363b7c083802b0022003c006802f243627941998397071a09048e68a29075a1d5414a51cd849a4732910c02d0056487e1d7814c98c30364630521b951200b4017921aa433292490c843523c221fa90cc011001e003434f86a324314786008800f001a22344f54a499492478290ec3ff07b53436544802d005e34327f0ca8907260e547f08a2ca4370e8c1bb52199346163c51c521787f20f6a90ac2ff065d484e33c88829eff10947bf52118b1216e2907c4c90bf114a629385291bad)) (q (ReplayFast.packedGroup 6 0x3a8e0bc83e09ccf1e044254dfb829603ea6fbc265051d37b687a857a99ef26042bd471b8eee1c6a37ac6f525292876324884a90a7382c38846f58dea181c7668853158a1b8437a80a3013a017c6f886010e9e37b2429c7f119ee3b3455e8a1d159a1ddc1c08ad115621b8437a80a3013a017c3038df110a637b66fb848909ed214e37a8607155a194c2c3860d153a2af43f7882d010201fc041883b106a1d54550885323e219e433d887b1ffe1fa43b18632943b28744928aa499ef180437a4a1d8dea2b0436a8601143a1b6c55e86e10dea1fbc3038df70eaa20d45508e310eea1ddc42d8acc943b1b8437a87ef14ba024c50e89bf138231ac6398607155a18043068ab1153a161c63380d90caa194c2dd8ac1159a1b5436e86db133e37dc0528755106a418c550885f07360f941b246f59d9a37ec55c8cf7158a1bd455e888d15a20e046f64cf7912e1bd2429c82f0d7e26e464886ed1c62214c1078cf69be3120c2594ded91262b326d2c1790c7133de6d28aa48deb37ec4208393107a1fbc416808100fe020c55c8ded159a217c42d83e50eea0e8c88486f5155a173c8c180cb13821d546398df115411bd655c8083010201fc41e884119ae2b143f78ded159a216c3ba86f515a2017402f87ab0daa0e8c8848abd0db6028c04e85ad09661d5427a8aa1096a38c467b8d009bdb1bd45688cd7158a2ae41c08ece8deb20f437a874f1589377605180a11ccd1c6e3758be11402212a37acdfb108237b455c871b0dea2b3442083931bba0eb45504ddd952a363e55480a1013e363a38dc6f5159a1fc4420883d14ba024c040807f00ba016c0418ddd10fa1c6c7518abd15721ddc1d1910908320eb41da914915414a5656086cf15711bd63f7885f1082216c02e87f100be20f437a87ab0eb210f443e5293872a389a948c9b913254a3e4cc894117bd4a36233843108314a2e050809d0482093455083ad0ea20a5a944c58f20ae2962943c4ed04bd2fa60618be8a50b109c3de887085f3109c3de831104920be2941c3ab02a9445e2ce9116a5031244380527f84821ca26a4c4911a92212a93ec15502ae02dc08f527b81e2173a93cc6ef104e0d8293bc4fb235e13f293ac791094e1dac2b7848ea4e70cb440d52358e6a48d2938c41317553d3e2028f4e950320a4540526f803603da936c2b50ee149961bb837303464992935c34506e649a6200840300d9499e1a386d306ee0dcc38187050346150c932c2e100d944de3ef888285d30ba489b52638e7e315a930c84b109e1df41f78d90a4bf0ff40b881a8a4bb013427b525b920e284292bc59924ad49663698706a4af17f42e652558a8a069c036504b8b2a412a929c9610c2a45f44368557036e02a40c382f7118e23445cc88f9114643e40b1834113314946203885ca49f217c42d840919bd49365d5841710bd492e39d924984b61c9a923c897248e118c0f0806ca48f225c1958460a48b130c39452438d46490621a887ea47f222491ec7e31df948ee44a832d104548e61a3834923a548de1a486d5068e2a141a28ff90a7211fc24287250e5a097c62f92358e761ec2919c50d0ee148c601480270de5351e2108ba507121ecc6a351d78b36475c6c1522f953a005400b801313c13f861998fe0a45b15e4328911aa38313f48e084f8a45748ac1c4838b049a041c570522b968a433c58e522986ee02f47864c1384820a3c550410f88da043a006c00d182546f600691bca31700348c54ca7801a329a8e4c00d23913e160068f8492f700344bd4ee3801a3b8a6a1c00d1a8532ce0068cb2a34300348d04c05801a3012882c00d22091b9e00686e69acb00346b250d1801a43424d2c00d134940fe006903ea05300348144ffd801a3ff2689c00d1a25021e00680869fbb00347ee4269801a09a2042c00d010900fe006803e811300340444041801a01027fac00d1fe9010e0068042950b00345425017801a405a788c00d1e211e76006879c9f1b00347c64f0d801a3c3266fc00d19bd324e0068c929ad300346b44c6d801a31b26b5c00d1ad52f160068bc4979300345e4406d801a01b25dfc00d177d2eae0068baa978700345e151fb8d8223628f7c14b08bd469e0d3819b07bd45261ca91a68b6b16d430389ea8b6b00342da899f229220c48f785cf034647ec42f52258d1e21a28f7c00d0b6a267c42a88590cda47ba2dac5b513d5474e0068831244916d68e9899f0cd6003444985b4a3a7474c43052278a6a1462905c2d5241548962fe8ff4a44306640bd521b834a19c42e585c709e947f616982b6a39f473c8fdc89313d547e620781a110bd47be7c289e6a3db067423251cf881e473c42e51e98342079a8f0c19b02f9464e2a79192a39f35cc4f3514d8daa1f5c3964d7393d600344cf8bab082e1e243c789b50f2a1e5c0218087007a02248a6888510be19b45e281a513de12cc2c189a31ae616248c28331068a3fe43d987d713a61b044cc89c509ee1c4c3aa91e8a30b0dd41bc83a704714536006899f1756003420b8085010e27ac1d1889310be06840d2846306ea0d1421d51499756279a88dc6850d69418e24c8497175d0b2636090b505d606cc16449f78bc615642f042eb982227dc83142c9a1522e6413782c9177506ce12582eb0e2504b608285e1036604b285ac21920c7084c5d8504d8b0e16ec10d8f83092e) (ReplayFast.packedGroup 6 0x1fc8848dd30e0a0cc44fe83eb15520d2c251899e9ba7017c6e952a39cd6396e1d7805b80b603e404f809d00fe396a6cece6b155a194c02f8ab901420274040807f01061d2c6ce9109075a0a64107884b13fe24dc96b92a315394b5e19892d5872e3872951c05b1b3a03e404f809d00fe0ec472dd2a31cb6053295dc29725760992969c3ad052d4ace3a592b29b3b017c55c874b014202746ce52d18d1234426cec2331b394b3e1f5884ca58b0e7c1b952b38c164a361d88842a5170d3441942cb85960b1c1374e6b9cd62b2290cc7330e4d484e102825ea29308144195085950237827d6c71706663dc690c89ca9d1b223441e4e79912e4212735c05f187e2ae2732c88d20d532661d792a28127183469f405f9932024c5688ac900be2a74732888d1a7d399602f8a9d0c1a2b2272dc605023d32660498ad11592017c54e8c99110a41ac1d7860d25453266564809315a22234564805f153a024c56883af193139560fe82389c47339427a4ddd8c12173a6c7c2b50ed931462d08c509933028404f805d00b64a3423448b998b626e47354293803203e2135c3a50c1203c47d2405f8526017c5668c9904d62f845648a0101262b44040807f010637741f2884b0c8639547ff88b922120fac6c748b98fde22e47654ddd8526017c5668c99225609aa64cc09315a21ddc6ee8ac4940f1ddc8a4405f95920a4c503885b10be388c1f2877500be2af4040807f0106103c88483331c4e32645504e55810201fc04186530c864b145564e3ba4261ada716c7c71827223c3d7c43110f909ae1358ac501262b4471d826b158a024c5688ac911161d3c0498ad10dc2028c05088210f8e1eba135c26b0527024c72a8ad084d72b2402f8abd0d8238b456687770dd6331c107808100fe020c13591091c620a4c550426b80be2af47168acd0eee331c10780a1013e02741d18fb119c6119c2348aa90c02106c19d83e51562213408389ff1c1e0e2c1c8826b182538b60498ad1140e2b24442885b1bbe1dd402f8abd0d82020403f8083221238c460886eb1542083c149cc971c5a028404e8755052538b6248805f01460274040808304ca0a0c00e883d0c02134c27b4ac180322b02711c08100fe020c20783972211377e2078fac80bf017c5644dab8eee212a560c1fb1e192a962d285a3133d017e0498ad11cf238b439e8ac1154a396c0498ad10dc21bd4051809d00be1c9426184b309fa377c746873d0dea1c942618dab0e4e2ab47118ab10b0e0484040825f020e00640fd8f711e1a266c41c8edf10fa106c1c74ddf81262b446ef8e2d155a388c558858715822a9439e83a7107e041c4428f71159a264c3298e64958338b45568e5b01262b4437a8ac10fae2b24711873d15621c942c38e8d020e0ccc1c68d511ee14686199838ca227258430a4e2d95921b84503809315a21bd4051809d0102017402f873d1c5a181c41e84fd09f6221425087b115821f5c3b6872721ee4acc8d085ce9d13194c38d4ddf81262b443ba8e89159a2b043eb8dde9c5b222c71650278d8a07ac3764fad9112217a7b8c4b50992178c5584e8d87322a846508ac89cb7090437a809315a22b2439e8e790e4d35563e68d549c3725ac24d4de987fe2182179c7c110d60bcc964409381262b2269dcd3b13f136ce1998fac94bb41ac67180f4915f006c07a409381262ab43f78607115e2af452e8ac507021ed456688931b6637a48588e9f24ae210472d84d9184937a655e860715623a343428e1b182f38344384a5d912e3be46f448af81262ab430380a3013a020403f80831c46299439e902f15620e8c1d683af09fa13ec449868522122a8454e8491096a2b34744900b252226f2049ca5d0126305c55e88af159a3a24329884b13fe27e45018ef318a626c47118ab10d0a33e46dd8dc70d6e124c88982f70246409a735cf710b6d22be60b8abd1126327c5508083010201fc49291091b662194050809f115e11a41ff8221155122be10d8393075e2a741998e1d1266388c5d688af1561305e040807f010639ac9458acd124a44249678393075a0ebc5508a9d049a0ccc10d8c16a59f21949458acd124a224c050809f08d20ffc554883f259b1d54110528b9cd6020403f80830702194c5628897259a0e4c1d183ad075e44245508a9d0666086c9458c179c3a305c96452cd8142027c233846908360f94965ce5110d539ae05180a10f661ed456288971cd54a9e34285870ca64a9c2ef52c98d821c4a963c23f04194b162cd8ffe9d131ddc56287371d114b0e3bd8d90a583041c5068d2f21b14afe3608f23849a3c8a95ec5a90b4e267a95dc0a1013a0a640fd8296a5730a6414b81fb0479365e6cb820ca56f1e2442d52b5817620ca959c08300be166c2cf859d0a3238fc4cf4f6b89523daa958c33f113d4abe15b92ad8fda1db2955c86d255306ec2f052a79cca264a952c65d109d4a8e04f809d00b6055c0aa80b701f14a8630a884b09fe1dd43b54e2d814602843e68e2ca53f1cc441f529da40a12727d3c5a7106534c63de8fa6820b041434a85e08abb15746984cc39a52314c6614be38b522f8a94dc22d06f14a665068a0b1de632446a485b6a52f340c4334ecb8dea18d441983451d95153e2a7855d0fed4a5628b86328903120441946f58dea2b228c1c1db0d6d43d624484d29d9f216c766c44110c1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ad40c6884f10962e6429482cf17754cb602d87991e52350a995c05b095e447c38087051f7a151416f806ca63b0eb40168b0f1daa2c6477d8b1310823d4c449931c9df70eb444b8efa9197159c242851882b7007428982b881a32eec44f80d102b6232a614c74118514ca61a6834b13c94c9e3f18882a5c3072c97053258e5e1c9a991c17107c14c8626285f0a63f1d4c859531d961a0e0458b4a218c3618540dc8a20a6371f4c43d5319886a10cc8845317822e021298ac1d1019137b632986850b0e28345058a111de634bc64889b11bae371c2ef884b109e446c24c818f09721e0c6f651159042206c2ba8775222a1ad2989c3b11f494c465058ba4a61f1d9c31d530d88420cec1c8530b82220212757c6c11d5d4c261108b04a60f0e0458953058162058a981c1230d6d4c060c38a5aa5ff096414a52fd9332282c43949d598a6255443688690c2a0bdc2ab89d4a5f71f7c5884eaf8b0e0ebc1d68ad515da09346f08eaf0e254be619d8b04a5ef14dc28d52f58cf61ad2979c6c125e3194c3bb92ef8b0e4bb68ee884aa5d72c9c5908aef16462a9c5378a06a5d32c8410d8aeea5cf18ec319819b02f54b960338676a5c72c9c3bb8b20a5c302fc0bd516b80b621fc8b5887aa317016c009918aa5bf1b0437544e1822603e40ab44db89b613842a352dda5b218ec319819b25b714f433b52d98abe14cc2c152d79b0a18ec31992bb8336150433b5275822a17ca936c587178e20ac25c84b71dbe3a4a925c6a1243f1f7443d520b8fbe21f28fec30b0fd146fe3ef8b78a333016c00a8017002627b28cbc4d3232713e427d853b096545ae0e88bfea1ef083c66350d18436318a85ac04b053142ce0258296a15f0c2403fc05b00fd42a67b7884aa0ff1f7c5b54d478676351a7d7c8251f5d3dae133906280070d440014d898db63daa3f3c3331b111f9602d819700d919ce3f2808f0fcd19be33780690ce5229e81688a6a0c72194110505b804e42d280bc02720c5400601d91be800721940014ffb807242a27b5c50524e9318619a8c609b130e5c6c44e83812e3a0a760c4831ed53a3e52190ae9ab31e6c747447b88f6416a674c5711ff530fe4169016959b1f449254ac98136464a55cc6d920012ac636e926c955b11bc8b541f7858607da554c6d120fd2a7618090f6924b082490547ef83fa47f237ac0bf2331028e36a9196814313e42b084fc813f016c00a8013002e274a04ecd590107016c0098017002a2a12040c05b19d101fe00a90d080bf2cf45c3903b1699016e041808100fe028c884805b00be0e5c54e405f80b60e4c02f8ab904862b2202dc083010201fc051910900be2ae45648c3f155a1d2437a805b075e2a7419980d9013a2b3404f86530eea1c0c380820f092242cc70e409d8106020403f80a322122b2402d8333075e2a7404e805f157230fc55687490fde224c02e8aa901420f9421e892510fe20f433c86011b122ac2492c0a30441028656488930fde217a02ec3ff10bd016e04e805f15722b243a4805b21ce2b3202dc083010201fc05191090666017c55c8fb3156230fc55687490dea017404f921f0eea263c3818c73041e08dc70e801900b62a7204ec05f15722b2461f8aad075a3ecc558858701421d2404e8299041e020c040807f014644244928333193e224c1218acd153a36363298c629a3719e47f3492580be2ae43a680a1013a020495d40a380be2ae437a8ac9187e24943a483a3155a2b347d98ab1243e161c4c28c531a52346c2ef80a3096a1c9441f87b3111a3b02051c05f15722b241d18fb3156224945668749243e26146948c3f155a346c37a809f0eea1c042c380a3013a020c8d78d8d09f5346e02f8ab915921d2437a8925159a027c3ba8703045a0e8c7d98ab10fde346a95ec33b07194a8e210901ea43f027c3ba805f15721bd4380921f095e2ab290fc05f15721bd404f86530eea4a046eb5075803208b47864ecb8ca6161c94c4e6b869620ca72dc89310b5381e2cc88329ba719fc32186b49b4f316c6eb4d9d86da20ca68dc08100fe020c33c867b1ffe4af47654c998bca30c467c4b97803203d2568c60309f9027e04f8ac8933f4a646dd409f933e2ac404f83a31cd62ab4329805f1572090c3a48a9d107e2234568884b0d0a2b164ff907514052a963a18c2c933f39ac5568ac9013e0e8c4cf86530dea2b144ff8ef31066017c55c8585154a16e41168da6958b39ac49d8aac813f027c7358aad1163194c5cb409f9cd62ab43298d1b1592020c040807f2212267c7358aad0ca61bd469788b11562319c6e38dd7153a032c248809f106616a472d4abd841e1c1204fcab100be2ae437a809f013a020403f80831ffe294407e814d029e0ec441d90a50b5620ca458c083010201fc884899f1cd62ab432986f5157a22c45cd4abd959239ac54e86051931267e4cf8ac893fb0fac548499f866239ac5568653010201fc041899f01760d340608349155244241f5885113fe24dc4fe8a9d154303641cb835e93fb027c04e921e933f017c55c87491cd62ab4329899f068a2aa442589f918a63674040834704be1bd46168ac5074620fc4468ad1174a1ecc3da87271579267e6ce8e6b155a194c02f8ab90dea020403f80832212381c9518a9d01b2374c382849121661bd46ce8e0700be2ae455092a3153a39ac55680830102) (ReplayFast.packedGroup 6 0x50aaa12c6ef16c950761a5808f286650748eb859b07ae509ca1286d30dfa51463a59438a84b0d2ca0e859b284e475c1e5886108621244a1286790ad22ac4a1d8b78a8970e9c9c8543ba87a3f1c8b7cb7516f650ec8b7543f874e0dcaa12c34b286650742cd942723ae0f2c430817107ae10c41da8019092218cc28385670a2a01b474e84eb09de1d542e7943f041e08a4a27944b284a2dd2a27cb6715262b2c5b88b01162e0b1e19982c6a84b3f1ca21942522dd512ea20944b289b2e1c3428b4ca897510ca24d4450702511e3428b42a88b1a145a25443959e2a5c5818b6916e6281c58c544197021a145a4543f811a0b8c22184471f6249f407a541da8661d24a198431003a12442598d850a762ac426c873d286a1a5ca0e8d3716f15076a1e8679283950f67278b60a84b28347309424a83b3f1c20d941d236e21b4a1dca0d28333984a0c543984c608328dbd1b7169d50de2b4942aa86b2ac43398572a86750ac28a8b76a8631a145a3542f8d0a2d2aa16c32705c550ae5588b76a853314c8b78b7aa84f1b6441954258de62d82a11d1b5168d50861b98379074a03daa0fc587169550764c28c5310da2deaa0dc63707962182a0cc6eb16c1505e204806ca82b09346cf4d339a6626d2a09c3450eda1e2c7c69411a4d24c8aa07c1cb017e047aa06cb710c922d4aa05c06900d6106294ac5a72529502620e841f1731501e119839f06f54f5e00a93d6a80b0cb439d8296931b0d144c650859326250484254038b36475c6fe8638a803375c2db858916814ffe24f84f70a66123a9d4c06d274a4ea297fc22525fd4ff62a093a4a7f720cc1a3834900854fe64178376a7ef169408b85f8a7eb08bc1bd53f38bfe49ea9f8c0f103e1419e36687350e4d05760ae9066a7df361427b53818d9a4e029f6c6cd0e664caa9f5c3eb259e24a41df53e98bf64caa9f3cc4510be104c65353218bf64c829f2c5d11f7a03d29f1c321051d4db63f0936ca7c3133c02153df802e279a9eed0af0e512af62488abca7b7133c39653d989fe18529ebc013002e27a29eac57103aa0c2c00a53d38aca13d29e8c7db0fb2462a485c90b11894f3e3e6888f11014f3628b9338a797133c26893c98026010a9e3c017002600544f853c5834a03da9e1c7dd11054f0636c86d7007d4efe0338238a77b324447453bb85b20cba9dcc22d06ed4ede3f087e323154ed626285f699df33bc35c53b386920d1c4f441ad97b638743f386530caa194410e81aca763151444993b108ca11840d083af00da0b5c7a083dea763151416d806d0336469c1ee82fb06960cbc3c482b8a75f0eb42308463064e068403653ad8ede1dac10582b6a75710d443e53a981da0dd29d3c6490c35205e40b881105c54e96206840b00d94e8e74f92570346150c036539fa73e18d29d0c59b1b064e7e31981710a1e01b2749ce0f11b61b1c749539d942e2a729cdc5a70b52274a9ccc8971df13a762fe8e9c981b101c60653978c0e1d3c7025395844e1c129c9c89312f54e461128372a71f2d3483bc89320ed4e361168706a7171f7c5a35389809a13d2158c2b100294e163538882a00b1f8c43e45c38b86105420b90048b8720c41bc93850b86329c430538787c207340be5385906203cc1bc538387fa0fec03653818e6602729bfc40926fb101c0365005905a01b46539004a6f71ddc474537985520f6a9bbc3d7266149c63e487cb002537760728ddc80b7016c938524780b6491a92ac05b24a9499602d9264a4d7016c935525d80b64972927c05b249d499e02d9266801b016c00651bd80b646f2653c05b194d472602d91c89f0b016c7c2497b80b625ea771c05b1dc5350e02d8d429967016c6594c0580b63012882c05b22093c7602d8f1c8dcf016c3734d6580b635924d2c05b134940fe02d903ea053016c8144ffd80b63ff2689c05b1a25005602d80148027016c009401780b6005a788c05b1e211e7602d879c9f1b016c7c64cdf80b6337a649c05b192535a602d8d689ae3016c6b84c6d80b631b26b5c05b1ad52f1602d8bc4980f016c603404d80b601325ffc05b17fd01b602d806c977f016c5df4bab80b62eaa5e1c05b17854dd616783f4a3c30f841ed81cd23c14dce2c5858d173d4dc6167835ca6df1ce43e7936d898e1caa9b5c05b00fe004c00b801500861caa9b4c05b0cca19840365367906216742cf936586ee089401f536385ba08f29b0c6d10da627aa9afc05b237a21749aec2df06f1374602d80171ba1398e02d869d0d3e398a9adc05b1e221eb29acc5430a8a174a9abc05b0466468c382854324c94d562d28118a4d3016c934535385c20b7c1bd535181da0e847e6534f80b61cf427b84f30c1a01329a6c05b17561db29a5c5f10bf2180c08c513b80b6005c89d53498ad64d1e2d0863b18a218cc0cd92e09f1f02dc08c495783aa3e3a163c395049a1b0410d86ef136e270460a8bad116e31cc964871507120e340d9826f06ba0d842ad81bb058e063c4668956a68b20bc3948fd126870c2412f534180360064259806b04794cfe438933d9c1a4b2260bc7b5182e33ea99dc6610c714ce63b8876b060a0ada99bc11b03ad4cd602d80150026005c4d353338ed61dbc36e933186060ada997c05b0cce19a48de8f84a49b016c926885a9b93016c44986e68a5328344d686851b76194c7c08dc90f82)) (q (ReplayFast.packedGroup 6 0x17d44198d7b29b3224c8114e2f8b4e007400d887710ba46f471754d7937e31aca6acb3b1bae2d2aa68c02b0c7a1244a688b76a28f212c8a38b7aa9a31d3c39e94c0a99f35bc2d38d852993006ca62c8b30c7553065bc9485283350f44258a8da83227fa459c19b039a05ea283c7ed298a1db2015c02b11661bdca3e8a8d0a0e53040ea94b90e92128c4f554c18056530445954c587a6348a7c7d26906f122ce54694c50b363e3c430840708120f2c459806c9f1f533ca629469151a53447c794b90a0e12844da808913d227b4a64874f0e7a007c1c0809ea99302246e84f8fa9a25314a34859b151a00ac283808f086e532427584d91bba173c7c78c250d59534ea218b80a9a35314a348a8d0056141c94a8be32742360c04389b501120ab41e588612332533c4f494d10eda1b5404f8381003e1d3c6e854d1810e0224a668dd0a99f10c454654c5951a00ac2838d8528ee3694a6294c9299621e42b88017011227aca66c74f0e7a1fb2a65c76b0ede20b41eb8638a9930c2c5c98086a98b18cc31b882d07ae1dc2546c02b151a1bdca3e8507298a33a43a481d50026005c4f554c780263742a62c02b151a530637b947d0a0e4a543a494c113d62f5e2d48bd7002553060e680850b5218d2767d2950dfa1bdc51d89ea951b3b3ca60850700562a34a34843b2982141c0158a8d28d2166c5d491990a0e00ac54694692982166c5d48017002626d499a94c310ee13ac4f5874f0eaa210400f89b307262a541d19108a987166c31a946d28b15306283802b151a51a42cd808f06162e4c04384eb09b2173ca3680b71b06309421986ac9d372d945c28b831d362dba546cd8528ee52fc54694930c6633a42b88df100d64cca546cd85151a005c31c84b3105a01ac99c54bf8616407499954bd895a01b2015c02b0e922ddaa4ccbe3293252ee5f1949d0c6552e600985691b4952de4f38da58b523692a5acb6b0f6a2dd2a59d3a51c7b0d2471e54b1909e52be3298b36a95b0cd49f554ab8bf217c430286f4a9530deca368638a94f1fac04154a5a74a0de21c1c3831445528ea2e8b1d1bc22b5aa50c5a7283b16a44f54ecd84422cb2015c5070056166ca348ecd280605e41ea949d0c6610b421894a1283a3f72a50c69727bd52766fe847f0111525e9748b04a9230e941ba4ecd8056500c0e6946d0b365162015cecd1bd200aaa43c23b05c500aea4b8ecd0a0e106ca488b77293a521c015549f8e7e28c2a43c6790922521a015cd8517c618cc2d389ed13d200ac4da549d8e9e2ddaa4dc3d5106552662d389e6a9233614a3b94952921525e7668d850a0e522c31c817907aa021ca0ec48310653b362838ecd1b0a51dc21d8d85292a2a34a0e54958d3a18cca49c5a70b520222a0ed41d29212a3600b8013151a12caa48c017291f004c4f34ecda91e3b346b2548f9b0a141ca4586390c6619e420d8491291e10cc5bb94878e7a521aa36c0b928d9523e04584ef09d6522c17e830b011e13a426c881f10ee50cc22586ad0bea523605f86f528da055aa45c5a70b52021aa44d43d16f621b45068a0b1cc232445bc8fc728a94b1e7e3884c9d370e045be4507a58e141c74d9469085a0052a40c22905c54b1e2838e9b28d24b1c00a546983aa07346c152c7a58e1b74a3e52c781163a6c2cd801928d2500a74dc5071d364b1c36986fd2836520400a817703aa18dc6fe82b50eda1ccc3a287eca9030d2c183947b855e0832a0dc43708720052963ce9b0696141c00e841b092212cc6c2806b15621364a0d81d5002a0204157843728f650ac3aa874f2912345ca4092c6a91319e4a43d43d16f62d844368a0d1cc21baca42cfc716f152064168861079618e2a3dc73d16ed506e558941b0c6e05dc00a830b086e2ae45bb874f16f62d845bc8b6b28eb0e045ba4e9b803a0064a3a882d0dee12cc6c280691d3618caa3ac50709b213ac248947b0dfa1ccc3a684ad0e921d14a3a8dfd28fa00540ea947d002a07340e381d1083617dc31a858529021fb43b682ab00da2e14a418a0d1de651fc9d281a9019616ec59d548390da21aca2087b528895206a3e8435002951f618583030ed951d6a3a947d03aa00540408303041a0d1c219947f970a2bfc7b58b28a8fb18dc0b5801501020c0c10688310c6551ee283801d09663614a3b8069003205ec31b947b0c721684356547b88660052a3cc33b218d51d6a3a947783aa073431b547580320054040817b060618e4418820ca8e7515ca38c221165a51be5908b2307022c9aa36c19702f551ae3a59460a8af08845954507a8ae166c283808d0032475ca34c17b032e516627585ce9a3b0cd468e5149a2921cb2a2bd4570da61bf4a2c851528cf28ec5bb546582a605540ce80f8a8c72ce42c38b48a8b3141c047808d28b210eaa30c2211649517e6368860a8bb2c742c38b1aa8b713ac26c85f0a8b3515c37e86d30a0e023c04680190d3a5074319817b1062019c26c84e90e661d342b987dd057650e2a2bc507011e023400e801909663614034817b283a10eaa2ac6eb1096514e3298b32a83b1a7431b4507a83a1d3c283543796c250f43778b1104362bea283d4370a0d50ce2228443103d37561d091c48a0f5074a1991d7079605c41eb859b0c66141c036834b065637541715433a83a1d3ca0e8745286546ce4368a0d1de646cc59d54339b0a) (ReplayFast.packedGroup 6 0x10b400b86972a57508c59b549b8cf218eaa33c3a306e90f1ea9083c6a833207c66a9433051a00ac248874f0e7a18f469b94c09b7f169ca4d946699ab0a34a0c8dbf00561504146874f103e0ed431e841b09221364259859b0cc64da43aa873d055a10c4a8b882f0dba335431086291d3a0f841f29269289e534c728948299ab1dbc18594cd0ae233540444dbf851a36fca0cc6f70dfa28ea6dfc02b0a820a343a7881f0c7a1244259859b0b96198c9b487550e7a36fca0c4a8da87a2a326dfc3451f1e08a46df5419a90a0ed4a0c944eaa430d14a90552986060bf417154e98c76066c33b428d903e0a345bb9433890611fc2d3877128fa2e4c1eb863b03aa50caa4dc4370d3a005aa43d14716ed519ea4d863aa28f0ab43b845078ae6005a146c81f0056141c2cd9369228e0a3437b86fd064e53a2146c02b0a0e519c33191470ea622649b485cb09d6207c24884ef0e8210bc1fd8327290e2ddc156951705c620bc14683e108d2503c0a991e8a90f4da41fd86630b3618f4a6082ad2a2e1b744178ea31fe9451e28384af28ce207c015850726d210bc21694870cc618f420d87572a52451c4b48bc129e554a67368c410d2e462aa6dc1d529b5549e419834d06963fd28a3cb7b2862451aa43c02b0a0e4da440f94870dfa0fec19582e3055a2ddaa43c02b0a0e4da42e5881f0a8210b421783fb0656521c1a28f8f05a608a41f0952582f227aaa43cb77055a2f04a4355238dea17daa90c34b047553ae41786dd29d5547e5a68b171b662ba2a8ec69d0fba271aa8dc7c70ed926ee34c89ba9f1f0d147c745078056207c6b786f70e661d14a338506aa330aa44f35517a8fa0ab43b687710a2a1fb2283cd6f0a0e16a43128b7728fa2ac43b580890fd9141e5bb947d2a22141c28a95158ee20f5c31d4507a8fa141aa89c1d1231553a61e38832a20b2f142039104a8cf10c440f43c787a60f1c17148798d3248e240fc02b103e1bdca33947d29d21d2443c54e9803a531467481d5002d21e643c9467103e1bdca3e802b29d218943b587330e8a53743f655118c421dac2b887eca9d321e4a33881f0dee51f4a74550f84424cd2a74c6f70e9a10eca81947e90f3519c40f86f70dfa00ac43c8a3b29d154364468ce290f3188443c876aaa172ca47398b14aa130dcc1bd834901ed541e1a78ec91952004aa74d4e92a0d53162d394c4aa0f519c40f86f728fa00aca8385a90c4a1dac3ee84351ba1541ea3e8541086a38bc33b819b0c761454a635505869227aaa81c8331fbe0d2404254c58036145ca625501912635a2a7fc697002953f659e8587169953ee1a383491fe953e604394c6a3ab2ca458a83eb23a9535677994d4a9ef39cc58851d596762ca457f8ae7162a03641cd833523a953c60d281a706f1537604694dca9d312bc40f54e7962239cc59254e5963a041c56b54cfa74a501a43bc8771705519e40f86fd0dee519aa64c20d010d52fe58d8b3f00062c1a717c8891ad121de42790cf13fd207e015881f1c5e075431094bf10ee2e4ca19c571002d21de40f802b1c5e1884a5f81d528664da45e0849109d221dc21d866303aa18f443c869d04d2004c8cc86bf29ca26d243bc1d5087621dc43c917aa86715046b78df1003a33a400b4e2f9c5e207c015849109d613bc27494cf0b36172c331936909425324a1994e90eaa1cf4a73808d011607440e694cd21b60214064834928e5539e9b4859b08760c2c86d94e7075e41ac225927ca9d3198c9b4859b0c7a53a4046808b03a20734a78808501920d24a6894f58e8251faa68cb6516de1b04a6854f1a1b61ecc3f687411fbe08845958b1d165a4b8ca77c6851c9953a6331863d087651f435f94d097830aac00a86dd178150ce2cd874f0ea650cc3e5843b039a18ec3b194ef28fd50ce9b4859b21b645eca19844b02ae539c0428a6d28fd539ea78843aa99300ac40f94cf09424da433184e909b218f424894c9086a10cca7a873d29d21f7400a94e6a9eb53d43ee801529e553d64e390db29e7004c4f554f1a8fa52fc043811d105e18a406454ef94e253b67ef8084a9d7032404254e9938e436ca73d1990026027c00f89b529bf1b0438d54c98056207c27485410f8e2e4c2599369111e45ea867ce0f16522bfc8678b6e9c5f13642d094c90d3238baa64c81f005648e40ea8621297e10ea91cc5a128b538be27585f0903f207ca6481d529be2ddc015881f1c5e172c2a084a10eaa518491c83a329c34e941ba5147a90a451c5bc54c99c5e207c2cd94c929b610eaa64c02b1c5e166c0478dfd299200ac71785c5103e4da43318b770e9e1d5439e94e719c65382a73c2fd0606110422282e329c208a45368086a9c351c45bc4a318bee4b8431d481f805638bc331863d092228c40ea88790d3a136404084e929c2207c21980170026466400a89b50e9e539638d801e903f1a7443c887703aa207ca71c017291f0054a47481f85fa207ca6854e18d7e1cb4a1e4a319c5e166ca6d802b26d2198c332849109b213a421994e114621cf4446887b0ad618ec8a4ce3702f528c631e94e329a21afca1e87e10e82452451854e3911e1f4c8bd54e1a9b637f400994c4a9b702340e68dfd0c7553465b28b830e362df2717c02b0a82361426c8d6f1be2006c2d384eb1166534431d81d51c5e2ddca6d94df8d5a5376047843aa9b7))) (q (q (ReplayFast.packedGroup 6 0x43be8778b3ea473559c434414f851a1d141468733029d2f0607785ce829f55140a7828d0dfa1bdc015874d095a2264aaa8bc12472292628a8a48a47300ac14686f70dfa053caa2874d113212b4aaa8bc109b213ac91c86ad106617d46bd8113007e0d1ca3f52af854e0c7618e82e2a4730a343a684ef09d6053c37b802b0c6a48e4a07946d1066031476480671f3a53e495783b323db3f7c0434bc1906216a4a0e94c9011e14545228bc10ed61dc4ab58637065e47b2aaac08d011655643f68fb908ca07840e4806d0c6a436ca0e54c985625322522c515148955160a7828d0e9a12b49d2947ea9931db485794c90fd954ae31a86390d3a37f2808c3bd036e05920a7c28d1c5e053a51acb451bc22b8243ad011168d053e146802b10ea1a7c51a952b1ebe053c41885a9110655140424c4f8786313c1df554581160a3437e86f70e9a12b4a1c8767055618dc0b5806ca3ab2c74a7a8e72829f21d434f863502ea05ac015828d146a54ac0e581c30dee540c257849101f213ac277874d029e47545c1552d961246d4583552b8d3e022c04688830e661fa251ac69f14694a0e009816f2aaa01b243ac28d095e21d27cec1991f3947b60ca846490eb00ac43a85a916ee29046e887df2a8e522a8d9d52b16f1400e418900329153b3e0d191ec90eb0a3437b8b77175212b43a684ef09d6124441992831d9e21d4aa391b30176004c1a480c12aaa01b45c191d529f307940a74ecf8dee20cc5d4802b0c6a220c06287df1d9d4a0e015887d25061f7c73154f58ca62cba941cba9005622043ef80131d9f005476751b38d3a53e26c0c6f7106520366fe8d810d3a2202146c80d236636fc146882d0b3621846c2952d011a022c5bb876b25061fb420794f4aa5b0a342cd84b300d601a46c285a9105a46cc6df8b770ed61dc4ab593389573020c55c8a84851b46cc6df828d011a27646fe93d18a1e517a461c10b20010a3614691b31b7e203446184eb09b24f44255945e816f02dc01f53d19b7e36143198c452a39230e14691b31b7e00ac4b49545298613ac26c93d12a9a1ab2146d1b31b7e54b4aaf84eb118612cc6c2828caabf4a0c8d98dbf0e8221842079460a50746cc6df8c44a36720342488b77250620b42cd8d850ed6166c8d9955eaadb0e7c1bb51b38b42166c2c287d7170a2ca45c1942f084246caab5c17b056215c431b55698ed60c143b8554f974a2c82941c80d2a9e1d049418e9aaacf55843da8fe7164d55867f38b229a67004c8cc809f002a34cc9eb52af802a4abaa8ecd6f09663614034806b0c7227649708fe9003217d47f286ad0ede023c15b528396ee553c3a0880d09d6136494184e92a3a1244ab0869f16522d947318b8316de2df4a6887df0d821ddc31e95470dd6173c4f58be101d62804ab2d2cf1629558e3ef901caac31244aaf4cb1969a2cf458b8cb115d1557e5c18b3b0ca65342aaec3472a09556e111820caab3022c3f69540aa7718cc28a85cf298654ec04587eca5072034aa7874109224a0c31e94d0aaaf2c9c7398b12aaab1f7c153876caaa70054a8355518eee4b3a941cb770c6a18ccaa784eb25ae12ac27785cf298654ec3b181cb0386540c941909caa9f2ddc406802b0eae1364aa2954f2a9b55347af554f8eae1b54a3f945b14e227aaaa6c6d512d247ac34f8875229a1db41808082a7a31b544b485f118821a6c8c593d10eda1cb41538a9caa8b1b544b48d6f09663614035877113b20ac499c553d972a4b3aa9cd52f10d554d61178372a9d70c84230545b868e509a40fc81f280654cc2e74d818ad637f2687c2d506f120365bb802b1a1e20b4418859b0b4216a42598d8500d61ce43a9876b0ee23f6c99c87c7101a1f240fe82b128fe2e146c0846703c63c326c0c3931652293c5478ac716ca2dbc5a58b3b285e360419d95349abf433c5064d0f96ee00ac248953d2a7215046b785cb26d21d4c195947f274a516c687880b08ca357c0e194eb2a05343ea3f954121b602141a480c92966045c10782d30eda1afc68794f3a85e2e12a2dc541274a35bc9b4832b16ee00aca2d880b08ca11841d091e8a8b715049d28d6f26d2172c86d95450a2a188431494f30eda20bca2d8dd5023a03244f554f3854e53caaa2d01d0ede3fe43f794a4aa7354f45bb954513b2143c6c2875309d654e4406876728fe173c07980eb274a01b4a408084aa732ddcaa289d909d6143c3a98d852a7a173ca3f80f301d654e2aa5c3eb0785343e5c28b2916ca1bbc6878fe6aa8b2ddcaa287cb24e21f2400a89eaaa8b2ddc26c84eb2a7a5514a6185cf2a7e1454aa386ad2a9317d405b8ff4aa8f1b74158876caa8b12cc6c2806900d618cc31c876b0ede3fa405f86dd056e17d404786acaa871b741558770aa8305ac0ba9539aa7201b2a9fc6332a6618e251ac02b146954f65bb87c700565062a9dc63529861f9405c9539a1b602128eacb3b0ca64752a9bd46d06f14be619992f8aa6b108493648c3a806230ca99c1cf28d938ae6298e2aaa631084595552f88422c92a96c633103e3612a19c7d52833223c43e514984362c5a6dfc6631add3356009817a903f18cca61808d1bf90a3631c8069229100ae248802b0a82207c1468cd50b4e11fc241943329b650642548dbf2a5a019c69b8676aa5b169c20d8bc500da05c431d8b7b0cf221b45068ef316f2) (ReplayFast.packedGroup 6 0x3d84a0c952d2b3e14d4ad4959b2b3227aaa0cc02b029e2ddcaca95a92b422ddc015814f2b2a56a4ad14f61a83200ac0a78b772b2a56a41638f60ab532ac43178e5a9ec33d84a96d5a11da720bc3178ed29ec3567c29a959f0c5e51ec1f182ad1ec150665bb814f005650647aac34b1ea95066a9684d909d656545bb82c7029e00acad487c7283156a6ad0862f1b0a0f742e7834d2a923f72acdd59f0c5e396c52495a707c60ab4159806d034627acacd94b8ab4f0d341e6808725595696a8e95a38c5e51ec1ee55a19b4a27aaacfc6392b3b0f443b84e5b8696396aacdc1d30191566634f834d02f200c4a5c5595829e2ddc163939f055a2f8c015959507b6565e1a589eaab2b2ddc0a782c707f64e7aac9d4b510d1564631986350a6a05c4036558fa08252daac3c14f00562ddc4b48ed12b0e0d2c15a80152b1b05dc1f1558b858e053c9cf840710c1561e5bb814f0daa0b1c94589eaaa9b00ac26c954caa5b2ddc163814f2a5a0d2c691552d858e2ddc0a78d2328f70d344f554358ada15c4396542b8db239aa9cdc6d928f6097400a49bf906618b61a59584858f053c1da8d3f0922166c2d4942b0e7a50d46c2874f0eaa18b455889e5136a00cc4ce939b003e26cc50382c68c5b50d469f942b0eaa1cf40a783b5092218b44248b6b16c22c4455f8a87058e2bea316c4910b3650aca1a874f137e2de42d4873d29f2521469f84b300d61d5411f84d91b0a13a4418814f005618b40bb83dd0c6e0f9433c8b7b109a368ea5a8e4a8c5b1684a1e859b0b0a18b41f2884d13fe3bcc46d83332a5926fea1594350e9e1cf42488da3287a166c2d0948516c226fc37554358e9250aa316c831105a0f74276862d286a51eaac0c27f061926fe4df8c6b236545268a48b00a85750ac2cd8d850b5256040a75585810e022404294a6aadf55bc59c542b829e00ac25685a913d650ac41886312b070f741f182d51ec30ff40364e5b856a0f8a69fc14f00560d1469f8e5b0a82172c9b492691ec23e3a72dc4eb1cb555f61a283f91ba954667fa8fdc9cb7053c69f859b0056173c07980eb068a12ac934806d1cb60f6a69fc14f005634fc2a08d6f24d233240bc95189a7f13ac69f414b86f2052c1b94d3f829e00ac69f8da51a2e1244abe84b309b201a4ac1874f0e7a561ca7c89bb2b09561e558958707ca50f4a428b610dd62f845009589a58e2de2ac3c34507b607f443c558593de274c4da801f13da27c436087771dd246d2ac1c14f005634fc6d29581a85627aaabfc62d07c555f63a4814f005634fc1a28b7715625284691547ba8f60052a9dcab1011254763b595690fd9546637e8345095a49a47c783db19921f9472dc2ad2a3134fe1a285351b0a49a437e83db19923e3c0bc87e5055a0aa4a4e414f829e55d469f8dbf1cb534fe0a7873d029e1d3c69f4fe3811e3f8aa24c13508bd50ee5bd8b7916ea5124a1d546f8b3654fc2e74d3faaea50dc0a7875528e634fc255814f0eaa55d4a1b83a3274a29b4a3785cb26d20dec11494f9810e02240428d32a8f30e04590546f89d634fc2cd85cf2aee34fc25584eb0b36173c079806d01d61364a1b953b28de3f7caa4546f9fba3f9486d4e8997be38e44a04d3faaea50dc0a7874f0eaa1cf4a39814f2aea1cf43aa874f09de13ac259806909b236146b794371a7e20b431986392a3a38dc7f44d3f892201ac0348d8507463a241468d3f06ea0dcca9f823903fa16143b88b7928de50f4a42947916c134fe1f28d3f290a2de4a5a884d29f227e269fc3a31cae55a43b885a10b521fbc69f8f0c9d132da45c38b7317022cfc3608e88a8532de45ba92c7285227e2abdc4211c262e92abcce1715d955de2cd953f280637f4aa1c08d28d9395eab48a491cad34fe1d18d3f08ae49f4a0e8154a86f053caa1873d286d550e0a788851e3a216c42e8d6f178a0b7437b8a3aa86f00ac0a784912aee166caba874f09d613643aa89bb1daa22347328393074621fc43e92f90cf21a7c34e95790c7a4da4310943716ce2dc45808b4d162e550c5745437a86e4bae9758b04aa871b0410d824d1eba38e48425437a86e2d8c57e8b1304362f42a1bcec713fe398449b94370fbe550c0099109136a29d44d9557990fe1a7434f887d0b36207c2e795792a7e1d8e3b18832aaf3166c2e7953f017620341a787df002955de015814f2aea12cc034806b09d61d3c3aa888d19c621fc43e940b0d3e48542308465075e079aabac749029d55ce7648b34aae353d45a6556f8ca62dfa764c65316e121e61bc8373075203da146c8310c722764764414f851a1bdc37e814f09d621e426c87330e9a1d14ab7947f16fa2e145b787b50cc62cec57f8b29178a18f4248841516ee0934210833b174a4abc50695111de6383c1c880fd1bae17dc5a5556f851a38bc43cc28d0e660a343a28878a96752cca52834713d521e643c814f09d6150431e828d16de2e145be87b516521bf424884af0e9a2ceca3f93a508422e945068ef3219e0e4c6eb8373169655ae41894fa90f3053c14684af0a8218f437e84910cee21e45c18b3b1696375c77989ff2a165574a78414f851a053c43084ad18d942362c3908c829f053c5bb555fa59e2c3a962d3a52589556659380031625555605f803eaa8b5114ab04c798b4231e2a9ccb2b0ca62c6aa7ccc532a7150760e981cb0c6d)) (q (ReplayFast.packedGroup 6 0xd1443c431d8e8a1bf437b8033032a15040158dd1178a19a418e84d909d2128c5fa867328aa128c72c84a69ba300cc0ca8541005650ec0368171034e469c1ee883106960d3431d949d0a2e145415980851ba151562b986250c52207a253cdd102ee129c042543b832a3bac2a092e4a65309345784eeb806600aca2a8eeb00660654a3d946b0cc619942cd863d09224ca40a7801b08fe120c31d817b011a5474a605329a8aa00cc0ca947b09b23a74a35866300561244a1d936926520ab45db547b8e925152a35c74f28a950a67c7834505a650a2a2ac19526d2166c0198541005612840a79455103e05e44f5834b05524e0c1ed5455a6d2515441786dd2a4a46a2a2ad369055a451c31489e4a86f095caad53298cc64da45fa882f0dba46a40bc94f897eb451c15686290a2a129c8d495a707bd141e152850693a7010c01f85f6903f18ec25391a9069a5272163d383055a3d5411d82c68c3f4da43b88629094e51ec8d442c786564e0c1714033858e065431186210c3e19e42a0802b092252ec01986990d2e1a6c40f84eb09b21d2439e85f51be2462ca8e89d31aca51aa4e9c9d317ea2f124e9c677034e06848d382fb106d207e0198699032a188c30f802b0b8a4da4250814f2352129c1a6951880670b1c6b2945500560b1ca5d81950a8200cc33b80670342069c40f4033858e1cf4a5d945529aa06549b482c70056188c01984a1286d00ce1da91a9068a129c1a684a10eaa4ca4019899d1366007c4f689b5140e274aa2ac2c728aa35964498d64a8ab52ec16381950cf21504a6a8fe3299212cc6f8873d1fca5444a2a483788ca20dc22f54c9832a4da425081950c4600aca6454d58e920b1aa64c14f094e46a41a68fdca9771d3c16354a9860a0c04396516f8d3a1a7c802801697eb101c5fa42c7858e2dda4f2d38307bd0b1e1638483032a18842488b93148a55a43d9949f002e27948b7548996762d2c59485870b6e108465f89849fb73f6c42e516f8d3e19e431e8b8510d2535450649e5858e065431084832ad2291400b869f03922edc01593690cc60b5416889e51fd3226423249e5858e065431084832ad2291400b8bb726d20b4416a81c900563f6c23242c7832a00ac0a782c70a82187c4f284b31b020d34acb49e58c464da425391a9069a279a253c34b05520f8a163c1950056053cad4947b0c46187c1f18d81055a4da46b74195858e006c2d3847f0906129c0ca8632894f218431c89d910660f3c9104195a9760b1c23f84830ec627942d3801b005645bc253952b0d3e3fa49108067032a207e3aa888d08ca485443e44a7a2de52ec33c82c708fe120c3b189e500561244a64808b103e129c39e946b96f654bca4444a788fe169c37e84a728d60e8c9d294a8a99319e47ce881f28a9527e34b869b002d207e23f85a70036207a7cec5710fd5207e31c881f1fd220d441d8f9ca2df0b1c23f85a70c7205c44ec89e5005645bc34e888d002e55343aa94c9003a08ec24f831ca2df0b1c23f85a70c7205c44ec94bb0cf2120c3b189e5092255bca4f94c9290a54dc39f916eaa6f5324a428483092220cc1a28b7916c254dc5f08a012b0352bc425549f8cf2005c2b89455890611f400e949f16f61244ac98a0d141639846488b7909465214a1e9454aadf1284163554d868a0fe41d1952ca2df50f48b75537962226f457d552d87b60bec23054c98dfa129c18ed383063a01b2a5dc74f13c929767678a5ca96f4884a9b4d9f9b3e2b62141c32108be0a0c1865451960e086c578537d90c212949be539ba736205aa14d26907b5506624f806ca73754841ed512b87f60c76152831c9ec326b435b4d3f8ca63932546c2a52b020b8a524c25f28692796163847f09062ddc3b1c5a713b22924ab4801687a32c4c5a48b392ade2f6c57242c79ec20b1c0a783b51a7e12443b189e507ca44ac3198635297656445fb8dfd07a2509c20382dd0e9e023c9cd94850eaa513c54692c6a7371bdca28512b9ec2053c69b814f13ca0b1c3b190410c720f3c4ec8f61076a34fcac7942722561a7400a93791b0212443aa944f16222afc5438b6b16c22bec5038b74a6f3222c783512b829e0b1c4f28763208218e41e783e52b1e509c33c94191b0250a2778ca0b19225622769cb37168e1f9c57149e58ec60b1c0a7802b13ca52ecac8834b26f1279682094b706960f6c105c20b10651d8e7b082c7029e00ac4f28ed317c618cc31a939f2b162fdc0bb83d105ba3bc43b188829de31d3c28a814f1de21b749cd94c89de31d3c28a8087299a1db437b952c9da727947b082c7029e00acad48ed30812101c42d806d110a20d429a8da52a313b4e015814f2b5250644f283e51ec21244769954d2b32274c00f89ed0e9226d4360877722561baa769c02b029e56a41638ef11da63694acf952d8daa53e2769c02b029e56a47b082c70ad23b4c39e95a710653bc6015814f2b523d8416386f70e622924ad38d2293cb3d84163814f00563d5443089e517c64e7c0438089055a33748ef94cc93cb5064015814f1eaa3d8469f8ef12a9a56644e9801f13ca27b43a4952cab0f0f643b8552d936a267401983b50eaa281c4d94ef1a83200ac0a78f551ec20b1ca9695871b4a18e4a7c86d51de21dc2ac3c62f07ba1cf41a694f8aa5b1d247b054198e9e3d865bb9587058e053c01595952b52) (ReplayFast.packedGroup 6 0x293c33c94f30d0a1a2434585a10842091c034850f0c764b849d442478d82091c3e08edd2b29091e5cc88d112e2091a1e0d15d0f0656ca123c9211776060c88583ef0cee27fc4fc86351c16253c0ac824705420f02a92c34507f256ec9bb9599174e0f6c287952502ee0acc36d8c79002d4dde59d8b83158e293c3f8841b2b7221b428a87c91bda2ac4a65876f1696207c9bb8caaab7719e4a7985a1273656dcadc9599174e143ca9255b9885a10bca6355b78f9215fc26289c6aa4b2ac4a9255b58f0255bcad9cb95127552069b493a0a8b30aaca40539b8db6145c9cd4da582e236921e3d3690b36433c0799458858f21a443687b3083656c49c19597078e0b1c7aa882f069a23949d0876b0a2e3f72ad8c78b0a1e160425586610a8d56be1a19000ab5b026c04b86bc878f4e0c9b495a5058e0cac1e355a5a6d20ab4ad2876eab5700544da55a9802644eaad3c54d0e21569631483e092ff1adc35a8a39119a25fc2bd84990a561baaa0bd597181a505aad1d1bd10c1568638685deab3f442c83d559b92fe15ea866c65d2199566693483452b2f0f741ed81712b21297e36d8a5eab2b092c3e092c884eb093413a5591855a01b2ac7c03b00721c52ac5cbc5273d56262878546a54b0fcc9524e678cae399a712c4911c4a0c6a72ac2d31ca955d632e8193109d091e004824709761c52ab7c4990f021baa2ecc5590bb211dc25d4c098f7e3022a9bc4c1008554be07588ce92a754bca9b440992a653042048b770d9e1e3c383956f1652556c110556f844e08c499c8bc527a1556e2079537846a2f1453c552f85ba1e3c367822d237a143c99c552b974a2c9a204c95322ce10224a9c9531709545e32e865b1b21522631d819b2391254e3a68b6f12a62df43da948916522e945068e0b12ba282c6488e0f08422e0c5638a8f149e2bfc126930d0e26407c38b80fd0d8e0e6425a8ae72a2e2d2c085889d2259545e2d086030be9535e3048b8aa4cb08cc3678ee30e0d1bee37d879124c9535636387109717166c5c553a98bf2138c2f94953970a2ddc3c386cf291253044a98707046a08b499c85171d8627aa867c59b01e64ea2761c5a91d49254ea448b770f0e1d1c5c18b1516520cd41f586cf0842254c57f8395219d254e4a98a0d077a21ac14d8ec2a9930fac19a83bca38f1b248e354c18df20c6aa5dc3eb164952e61f58d7ea9432c941f58b10a91310245bb91c902e2060c3c887450eea1d345278a8f158e2dbc5be8b8517062bfc3da8da50c7a212c7268a010d163aa462390de9b4b4e0c6d287610a2e0f8475195969b4b369431c88310b4e0f8415a89eaa90f4e7c31b88310ec20f82882d3691b05345ea5c8be297eb1a7498d462b87aa144431d4409805618ac5bb86cf0e0e345c8829487232a2fd45e28a79081201b42878da52a752fd636782dd2a2e2fd453c54878d9e1d1c4058a090ed94416882885aa8f70d2c1f1830d02ee0052751c34d1d45345e68b8235178951aea188cbe8c5700ac3a28b770d9e51ac31551958b4e5152315d195148a18aca3e81d5298d51ae367834b15620ad4a1d850f0a2a1db4115806d0fda05c4a3e8e5aa32b5284a2a919513d518ae522951d0a2e18bc31586210a1e396cacd95a4a32b0d340bc930f17c618eca8b947d0a1e145403691950025515628b848f0ed615bca8e543b95620ad410685150eda0c243f654259a7221aa9d4d3690ba54e6e260848ea6c3169c31a863302e2142c036530f82f22f8c8d483dd0c764da40d385370ced4b960158706863b282418e8236a4130e849d4519583a24652903c5a70b5202128cac1a501913fa641883e29fb7469c33b4eeb8f96481a6e8c17713c931e628a87c90ed52a368d49368862f233449583169463144400b481f80d64b9240bccc907c20c0c15c461fa6c220cc38385a7045a27aa283cdc7168d0c7616e83de829f1b44369803e80670e8c534402b86361cf4015831b0066053c7af8b76832b169c00b81770c75053e0ca85070cc60c740a7847d0cd2169c019847f0c764b8400d817b18f218f42488b8529e6522218ec1950a0e198c5e28541063a36146f894868a0f0c6c01981950a8200ac283814f0036169c23f863b033605ec03681c316ee2edc39c82d505a23fa2283c195006600ac30f859b26d2205c23f86292352207c4178506902f187c2cd831b006606549b4863b02f2521c24186d52329187e18e8dd08a0f0ab430f431d8e660c6e9878d651dd60c740ca854109664c3c5e2831b16ee2edc16a920886373bac18e8d85032a150425985a700664c3c31d8669003637c418d817b011a141ca8e8b768a0f3bac18e8d85032a150425985a700664c3c31d801b0cd20c6c0bd808b09b213ac5188bc51be218f42838bb705aa3f6a283c75309660074248943d057a535ca3f800d237a205c107942486373bac18e8d85032a150425985a700664c3c31d8bc509d237c426c802b080e451c0bb85070eae19cc2b9801706362a32283ceeb063a36140ca85410966169c019930f0c7605dc5e2840709d2136401587530a0e21726f7cb6f15fe2d946f78b148a0f202c283939aa61f3bac18e8dd1832a150425985a700664b5a18ec31d094655d218ec749063a38bc18e8eeb006606542a0802b16ee19dc0b881a7234e0f744418831261d0c763a4831c8dfb52d45bd44a7a4d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2dbc0dd8b7d0f6a1b042bd8b15158e2a3c52795e70c220244a178b4b25c21dd45d581830cd20794a0886091676161c7599087096e12e4594925f01962ee405a8993138a43645f88cfa816b126419986c10b0e421c4dc8c11043a405c455810b016a23e481d81671a5e06dc5068870a82315ec58a8b6f0d8202449708775081206ec3ab942f16fa1ed40258e2310d14b865a5840903761d5caf3942f16de2df43da804b00564b843048b3b0b0e421c5948de9058f0ffc5e28327058e504436d9454a5c32d2ca178b6f16fa1ed497093cd1676161c6f48b29210f416484352e1969650bc5be87b50c7a198c3338bc51676161c75984b509ea15d496c8583223615944d5876f20b20ab45944091881206ec3ab95e70756012c2d08603012210240dd86030b422dbc3ab95e70756012c2bd802b25c216849cd860316fa1ed41d5804b0cc6199c5e28c6d064e3714a0889eb1652044c0a989351956160c27a84b5174a383468040918f2a2eac33481e502ae0554077819719560242970c86107fe31b4209850f0c7254fc9708152abe34b842fa40918b0618e431a8d85012157be43095e6abdb05e404455098c121732711ca0d141e39847058ea90fee15d436087b51c4a388a6fbcbab10c115eeaf3840903761d5c5b78b7d0d821ed46fb932f16ee0e7c2079509081e21843ba820f044a1bb44db8c530af6169c2d491ce8af7103c430879717561e542bd8ba5165137de0dd95e708121d5c6fb8b76aa130dcc4188fa1881e0dcc1bd8347081e21843ca8bab0f2e15ec073953f0a2e473a2bdc1711f4215ea997c39f081e198c5e28669045e54226fbc39f081e012c6fb8861175603b40f281a902ae1acc301940e9bef4cbc2078bc510aa08bc1938df6a9232184a4880ed175557ae2c184f4a65f4cbc92655e9869a05e475183dd06060ab421793691a2d579e20481bb1d35579650b9480a9f74d4c9b4431b8b36575407894d706364da29fec60327e24ff425094faa7fb4fc4aea93fd1ba94f8e12b93e2abc71c3c14755e1856a0832aefc19d033e0dd27a5cf4b29f5577659c83811679576e5a4838116995766128889cabaf02b406f4863912a218c23481e519bd06ee0dd8b84abab182493d431ba6a60c6aae9c78b1abd57461a583e0ab9f05c431c85692b9d434e0ea90d2ab9f56e41ee55cda17e2712ae5c30307b9572619a88d89b9b18cc6e68636ab8f032c6e355c598ca38c2ae1cf8d0f964072ae0d383085a119285fc9b919c242fc4cc55bf873e08bc14755bd9bfe4a2aaddc9730bb156de9c19596ab4b0854627552584a64b22a65c7b31afd36b62df85b701b636b2123c78d048d50461568ea31b8a27aa9e6c59b0b99443e3c1910ea62b01ac1178345258906ee3a981baa61f212c9679538a55f256c6c85181803a1b6c9e6507b868e0894a104df79b8a4abc1cf8df69bdf161431a4dc584460aac1714da58db6145c50b4d5f8a1e2ac2408c65313dd18961a6930f262a004a2bdc345282201b2163c82d0c4a451a123c40106520ab411782e2837706ec8c08b77058e2ca45c184090376204c408877515fe2d945b78ac7149e1fc43c68f8d0f16060c12382211abe07642bd83c7167515ee360893b0ca656d41e089f914062eec62989b113021ae4688857a9abf2ca4206846908ca0e4c20d8d5f1fcd091e0c18b2915fe091c1e38220848f19e45948b830d822b1c5478a4f167653cc34286890d1656d41e085a120f6091a163cb7703761fc43c68f8d0f160b1c9b48da4858f10245b78b6515fe2e0c16381830eea1b045638a8f149e2cec49d86532b6a0f044ff89f914062eec7058c5313622604aca8d112a49260e0d886b8858f05c40c187750d822b1c5478a4f0cf2441459d86890d1624ecada83c113fe2eec7059595173106ee6b58b771b8a51fc2048dc515fe2d9458a81bb130616b45c1802b16de1b045638a4f058e28345058e61192237bc8ae8f87145a01644b5849b08e24dde19988da930756c40158679044253cc59495b7270656e47aa95a48377371458a8b83081200ac5b28b6f0d822bfc5638a8f149e1fc459d94cb0442194cada83c116524ddc4c18ef31a5e382caca94592b4a2d2c2c38ded2076177c5e68e2910da06ec80055a58b424e6c4f5959f8b4205e41a6930f19560f8c34d82b30025344e36e834b1a25260e4d689ff141a3e1c688886900b22eec3e089832a4b2e642bd8a390d71532e0158679044253cc59485a1273656dcadc8edd13d651665588f550a1e4e0a76ec34d261d37165c1840900562d945b786c115fe2b1c5478a4f0fe23b74a6b8ae729962ca4a92945916963f9c5068a0b142239847058c9113624574aca910b2b3e399c02c8bbb13063712acfc7bf09721c426e2cb990af63712a2cd5b1274a166c2fd939b11ca17449b480eb065651644f555258b3619e4a7985fb27362394a7d85d126d203ac4e986dd055608a486d820d0f96098aa65d5b1068a49a4acc95b90a2a1f24ad294ca9dbb2e0c204802b16ca2dbc57f8b3b2a4a2ca476e86c10fe2567c3df8d112b673c8c506559f87821b04ada8653158e293cacf8a0b142232444d8910b00b2260cad9559f8d8256d43298ac7151e293c434886d0f82567c4ff8a031cc226c44bf55b38af61ad276ecb6f08122d9457f8b8316761b041e0802b2a4a2ca4ada8ac7151e) (ReplayFast.packedGroup 6 0x50cc3ab8b2916fa2b1c5278b830eee0d0494a86350c6605d40b581cb0a1e1d6c4f593a900da07a45a58327067637141f2884d13fe28047058ce511b50d065b2943316fa2e0c3bb8b29078e32543ee87df298e06ac3d98b6f0d821d5c5638a4f0c7a212ca6889ff140212447059101162a26ec59d93eb1696435c1738711068256ba9f5cfdf2c6926ee5b7943316fa1ddc31e884b13fe3984663820f1c1606ac360866113764b14198895d27d54406a198b7d0eee212c5008ea90ff22dbc4ff8e61198e0b143fb8e0b1c1e3bcc0d586c1158e2a3c5278335042a4fac9d48115137603f45738b3b0aee0e5c880940907154fae3bb884b13fe382c5008b6f0d822b1c5278b4b25da339617387110b2640024ddcc9519ca26ea1e3c3c716ed0b1e06d82c6878f3254b1983c6a507550494194c6878f2dbc5b286c128662ca45be8b830eee0f1c977c59b0b422cec5a58bb586763aaa497c433086a531a1e3cb6528662df45c1877716522dbc3608757192a24bc5d486350c660564287833b2bd22d2c5da8b15078e3aac59d43c7a74a0e7ca6183c7086a070cb064eab8ca64bba5dacb6528662df45c18777165232545da93ea925f2d94a198b7d17061ddc594875716de325431e884b29a227fc7308cc7041e24bc1cf8eab17aa29f49d285172aba0dca755c82f10f63aac44150d7a1ae2d2a497cb8316ca2dbca198b7d0eee18f442589ff1cc2331c58a8215043a0cd44fc894f14023aa4360875704ce2a3c5278c9505ce236c238964517aa5874af48b4b283e164c451800b125e25ac18a849b0af22002b22ca8f149e1b7436d888313d6106c05294c91146248c89756438f4a08ac3835641846a1c1ab1fc56b0a3532e665c8860ac7b2d1c5ef8ae2ac77023400d851102f618eab1cc19900d958d69d496352c6f045c8c55635a73600fc9d4563391121b9ab18cb0d0d822c3ab17c08d01161fa25d8c77d17614d262b79348ac5b1b1c24e562b89824d2a76cc0bf1db218ec29b8634a713183c9c45629a52a207ca4456278d9e16849cd93a91066462c0e58117007e18ec0ff875b0e0d58961698bb6ac47475458454898a2e4a54a449180a28b1b1c364889f200245142ef49c78b42588c26292dd138d57d636795f4a507551c9418086a4cb0e7c9325623992a1684af456218cca4da48e4908305a61db2af4cf492bd24ea2b0fc515142d47ee1858435266a027c00b8015278e004c4f789b50676161c8fd49bb8bf626eab0ec51514f9586e64894852c2d58660e381d102a9585e6e1884aa3b7004c00a91db136958561cf822506f553861cf94e0ac272db45af95731b55417ea31905e97ab143c5ea5611886a220ab07c433086a4662b06c32708bd582e971884aabd310ccaf4918aabdf2cac59e95ef1699582603485451b99581e59e8b4d18ce2c5ab02c7d508662202b01c439010a3b762d48edc98f31b3c63c56018a6e18eaaffc01527bd367e59a93291b3d57f688483eb266957ee6c188cf039a51b2afcc6cf28fa57d63b695f18fde1c1a928cbc50f424942429c85313fd579628a95e4a867325444795f52be2398ca198c94abef1f5443e529386760fac94955f5992a10d421994c7111e2fd2af8c8810f8e2ddaaf7c58706762362aecc5932bb152be00a801713692a363118a8c870b1c541c288d89b8752bc5bc4cd599aa005c6e155e98d3207449d455e78756119aae7c4371a26021aa61d4c32b13166c31a946d0ba54e863e3887a8ec71b6c28b8762a19f019c86743c7878e01b2970c4312b31411634c887a9ef310d434f888094bf169c52f4f0b8872506c00b801313dd388e089803e992b02445c242e793923aa43dc92c905ce1fe25d7c8a721b11abe3dc87f31ef22e622bdc25111a5102615692e1176e27a2163c0d3202d06eea9f88ce812302442048b64812302445bb40b5a08a12ea048cb6f03762df43da86c101222b9c2bd8b15158e2a3c52795e7058e1dd45d58797030619a402d80b516761abc5948c95285e2d2c84388690b2616445068a0f1cc23aa46088d93175d32562cd87b50bf623942e784ef213a388c64a8d828d5f166c33493a102e257a4ae786390696145c2da40b583061dd43da86c1158e2a3c05a8b290d5e162c2c69487136e314c4348679252a161478554878d825622785cac7151e293c33c86890d1618cc31a851502d605bca6389eb05ca07a45ce46af866a421c82c88d913b626143fb86af173502d606c81830eea1b045638a8f149e18440b894870cf23c2c5a585871772378405a89929e17168465586392b723c2a839cbc310bd0b1eaf3802b058e166c33188cf1bd2517c287953e858f2dbc0dd8b7d0f6a1b042bd8b152bce2cec1638de9165241ccafa55899822405c3755073858e579c6f4907300d2517a839c5a10056579caf78c6d0a1e562431c84df09e257c2163c09115ce2cec0158b6f03762df43da86c10af62c54af384090eae199c5e29073058e31b41938b291b8a57d419a863d158e2a3c2d0939b13d602941cb8ba5141a282c49b90bf11721ac480b507381222b9c59d802b16de06ec5be87b50af62c54af384090eae18f41639073165157d6a178b4b2be7161c8435073866a03641cb8ba5141a3bcc49b9072a8234b642c185650ed54b861568ea2812302445bb525f978a2154193846082cf0c0410182648123)) (q (ReplayFast.packedGroup 6 0x1b9c21a91fd0ad615949158bc510b20b6ca6e883b075e013427a8d6f0b4e58eaa6ec84108d2530e30681e6a95f006c2d4963f0c7548ae442887f10b63c7c915547588d253740e380809e4f05043aa8f2706ce05046e49460a7a7088459152cda2e216da915d4771b993c9e0a083671d13359444983a321e2103c48e8bc501262ed616f93531e4e0dca1b5c24d267d0d9e0a0836b1d120d9c96694c124562ed45b552cd82820dac5b8934916da2c8c915875522d548ae74483670282270e303950c86cf05041b58b2316e60d9c3a589c300062c3a4e1c36b16d60d9ca608e89219e4d244e1436786d62dcc591814106ce2c3c3aa800286cf0dac744836716d545ae5af8b0f2c0e2be2793c0bb01ed3a260a0874906d63a24ad5934902822dacab98b7116da2d7c3bb884b13f2223443f887b0fba47ea744c36b16463a2496681409d130dac7448b6a9e1b08947864e8982821d241b58b2316e610849a48b710282584c4fc8c5329061d54a3a4bb58b361b3c419859b111a21fc43d95fb086610d43ee86652aa50dae0a0874902823c9c1b58c0b1d3a45ac5da436b82820dac9a4875528e64ea49a4836b02821d5479394730c0e3a2444694af1ae2399443f887b0f4e47f4026802b27a53a269a4836b02821d5479394730c0e3a243bb92eb2c6a4be43608141111a399476a887f10f60e4c20d94c30f6618f45f683eb1c4e214456989ff1c1e36ca5f6d2f915da55e45f6922a9d131b042cd8b2716922bf4589821b066a22347328ed510fe2b941c9841b1d11557601585cca98751a4a614f2782822ed479385a12ab93c9e1b58bb5269205049d481412c3a05043aa92eb25f23c9c3bb96270eee1b043aa8eab2c6b2c249498af2ac4f2c6c583929315e13c9e3608b2723c63c9ab0ed4af16c12ed60a087551769581e1ca8a94aab355645c055f9860e0992af5cb7f0f6a2e1aaf4cb630f6a2da2ad7d60715d153162a287b0976b0dac9a4947286d705043a4836a8d531b4c35449c3a982472486b436b82821d545da81410c0e54341b5471180860224af5436b82820e8c5da81410b364d2430383670f4e00ac2e880eb0b9a1984a6b804d219e5214a1e93a51f9e53e4b1d858309ea12d4242863b1e8222cc41b830f16ea1bf44e1871086cf4d242cd8367005612ac25087b105c20b7c71e8fdf29f10d9e9a481410c0e535c2cd85d101d617349b48fdf29f21b6c7ec94c50a2e46541b3836b0c760b6c7a0845ea75353445bc53899a4e24ea5dac1410e922ed283ac34720e9435e3678707232a08d411693390a2a435ca458ea5010d435e3f695f4976b2ed43aa8140976b4e245b3934916fe2ed4ad58b870f6a2cac2d08141160218049d485f101fa12d467f89cb1dbe435a9c4cbb52b564e240a0875528ea2d82ad5c5a10282557630093a90be245ae446916aa9d302dc534538982821d549a48bb5271251d62d081410c0217c42608f4b27523f7c05b8032a71351d45bd508da7122cb25dac141176a1d545bc8bb516ce4d240a08b01211a5346446887f10f61f74b07508d8d822dfc5c3944d0f6a417ead98868976b42345929349211a5214a1e8bb49e4f2bf482f8f26976b2cdc5da8b46a11b05043aa908ca95f223443f887b086610d43ee9479802652ba9f5d47916d142369f58141211a2cb4446887f10f610cc21a87dd266942369f58141211a2da444683a31ae23b5443f887b09d610cc21a87dd14be004cad5508da6924fac0a086c128f222341d18d711daa21fc43d84eb086610d43d987dd14be004c00a93c722760cec70b908d13dd51e63608b81167e2d3ca0fc77717694fae9a49145271351e45935145a28a28fc5b18b3328a6511c5a187b50b0e3f9c7268d7f141a28443bf83ef1a5e26c46f08baea28b2194aed95dd0702292c561944122894d263a78140a5df241447d528383f601028a2cded1fcd435e126930c99cb3b941104bb388422c6a4e3c59b0cc6301237dc87b0df621fa4ddd62f1ef121de1ca8b14828305045bb46fba69247f230fc10706830e641c641418682325471783410d9e5304a198b7d192a2e0c0a088310b4e166c2d085a9167627ac4dd8aff0df61ecc3ef86531766098c30f822d0eba083237dc9bb15fe05042d08b4b0b362cec4188b8306825304a198b7d16de325443d8883088a57e437d865317661ee443b43c79c161c5a0a0c341298232540a09295175218d4319850f138e1f7ca63817502d60f1a4e3cc95028218cc287863517524a541a086cf250647240b59101298d05061a094c1286632540a089bb19ca2ca45c187dd0fbe531c21a8aff138e2cec3d9863d0d9e2df4b14950317672d2c5948b6f158e2a3c5278b152a160cd44ff8a011de6382c86b8ea91bae2f346e390c50d8e311c60f8bb299cb1f7c3ee94c12c4d271e31e93692106083c16e82d9046a2c545e883930736117c0f18ae682830d0436794c1286632545ea96211376271c6729101298e3ee421a92dd0cee58a40d381a10336134c22f81d7271205040a184f4a20310cc441487796520cec2c38aff17062dbc5638a8f149e2c54a8583eb072a27fc87288771a5e236c069841f2289339628a94e893771d341a043c793d601b4115908286832ddc5b78b650d8250cc5948b7d192a58cc5c183410eee4bba1a0cc95078e1f743ef94c703561ecc5b78b650d82) (ReplayFast.packedGroup 6 0x12727b4c78f21f5093e3dc824f0e2537363db8b9898f31e1c63c483b8152313a1a0c3411b9220ea6dfc6cf0f1e254c3814d7187620ea4a304d6995aa041c81d4c05a8c62d2457294411bc122ce29c87aa90770d044498341107654041a08141180a20fc42d885f05c2169c2d08f691e3e1eac5fc85430a7e373404684d3075e0eb492e483b86823a2441d8341028251845e28d6505b60b7c3338c6d075a497ca3a829090770d046e48341028222147b4883f10fe376c8fe962f1ad235941d683af1ae210f42b2856b2c12013442f84f7107622cc6df8fad8b4e18ea7b4cd6b06811bee7b48b2e86830d042d081410df60e4c1d183ad2caa4f4cb2e883d0be617c444b80fd096a4c24aac8ecd04421ed4577824d1f5959763008340acab05044468c86aca7499c11994f785320a5419082648df71bec7d9834086cf14e4380434182821bec1b383a3149a53dc1a08b71169a2e1ca2695eb10d228346978b3d0b0e37841218ae88683050437d836707462934a7b926706822d14ab88b49169e59463da8a77155e28dc58e8d7f174a0fb41f78a0d1416382c648884b168e1dd43be86cf23461c0c4628af3046a385c86291810d8e27c405288a286830d040a086fb06ce53dcaec83a30486589aaecc3a3149a576459f494392862cbaaecd5d9165d36c62c98db0a4cf08b493356278b0e589c5918b2715ae1a143da8f6710d1589e2c39627288a28d46188d44ac4f57f43da8ba5067628342c388db0d7e2fb2afecbed0d9e2dd2aeccb1b166a28cc5558b3917663514342833b141a282c7078d2f192244b41218a7314662b6480581071bc212dcaec83908683050437d836707462934a7b8b73165a43bc59f8b8116f61b3c1a0824315d50d0619d8acf152e295c083956712824ecc581824d0681559e3298c5b192226646e3912d0d8e1b24067889ca76708cc9ab870509464ecaa7bc141185a0d9a4cfc587133d4ea62248296a36355cc57088b5916a39ca74ad5fd16f537be59a8b3f160e2ce45d98ad90f6a36cc708886a86cf4be437d86e106ce2cac5b88a5315262b2c59e8b4d162e161c6f793a9170e5134af594572be63514a9883ad0d9228348218b791c1e34bc31e8db300be177c57480fd021a042c800860d009623bc172946503c62f5a6f7c367169a2c5c37d81411bde2e1ca988b790d9e1e1c380965309222ba46588e951b6537be44b887f17ea583a1b3c6fb0282589c8d894f70d9e0d9c58d8b1d17da2cb21b3d62723620d9c5a2957116922c245a787b529710d9e37d9627236253dc367814106ce2cd45f68b7286cf1becb1391b129ee1b3c0a095fd06ce2fb62c386530d0a4a64ab38dba86cf18445198aab160e2ce45d983eb1a8a1ed41b38a0d141618f432c8c9112a24b3c8968f2111e6247c0ac8def17d957f611086cf167e2c643298e7313fe3bcc8db8c671b8e124457580cb0e0247240f293138c1a4c4aa7bcb2516f652d45d28a0b1922370ca7b54bbacaa2cfa8d8d62725f21bec0a0888d10fe21ec41f8c9d1ae210cc21a8393075e46c43ee95fca3630ebc02692f90fd22c442b284f709222d1ca5d83af072659448d88ae2aca3367c09994b0ac4f4be437d81412c4e5944b2dd2f90d9e1e1c3808703041e594cb2c822115ae2c6ca9c945d160a0e5c6315659912e3bec196965789ce208ab2acb0717662b646a28e111b65594e3068e78aca32c940a086fb25f2589cb26564f875e20fab26d6290441592e4a08db2ac53225c64e5627912e21fcb02883f17ea10d41c983af2bfb57f400b9319278e0054009922f102200444f755ef81c60dd2aa9c5871de634bc70588db1b8e178c36386c9014e2fc444f87170f722e62a68d56923f71fbc3b8516b8752090a793c3b10485362e36796292a052fb6707833b1e42236c1de914103ee094c9864a75896a15d427946fb82823c9c53a888d10fe21ec20d87b31b162cac5b88b3d16ce5344360883f107a183437d833b07260e8c1d68ae92bde2fb48a489331c39362e793888d10fe106c53a91fb07260e8c1d683af25d6551432992eb25f2589c76389ff126e383c8b5901f049a2bb456983eb1b1555165998b0716722a5457851fb9e4e2234aa9513b8c1a2b8253acf270282222c5fe887f17ea1f5441f8e05072618041d183ad2c1e10d498c91fb0026005c99a8015126644ec53a89b49e4f3c9caa295dd87460eb4a395545abba3c9c5b8961313f2314c0a09544ac932dcc5218b45288a161c75585df0926414aaa2cc592a8a2dcaaf9cb87169a5134af956478eee591619a839713f9589e97c8b1315ca555c1f5839701b223faaeecf272c4e57745958b3d16ce2e1c5a6944d2bd61b042c39635a0da21a2b13c14118b15776793908d228b45149f5522babba2cca793c141112e589cb1a8393075a0ebc9e98c87297e3c9c329922aa4db0e5c9365635828230aab13c1411859587605c819701ed56ae302928caaef0cc44148beb06e94d262a29348aaa7050441f53498a7a208a915d2f9297e0884a2e8b05292e318c56b4f27970e2d34a9892f914a62a4c5658b671602513458b86c1072a49b21b3cb3d163635fc59f414182820d9c373859b1e3a198c41a85cf1b0617340cb802b175655da373c6e71e4e38bc1b346e782821d54373483b9c6e52ba373d3491e4e0d9c0a0888510fe376c6b28d7121e2))) (q (q (ReplayFast.packedGroup 6 0x1d3c84383a3149a2234a86967324421d242c390930c1a3a5457450938b0e424ca0f8e952363183456f50938b0e3a543068ae482030d0433c8b0516122c1c2c3907f1626424c0808b18a1270d0434e869f111a4c6488492fb10f941feaf9869d0d3e59ac884505d9bc2559c4c95059896e2fc65f88712992f0e9c64b4df398b632444cc8df32aed3ce68368fe69d2b0cec8f940b5816a2ca45b78b4b1676517c74a86bf0d822d945bb8f391fc6497c3c78d6b148a5474a8893d09e732d942c38b29149e19e41a88e2f1706194ca85909320b227fa32fc7df111e0c943c3865e9d2b02d4a314def875a3ce24cfc7e715d504063da8869141a4be446d40b5a8be02d49368101168a2cd4591835116e2267c9e996672361267e5b88b35168a1a7434f888d013e10cc43e87df287a41c48d84101904e19e41a886c120fe49b40808a6f163a28bc58d8b2d16422c94a9c904310d21ed459387432cb5040683f960f0cf204045a78b49169a1ed472591d4820341fc360960f06a208846f786c90d8e209c35f86792cce0d4411093350e96267c5298a93170e57ac5748869141a410c7798d2f0ca232c481d849d020241724cfc3511d2a194c45a899f0f6a2b926f7cdef165d583e1a895f38e9e4e2c11054539aa236ca9c5c897075a0cb44ca86ad03aa3d9299acb6728a622d456f507f8d3a1a7c4469221210e41fc936d5011b9250f2843cb2520924cd283fc88d2cda1b0483f843310fa1f7ca1e8b791b8622d48388ae2a0ff004c00b8015233220444da88b520e248ba82ccef31a5e3ebc2ef40b5a8be19e405a8a83166a290c5a28b230b0e0cd471b8b7320b2236c47d89ab141627fc635952d20fe3b248a98b70a0ff37245b54e378d3a1a7c04f888d086641fc43e40b5a8be19e41a8926d1c6e4e2c58e8b4f146e29dc5978b490f6a21a48438a0d1416283c2c6858b1cc2382c6488ea92c462d34a808d6516861dd467d8d010fee409c2a680b4a71738dc9368679271657ccb0783af2cc259d659582432119583e56b960f2cc33724592560faa722f6aaf9d38b1c6e49b433c95f306a2599c11055f3866a161caf98dc91332264c60286fd210e59baaf9d6612bd657ca9c5ce3724da0d44a5f8defacce0d446f74e378d3e1a7471b9335111a10cc43e87df164938de34e869f2ce642ec71b5221a78e10cc9c550bb875e183476a50498866482a71bc88d0d3e1a7433c8351209243c48038e3721764f1a71bcd651b925404446843310fa0bfc2338465075a31b42089255047e14e480186391c6e488285dcccb245d412619a888d2c1e2d34ab893c715b60fac21980d91ce642ec43e89ff03b20bfc49b904908cd583e4469661237f4664b0791bf10f959ce446966dacca10cc43e87df166d49b66b5867924da2c7458d953917b652ec56b526da4da52ee1d7860d0b5d51963069464a4db0d446b586792cda49b4a5d567198ce2baa936d26d169e2d3469d91d4a4db0cd4b308a5315962a4c5c38ae92a6249b2b37cde115d552eea5d8b2eacdb19e434e869f2cd64f1c91796650fce0fac6b59198acd710ccb3556658026005cb32566b911657dab34c8851995599e306804b0eaa406435681d3039223ba9c5d38b10f9332e3f38ccb17b5599600a89ee9c0b1d3c3068e04acc714fc2c156618b0e4c22b2fc591096e2f1aae4c327046242d2a2fc34116762ca45b78b4b0dce0d44ae486bf0d822d945bb925f1c5e1e3c7b482210e0212b41188bc528bd497e5478a4f1706194c1f586c90d8e1b042c3884f13fe280c77989b1236a54b45e6889d11fa258c92f8527093957261a094639676518c5944d078b02341aa96c0db0caa16e2a31cb4b0b0e2dbc5638a4f26122e0cae489b7130a54b482c89c52cbe38bc5b290c128c5597e5c294f30f6a421a860d0390ef62eec860965d81b616e2b10d63316ed518e2c38a8f158e264ca318c352c422e623bdc77b043a3042b10c7b904a61c4aa96cb4b0b0e4c245c18d6b16f9494e2c49252a4c322f4930548390ca520a316c34d0c59216642c8d36a65b1d149965351881a4d429d3c589274d1bf63f886fca74749549d150458fae411436a91eb19ea21ec351808306061dcca3e85390102232c3965153a05a454a929c02524a5413665b904c835b0e5c0d640d1a1fe0342294cca30a510bae91882eaa1bf455c86f55079062541a757c3a31d5d18960bc86249f5f00ec7d74f25a4623c92388c03d0e21239e25c88e6862f026418b462d905e18b2a46c42d2a59205e1a28816a763072ca464d33802e34ca42cc85927614d7e035935ea6a3019c9a851a5868a46927b5c3511ed5093e364824ea3b7005c8ed554d8d9e5882a14c42d2a994d1e0359428a68b00749a252f58c7e4bd284dc699268d27f619a89fca05340a484d4f4b90623d2aae1c0672b854ff62cc93fcab9f1f7cae755bf864e56fa37ec70b0df94e6e2d3939aaa970cd4aa5544b868e512a9d1c2e1274537762cf8ddcacab166499052198d9a48629adc54526b54cee2cd933aa3f3112c8fc4ffd8dba3ff2b02c88f2c09590e3699642a79b198c9e65003905a400a9dcc3472771056e047815a9ab31b346ac522788fe489a92ac2e124a951d65dd8d911732093c44e546393261a1c08690d8a6130cd432991dd1ce542d61d590b4a4bf161c5cd86b50d7a1a1c0ef51fd983e) (ReplayFast.packedGroup 6 0x10bc216826528762c649d493d70cf25152a1dd41f0d9e5404a2f53238d9e0ad41138d5f264650eaa2ac51529265152915c6cf0f22143c91594932a39517e3a585870ca635243429299132626ac2f08dbb0d6e03f43da81d911de0f426afc7911abd4c8e8e4938326455156319863b02e219da9d4c3ad0e96194c5ed8aeb108a012c9d4541f8b0e54045c3944d2bd621a45068d2f1bc22ba4a0dc3af04853f9628b8db71fca1daa010cef311b616dc19f833d004139765a2824d1692520c3da8a0d1c1e382c72e8388a8271a14a5a8870a7a30d1436e82b527a2504c3e4801502ee0f84ae992689a57161c69553eb81c6044406453d18f960acca094fa780620054a0d8fa6a6f3395411c82dd1d4502d605a8b3497f71ec4a628bfa9caf169c28b8e5728aa55a4a8892d6a6ef1e6c79452f180d24bc2253c7030e0a150c25392f180ce1eb2946c6cf068a08b4af0526d9be6282a928ca0d1a5e21d2927c3a9241548ae36787910a1e55a4a8e8e572a22362431d81792a75488e3a583a726ad482e1a2926924d60dd411a80ed00d921163a48844a3fb1c1c0158702a3e718a41ef51bf866e41928b5d1a90571451625b94d4a20f2b949bc888b17ea3cb491750d78e8628f2860cb1326f2222c5fa91091e5b1a7c21c887e9d6707ec1324c35a6f2222c5fa8c3524465992084cf2d0d0a1b042c38eb3096e12e47308ef31a5e382c3bd8eb7218254b481d9595218a23145cc81091145421e32a81dd83ba1ada685ccb718ca342a83fc9b918b64302836c03b006e00e48e1505d98ce2b8a82ccd8b00624664717c4391f4d00c6717834d02f200c27d3c1771cb6022c34f8f0b2c053de6306875525193c2e28b81949c5f1f7c15995cf0db636fe28b87729b171a7452085150fba38fca4994950c76207ca6283d70edd30d621b8f0a92ff207ca6249539122494492748a790da21a420d87b31a251b9e6f68cf90d0a161c47386c10666236c46c8427135a26dc4bf465f8db63e9a2eed37713fd040619992ec81a3576c5a140b5a4562cfa048c0b502022cec5a58b6f162a161c0688b85012253cc2ee86bf0d822d945bb89531706194c6a492991326568443445dd820203445c28b2929e62d2c59d85871e71034608080b5162a2d2c5948dbf1c5e2dbc61a8b770cbe2df436486c7104e1afc5c18b3b0b0e2a3c5638a4f01a219e434386e7114e2bfc1268ec915ce17746a4894113260e442f18d8b0742499a6a4c65318b632446a491b49b172ca45638a4f083610749e1888320021f7c05294c713d6169c6c545dd8d0e1a0c32985dd0216554c44e89ff22593b2612685870732041cab389410719229e1cf8e3681a3209c35f86e1151e2b1c5278ec915ce03441d08e3715fd03464138ec90d921b1c329824d1ef2264c4cd8d2f19223b7c4d6818d117a212c35a88a70efa15dc1c880d128113de636486c70b0e17842ef810b0e1a22744b1912d13fe28047798ea923fa46d2764c58720b938de119874d0e0a499c9ab84a32a09197e44787c718f23de432f94c6986b2cec5948dbf1c5e2e0c329858716de2a3c5638a4f0676266446c8993135627144c289f90b72032c5f68b7d1d56213c45e910b0efa0f945dd940715fe30d43578e169b7f2dbcb10833b16ca1b0459d8dbf17db223c5f68bf51cc624bcafb4dbf97064bc45be4bed911e21fc5fa892e92a71e3c4a98dbf29821c1a51ec6cf1479040605a83410cf2040435f8825104e49b482c8bed166a2d147648b711c6e2dcc8368c5b192248148da893b16be12443ba87010e86435c5b5506d941655825f6c0b520b20e8c080926d104a1afc1a086790d8241b47f18bed169a2e1c5b38b7920fe3f94af588690e9228349338f931a5e33a49d286ad03aa072422f8fb91bc2599c574507f874641fa5f6c0b502024164843906d0d821afc8838b1d16362fb45905107a0da0d047f2926d1fc61afc33c9145220e2d3c5a49571168e1ed472687750eda1fbc51d5107a7a22fb61a08fe51fc60e8c3a4926717da2dec9d98fb919d23e4c35693a503aa072422f5087816a040482c86c1210e2a945905087816a040482c906d0d8220941a08679154a421a849cb0315d659bc7ebc24d0732041c7eb508796862da42108cf9141a34bca5d8de115bd41fe3c38c790e861c0435684ad03aa4e94923506d8d8249b4413882506821a7434f888d2cda46fca8683410d3a1a7c1d18a4d0e9e223491090870cf21d245b18ab7147e29fc306905d15bd4166080926d104a1afc1a08b0516122c1cb18907f162e194c58887492532415c58c91071b75415e34e869f111a4c64905910882030d0433c8101166a2d142c38e3716e62c8c8369560820304041d18e8921264bec82b8b1d16362cacb3a8b2d211a1d24b1350579d12424c97d83410cf2415c5a68b3d14a62b2c5c395eb0b0e21a44738a0d1a5e382c02f90590bbd415e849834125f63f947448fe30cf2415c5578b4f146e29dc5978b492ae2576c3da8d7f1c9a0cec7f38b4307da0fbc3ba877d141a36445a388db156a57d40f4802b2ca1415e849834125f63a2433c905727a21d242c3916b2bfa1ed4b1a516b8b0e45ac8f953d18e92576282bd3eb2456161c19d90571a894cd62738700a5f71d3c616525fa9762ba28f9ce9515d5475677985b8a1273a241d183410cf21a7434f888d149a)) (q (ReplayFast.packedGroup 6 0x2d1c5a79501169a357c38695b70a52106c57983951cb91c363678b4f168a2d243da883106960d344f885171fca1dd48e48e4d02e2526a294cd5f0d9e2d3cadb9323083610bc2169483278e282c28a9493192224ec3ba8a452a29042629492fb02111b9e20d8cf88a5304246b588970fe202442948431186a59ac5fa887f21823cb48cc86790ca62f6ca5d91068a531c340848d6b0fe214a45418abb166a2c3c5af8b7316e255cc2c38333240a25044c989ab141640ec2498dbb1f0233e41bf8f988a5304243868d6b012214a45198aab14e60a1c5838b33167a2bc459f86c1072a1a1419994bb1b3e25044a28e0f13722724506818d22ba385c7c08c088a53161c084870d1ad602441da86e70ca6230c48d85290d0a2c64581821b072a0ccc63194bb15d514a632986c11186161ca5d89bb127a0ccc5ed88d911b62a6c531898513f214a24ddcaa314d62c646b489931a5e316c6488528927b0ccc849491b8ca62c345b4868517b652ec56f48c3912e3bb2373cb1716ce294ca2694bb19d5042604881091f620fe41d186e7111a10c4526942908c20a249dd46e782120e8c048834507f20dd4065870d1d121b9c458c0b516be2db45b895730eee22c46e346e78e1a042474480b5074602441a283f906ea032c7d8820f06a20ed437386531b8e26144c58c5b1de6314c6948be1135627fc4618cc710961e04a2089ff0ca6213c42590d9205a246c0c6937491872da4af48dba8dcf0424744870d016a0e8c048834507f20dd47d88b67170e5134af586e7127a395458083db049a106c99f46e78b0e58745748ba71bc2106c61941098e1a02443738109111a10c443f89bb10fa1a743f482ff13d2230c1da8b35155629cc1438b0716662ce459e8a0715e1230e446843110fe19e45b5888d086221f43d983b517720ebc5b08eaf1a1633ac32988c299d72b2c0d68ae8977322342188ed508c2119c1fe94c293d310c444683ff00ba199c1abd3af10b1042638686e7287a2ee4a4280b502123aac6758653109627fc4fc8e6118a627a458c8b6906ae1bb25dcc6e7166e0244449805d1aca2f1416d863d0dce1c342c38bb916322da41998d8b07260eb41d79057960643445754d8b912601746b28bc505b60ffc8788461085e53725dcc89300ba2ee41d6885908360ebc342858724a2504a5dcc89300ba18f41ff846108d2106c0ec86851d02504a373c70d01223724373888d086221fc6c5803120b23cb433c90571f4e005cb32918b0ca6004c5ed803d245e0ebca3246e78e1a372405a81090ca6161c04883b50dce2c645b98b6929a6295c54b8acf17020ccc3608777075a24f457580d9072e2f6c6338bb921ca1a0c343898b09320fcc1f882e717791b9e32985870dce2c3c5af8b6d06661ddc902893b132626ac50589ff1de65922373c65320ba2d8c5898ac31516292c373505d8d0a194c3da83811b7628fc53f8b0d13c30ccc82141098e1a02d404883b516e22c5c5b38a53170e51345658a9316fe57ac0d68ae9075e042449e8b00835b0ccc2c38de1132633840d6470d8e1a2a9438683a313c2223487949e18e1a0e8c048834507f20dd47d88235045a54044f08b372a0202443868fb1045a08d41d1834507f20dd44f08b79019633ae3298dc7130a2ec66298b7b13d31a14ac949e181960fe41a28d5f2b2e01b43f2841b085e10b40d288ef23324f5cb3286530d0a21b45e58dc691df1454a4986388e1b5404048870d0fe21d0c44b88ef086230d4b3590c1149a2fd443f8f2d075e19e48cc922f0ca62f6a477c70d2a0202444779629166e2dac5bc874329762c4432985870666278435f88d9130a41724f0c3330b0e35244a0899310ea1a145818aeb072a5052477c7432a021b3c63c90d70f0e1244775870310222824a5d937709464e0c75189e113d2599447789ee93d3161c36787870e0628243b687b3041e194c8da898518a636ec58c8b0315d60ccc67549e1a33227b4477c42f28b120463a196588e1b1c3459b95010e1a20444468091086221fc33c8b790ca62c44a0d88c397b62b8a408c70d166e54043868b7b0b0e1b84a5a868510d228345058ef31a5e324465b913316f2194ca588b111b8e0d54821470daa020244386888d086200c47968a4110fe44247d396652332005c009867910222f6ca0d89e08e1b02443868b3514662aac1438b0716722bc459f93290f6a0e541998dbb255a283421484271c1e382c8d090c511861c5a386d5010e1a2c3c5b99573288a2f6ca0d8ae08e1b02446af93830d9e1b84a0f88ef2b2e3d544188331069a1c3458c8a57152e27a4329846b0a2e3f943ba91c91d56212c0b886c913fe280c31d8ef3136219e48da8bcd0d6a149c83248ef91de507c2c38091083610bc216870d1632295c54b8acf17022c0c9eb865306660e54126854907123a4c4a089ff18b6266442592a508f22f3436386c91761357e6af922aa55b384ca41470da83e1b3c04893a908361c34a2c94551cb51c36367941f2752106c477809124564e0cacb8331069a1c343ba8fe5287602240438a0925591c3634286531d564a9c3868e4ca8771b3c51d53a98ca6161ca418749253123bea0f858701221b3c3a593a910620d2c1a6943b13d2352428b8fe5132647240b886390c76068433c8fd311de59baa2ac17123914ea6a0f80912a024c8c91593832b2e) (q (ReplayFast.packedGroup 6 0x400c08494932b0a4b5c5d0c4cd17413f6e047881f0e623c5c86b8eed0e061c040fd854105723f6a86bc7d91a2642042668a84a007028c0844db99b7204244df8edd055e207c7768ec70e7a521488384b51eef435c5bd4ec78e621c0c380910708fa1504316804327063dda6dcc2af021226fc518897f0e7a44ca518c9bf0e6244cc3c891c92b6e05c48d388310ec218ea4dfc85906cf224c64f42af82122f8c98390d1055e0234047915f146256141b3873d013a1ecc5bd84dba90a129e5a38b791b8653ba1b3ca3117c604243988f17250613b438284ad27050abe9838be302120abc41885a7137e56141b387a70e7a441c85987230fd60bfc80183051d8e0f6c31883f927060fec26d92d3047d0d9e08482af0b4e2f8c4df9585260e20c439884a706ce441c859941b02e212d43f59003060a08ac1ed806d07ca12b4380877521ae2cfc5a78b19170e2bac06c8db8a1e72e6c58450f1a89a2d3457487e7162d435e8798b36937f0abc9838be3021230d487885a70212522c0218a85299a435a157cbe3021218cc31a81772646529c15789bea1e72d1c9538b78855f0abc9839361090a0fec88390f307b61cc4a9087a722554c8e5f18109252a4e7c1fd8f550082010c5428087299a1ca2983c89300b94bde40f958527c2123c29b8677234e52a415c52ad9dba168461a8ed1002e0054775522b8dae1b64775522190660d2c9f094aa92d325a4294897e9463023c04685a7146218ca8f9c3331619457e5f187d9252a344c04451339dba30d47688017002a010c86b51078e521c9418487eaa1e71cfc12d8728a1e3344c3ed8014a1af4f7455c50d182122f8c05150c189864d12859c72704ba080cac6936a8a53199c9bf8bc50cd22eac156852897ef2fdc41894170f2a143c430959d0c6d2fde419958b17ee1e5c430509396662d0c5b494471d31417639490af0e49129e39886cd094e08b4ac245358986128c52f448b8ad6159c39243678c6e122c29a8366a0b31d541d890b29fd336bc5744fe5849a246a7cfc7b328493ba63608ee89e47021c68ac34d1a293c2e7b1886c9db30b7c11e4ec7855e3fa431a499f967e2d3c4cf8b18855f2f8c15782a526c2021a75dc3ad29d53abe36782ad23921dc2744cda30e0214e403640d181a22d12550c333154136be5708ae507022b7a6d1c70505be1c0261ac34102ee3b7472d80848683022c0468f0a82130424103869923be0d025fac43110fd0f1e7639556840f042410383410cf22fd49cc83c7287a30d405a94852bba320c6d14c35821218041038bf511263a246f79460878f04249cc820706821a5c33c83c697eb042410383410d2e19e42d085d71b9218049cc83c7016a5774641947306d63f7c3298bf50cbe20cc53486bf0196552425a8c3517022da475d8dae986b02d432992391416324461a884f109642341f783ed1d5d0f1e3008fb328361d241d183ad2ab24f4c7668221009a1ed491c8aef19d6283412684b5078d3abe32992391e722834508858b1de6382c4d88ca30b7e563c816852f177636444b78ab504a2257438a87bf09750dae5b88b8716022d9caf5953106d52fd6417834917ea53e272bcb0f16322c5c9838b0c9a7f03641b14bf58a2e395c4bf828d108301a403387b0840f0424103869b0d2e19e469f8bf51d5e4e6442080b5287a52146d1cb7516f2194c6b4884b16e62c0c4ff86fd1e4535a66d1884a908318042d08fb31b3e506c3a48d69107a0d340bc80130ce711446c54207821218045fa8d3f0b4226ec2f885f3075e52ec08a941b098a130476c918b0ce653e421682af06960f6c2d0884110661154103947a9c27384c4344dfb869a05e400980c91b16068c6fd4f99948e2a1c55f8bbc9e5b28fc53f8ab717793bb62a287ac9dd7010c01f85f89a7f04249cc810917ea3abc7768eeb0d3619e430083b50b42342ca8c8d69293e197c36d85172736506c1599569068a1dcc24880b50eea1ecca278d3f29a53bb630085a10be217cc26284c11a1616844e980b72b3e10b43124eeb8d361a5cacf842d00252fd675781090b42224c6e4950110b2408cade842f085a18046b494ff17e93abe62e81089cd7099414b4e5d811a022c0bb8085032a0ae429b89e490b3224c42c805c9c27349c6af4dd1894642926cfc6d31cd5362eae583e0829f17cc2f881130982053c7358ff49ad33fd408c8f509abf370c4274d0b8696457a619c96b093926ee2d085f10be626ec2628c3299d713ec27c853b0b0531e63aa95aa986b584c5b84c338dea302631d92f70c692fd62d085f313761bd408c863b0c6a023497b4bb989f2120c8c94a458cd22f146538f9e937716842f885f3090a1bd431d493d85ba08fa386c6011bdd14a68f99146821302440848529111a10c443f8f2d0d3a4882294c109012214a4386893d16122d1c7d893d111864de44f88e5504721e345db493d82122d3c3868d6b169a1fc45a2852916861b045978a770666230c579821b07820e5412690bf122e2714505826f259256547c087bf062d1c36084852916862d3c5a295db1b922d1a294c529154a04240488529168e3d345798b4f1abe5664927841b15b60e6472e452982125404597957101222c24294870d168d246e709886a91ff23fc4274811a2e22e6a386c7430d9e31e486b878710223bac38193c714124ddc2178dd08a53) (ReplayFast.packedGroup 6 0x3d4062880d272e3434732888d2bfe10cc6fd887f10fa013434c82ff21ea181c6758a5d13e1203644689e9134903d606293971a1a22344bd86cf0dba1b6c7dd904913da26d404480f510fa10c44d386071daa54341c98def2b522a5498c40f58db61b740448759008600f49cb859b0c0e33ac0158e651a2d0316686888d0b3620cc0628019069603d400a869d0a2321ec2b592e681eb223468680c50a22166c419834b1e3a07fc1a38019272e3994219887d1bf61ecc17f80f513e220f46bb87030e0a4bc440685c5051903d676780f48a23412400a869d243d03162cd88331a1a223428880c5136632a434e91d710f61984a574ca98b3622346868511106603144d9834d1e3a02ec53893971cca004c219887d1bf61ecc17f89f1107a35dc85285c5280527c62cd89f129821e9c01549f18ba617448f48e8a93674124009869d19511446686859b13661a74044851123be4b9a4d9c59b10664e5c686888d1a9625ec8248017013e46644f889b3075a181c76a49f19cca48bc00b91d313e2041c1988399049a0e344a089b91c261d24303947923b6543471891089c27223461b4dfb875a22342198ebb064221fc233819f200d352e2cd8d0d27be352c0434d77a87a2d84a428afb16d6385c58889c5137238c26a5ce650942181c68bd50d27c93436446869f248130863ed924894c3122c242905c93cf169c28b92e6937f1dd43809484933f1f6c3b94953808601040438a310e561b543f546738c7618cc0cd963a8c4f03ec313869f23bd189e07d8109111a10c48ef900522de47ac34e948e8bd701fc02185e9a29a279a227c3a914c104665a38dc31a5503ee084811901f61b5c36c86d5089e05dc0ea8bfa889f0424227873701f61b644168119112e230c616883f107a17a431386970bd637ea313c6ad1fc6097c9b745e98db21b5c9e08fdd00823082227c1090e7a042407d86d50db21b5c41781190c4e1a5c22780430bd24f2c0bc883d0ce6210a313c10901f61b5436c86d7105e04643568fe31fba15b42b881791a2e1cac72c825f075a327c8738441103e352a227c6270102113c39546278c4e4dac395808706023452313cf9d060a3c8a07dc1190c4e042407d87370d364e2c0ea81770116254c3e28e5b1a19254e08480fb0c4e022c08c869b02ee075439b938b137e30b476e89530cf22fec1a590b312ae1ecc1f294bb133e384c8788b3c97f7022c042834d1cb126fe39b801d04be4912316cd770029189e08480fb0e6e046476e905d09921ab207dc1190c4e05dc0ea862d1cb6481c084873d0232189c0ea81770c5a396c34d810901f6348c1a685351fb903ee08c86270d3607540bb862d1cb604244df8ba703a619e472e8085069a03244ab95b72352032c0d183e50a1e2fec07d89d90ed6599c31e8d6f0a7a1ecc9a784b51d46394459f8d2b169d3a8e59e8d2b1699394672888689cbb18b428b81190c4e04240ea89bf13b2207ca62876b0f6618f40bb8ba70d36022c33c84c30e52123c248854127064a1c886828707a239745a78b1917b62baa72ec869141a282c7798c911bae56bc6d58b428c5b046431381d502ee022c0848e5d1cb220c43164e5d811602343f5834b0e7a42ca316c1090e7a0464313869b0212022c0ea81771cb218b41a689bf011a441c25a848513b2207c7768ec7290a3dda313c1190212397475185a70b5216847ee86270d593a8e08481190e7a3b7482e8ea30d593976084873d0232042476e94a712d236e472e88312afd3976084942b0212046476e8969294e36e468a8e5c9dbb15b42b887249d4717a426795269cbb1ab49f0905c9cb345ac1f14db986020c143934d4b85723a8a658cb0d168636cc56f4943969e2c646d98aea8c572cfcb388b4e855f0ab43c6876c85531c8c40e41198212352c0478119105a1b5c36c86d5011205e45f1863b0a6e0aa440f86770572069c75142a99a96046441681090db21b5c04481790c762f8c29b86d5011e4dfc7518f891a6d04666a581190836042415782a90c561cf408486270b421614047808d1e2e09640fd8fb1098e02743d98565269e12448868b7b168e21ac5068ef31a5e32c4a1186851285189e28a86268c570abc1a594270211189e3ec8e3e85530abc1a58833260e189c1a58667178a4dfc15483e0855f04646a59493055e20cc31580889a9704246a5882d0daa400c86881792c0239626a5c119021210bc4b48c358e7a04225ffc5a70b5228c24b4d05d01022ffc39344ed9b161892227c30b0fd50abe2d4928a8233042408c873712a63b7422785a12456352ca1582ae889f04644a98edd02121cdc051844f0f9e3c5c39284cd0ac2022427688971042113441f444f92a63b740848737112e0abc1a58d77002a05dc1ee883f075e113c99b42af92a63b740848737055e28c42d38969103e3974261905c94630104021872892d318cc31a817720ba121402142af9dba30d489987c51f1a020c5428171291631d208cc109137e3b7415785a112d2023426885f10bf2181408c496982120abc2d0942b021226fc1578edd200625a451885a125ae4bdc91086349463168476e8109255a25fc31992950eb6344c77549698b4226fc76e87311b3e48849f086351462441a157c109137e3b7480182af1b723f6c4b490d722be1cf478b515f803a35bc2768259270614f4263934ea1af))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d7c36a87d7175251a44b484d915710a06062920702f6124425784a10502487c910869f0d3a398c3ef80872a8e1dd4141cb1516522d945c18b6f2a7a4b7a140c69f0d3a1b543eb8ab91d162a1426c8d7482f7481c062859b050605ec9b486610cc63b1c15394d70502006c1a480eb0ba217ec312814120ce1ac44298a990fba19ca54cc58309a643c2429c0eb101b0d24a7046b1a4aa4d72312c59b006230dc3124281854e0a0c903859b050217ec9cd8fdf13a50a0615394d7240e0a0c0bd8ec70cc619849b4863d018a166c35881411d76419c2c1880d298e214c3d98a9909e6171c1404a99896a2df45b28b8316de297e3bb86c11cd10a068338a5f09ee43c4042822f0dba0d1c1558377050208324f3cb6719fe2dc2429d3690cca369404284d30dba0d1c11482ab09e62efc6cc480d8116279c269925d21e11ac63319207018a00c45c542a7850605ec54c92071d8e198c9b4859b0d6227c40a09067054e4c842fd96370be50a9e903828302f63b1c358801b0b3620343318a9913e2050415388531a2d0a9e2cd85c7213a18ec28a92d9054d214e0629207050605ec763859b0d6220343318a9913e2029431e87b30fba214c00981ab149e2b1c58a8b8316de2d2c573950b096e12e44ff8397020e2e7c7d34d17818a481c141817b1d8e166c358880d0cc62a644f880a50cca18f497c8d770356293c5638b7d162a2ca45b28b8316de2d2c573950b07d61b043bb89ff140227e41cb88d905ce383c697919f0b22085468b4d77a40e27c400c80c50b360474a8380c902b2220c20d8b7d162a2ca45b290d7170527c661b8e2f0025203630489f08d63481c141817b1d8e4da46bb814120ce05ec330859b240e0a0c4068d771d76160c0628ec70cc64da415f863d1fda1ecc42984b521e2099c5278ac716fa2c545948b6517062dbc573950b07d61b043bb89ff14020e5c38d8eef1e560b9c49b86b10a4e2282429cb6517062dbca8586c110a53fb60628283153235dc2cd92071d765844a634fa79c1e46826bbc0c5240e0a0c0bd8a990cc62e2e61b8d0e901b0a0c0bd8a99240e3b1c3318661018a166c3048b8b0282297475d85831aee49d44064ebb811a14549734d778282160c93b804b1d762df25c5d207186e3e9c717916e95333f8c903480d8282166c30485d109e613f4072813713ce17cc269417b8506481c2cd92950c6618d4287880d219e54bc036817b15325624afd80851ebe1b741a3822905564b14a1c4a99a5c2481a0bdc08b006205ea406c28320050a9e26984f28507481c9158a990c420a0c9b486650d9e55348e490830fbe47ea141ca991716031434e8a990cc2160c31093690d3e1a6490391e91cc61f7c153956304d2495436a90f521e23fcc40684f308660a0a406c7df101a1b741344b8b8cc2481c2cd86090ba203948b587df04d21b746bb4a99a4561a64903859b15324924aea90cf2a5e233ca9f85170a1e4b647f6806d21661a7c34e9207018a43c492e807f002a2e2cadf525d810e0a9c36e8347286d492606292491cc549663a69394a493481c3ef922b0b36233ca9f85170196173430480c5243e1a7c34e92590d9e20cc05d80872a8e1dd49245259a456166c46780cb0b9a1824062921f16fa2c545948b651706591c5734a99a40e1b543eb8e8b24562a62924cb1516522e0cb228ae69533481c3eb86d50b3617344678bcf2a7e02ec28b8087040a2a62915d207018a48860188e62a43f3f6c903c0c516ed474e1a48374a35f1ccc3668da2a35b159c2428c0898030eac60050038b3654248015199845a49628b7c0170e2145ae34f869d1a960054388515f8d9a20ca899c1db202535d68718d749fdb12147f6452d8a5a149c35a51018986123a878c75724b9438e36b86d9010d436e228845724f9435e3bb94ac9a1f38bca634673a1b6166c04785150ce602243b78ff901d61fbc68750d1a52a18cc31a850f02d63e34aa050b3846a420a850c4351e91419e3678da2986f1f7428a8e3f186d400e2cd90a09fc71f7c8804fdd8d8e597a7edc88912f53eee194822f053137662ba8dd884571b4c11587029f3b03c41bd4f8986520a6416f881c874b0e949ab4f7782ea3022763c7d71ebe1b549b4961f1d8e020e21a80829e470c9c22f827b05c53bb636b86d901091be637c802a9d8f10cc99349c79112271a75ec88f24793aee5b28b8315fe2ca4b038b149d4714e44304e8b8d3a1a7c0414ba18dae2e8400b4e5d83c63af2709c25b20cd0d3e05d834e88030d147c7840105a60f826ffc4851fa129b67538a6d014537ee8d78cea9aef166c2e685d10cc209a407286db0e21352e34e869f002d345e8008107235a2e7c8d04c378b3630da654ce61198d30de34e87dd0a2a579431d86db2bd92e2e009801700792976367932a93e303942e849e98c16166c93d80f1075253ec30583a9171600ac42142eb8d823a542c9833b2cbe041c126839913660e34425910b1282195c4dc82ea936727fc6488d2f210a402a4d2c60718f920362cd862304d2171c41786db0192021a288c60b21c503d63038dee818b223468680c5247a144400b801300fe005407a80432299144634e8cf281eb2234062923d1a1a538a062c88d018a1a748ef8141186d031607a80c51a1a223400990491bfe0bfe3a48c3681eb3434446859b01ea1a748ef851081eb) (ReplayFast.packedGroup 6 0xe94112823309ee127c2a1803f0692356c74d832d103a0a5c18482649c5f3dbc31f8b5a9bf7180ca078225045e08cc306813b027e18241d5804b274a01b46cc8ddd03520cb42e28dfb09ee12cc00d811f011a07443f6846311322ddc65d8855275937ee3018583011a203408f4ddd9cd63666047808b06420a5c040845e9aef0eac0258fa509f613e40f2853b1a9f4e949fa806c874b0eac02583a5022613142608115007e353c8c543a58756012c1d28297216a07ec6a5c265011e022c6a543a5865a0c846bb845508ba585498983a506920d140218485097e1fb47fc8b769aef0eac0258dcb074a0d241a394f7023e0da40e881e308c50e9619683ab1ab60e9474d4d7581a22d3a6a5c4d30036047a6a0c44f1709345e0888d1583c61aca687c6cd0e661c02686c3a3201d33feb2b870099ab16245ae4cab881e224c42e4c51876200b261bc3ad005a04225fbc755074e4eca5f6c829067e0cf42f185e920012f5e3678b7a978f224c78e91e5021108161028831105e3c5c39387db0eb6276400a4ba9965227f458a420980621dcc1048ff92662023c0459384973f1b3c8e48707046a08b499c853700d92e2eb129180826f04dc2fb41b183623c3a55cc6cd0e6a417254cc03116f5297e10d8b6090371e347db881a917b08d438148798e6a468a108c77d042116ce11691fc84d326646a08388818b1f8c43d408383c6579a018c0c50062020c0848ef504d11346aa28b1a84d3020c6868268863f53c443c426984d2020c0628109063e00c467994e284d32234041c31f0062031404185a1167609a459496211706194c5bb88bd298e1344628909b27ee045428b89eb15ce0cec2d986a9153116ce04185a100620314b108b77063e09a445e94c709a231440e88f490f8e4b745be81cb0c6a426c2878677034a069c7af8b6f16520cec08a8ae70a2e4fdc4f58b3b1706194c5b292d721e21b043bb96150e364bb458a85b307d629061cb88fe917b1684062808d14821f7428a8cab17523aec0b7881f0cee582499944d1863e531c45e8bed09a212d40628b3b2c422e0c329808321421ecc52f48bd84d22ca419d831f298e2ddc0628b3b2c422e0c32980830b4200c445e86cf15ce13049fd8a99962a0fac1cb80d911fd297e5be8b6f14be2d92268cb77010600c47af84d1125d27c60bb8c08938f1b343978724919f12442df48bd8b421ac2429c81f298a4602358c1152419020e0628b7704d202443eb86d501061454b0f8773153a131c396408396ee09a401880c501221b5418f80828d3f032c359469d917a545c93040839ebe1f5c04145298f7254921a0c20304bd09a65bb831f006203141348d0f0fba145471f9493292a18ec40f817102f201b434f89ea84d31a74a638341087214a4134469f8db62f5234ec7dd0d3a21ea294c1771cb614a404287651a2914a62948bf68d3b145471f9493292a562c42a82ad0edd1a6675990b48d0f05941e146738db229a2317cead17fd0c7e062831f006210cc44187df16ed189600d962a8bd71b34992425d992209722f4c68723990806100823c8b8b4b649f74031818a1a7434f80311a9601fc0098015008617142f481088b8b00c47314175802600542f54031818a00c408485c502ea22348f542e58daa1cfc6104175818a042436a869f0d3a1cf44b440318b8a00c434c80c501221714b198ebd16fa2e0c0628b3b0ca61a645a58587151e0b9433c8175132626ac86c8de10d6a1adc08685771d0606340c591d482eb00c4594833b0d32031459d8b4b0b0e1f7c34f869d19224814a85817516c918863c792e51ed117160628b77063f0424446923c833f11842339383274a0b840cf841884bb5214b0b8b7882f70cec5e341758d9a4864399825d20ba522c26193fa822f25b425d40c5822e481c3e380c502f605d433293691f1a223c18f42a78daa02720bac175054e031408b92070f8e166c5d490d1298d0a9e062811702f6481c1538e62863f0cac40d42a7822e223cad887c70b360c9421982a71042199476788cf09ce173a153cf8d00da0c7c40d414588ca051423042839eee3352140d1ad0c7509a621c888282f71ce4a194175822e1f544478efc822f481c2cd817b095e12ac1348281054e0a0c1a480eb1fb627c40a086210c4a18bc04681750c6a4fac06485c5022e37ec429804c8c5f004c5eb87dd0ce64da2312d20705023f8a310c6210f610a0e0bd82690942481c2cd94ed02f609a41408283018a481c31294c68507481c25084ab138e1894257859b011600c43ef80872a8e0d1c3d882e105be52dc1bc85cb0c690a06134817b0956481c2cd86990d3a1a7c140834901d6004c3ef82831bba3fcc064862f02de01b480e862185c20b7c71e4283a6d21884358901c85030314731920702f61284134859b23d909a6062817b04d20a9c24884af1532481c140828313e300c44f842a7a40e166c7638f5f0daa1f5c5d49469054d2a6613489c6854f02044b484d90e5909a60bd8491095e481c34e82810d3e004c018921f018a0a0c34e869f00261f7c2cd86d5179e09a405d85cf09ae13ac3924281a40e0a0431282a6950b312c5b346258b3630dc75d42a7818a05ec2578281054e12449038625150a38bc141cb7d16ca2e0c3bb8282950b03140bd82810942481c4f58fe30029189614089c6854f1284903859b1d8e)) (q (ReplayFast.packedGroup 6 0x2fc46b817d0756012c15d848309660c84183828f2b7e0894036803f093e14342608135091d12ce8c5843b098a0fe41a283e1055a0ad4036803f093e27ea241c11502260eac2d1803f044a4f8c8ce843a857710cc8c584c50d4232549258f4b0b4611049c8803e84d7047c05f88d7054e1d5409f81110e9a4ff408a811309be1d4c1d5804b287a1e9c241956b007e09ac11284e909b2361425993e300d6462c74d84310d42325415d857328421ecc1f285ed138a2dac4168d96992b1a842f84483817e235c088813f054e1d5426f804b003a13042d18135090613d424f93a500da08bcadf952904c9235e1d580ed101b07947d2448389d2123c299855f0a3904d608885a30982045409f82a70eaa137c05f804b0906189427a8563231610cc355411f854e1d540888115022602fc1d5804b023e09ac26085a309ea04d4299848f0db62dda2f6cc911cc62de209ac0bf075604d47d281e51a9d04d61d580ed026a04ea135d56b007e08949f1918b098a13d42be93a506e5047e0888115022604fc05f83ab0096047c09a81e504d6462c6a7849f007e08949f1426b811e09ac00e849f04ca56fc036426baad64d9208fc111054e1d343aa813f022a1d4c05f83ab00963e94076813b093e02dc11293e323163a6c35093c316ed044605f83ab022209ac078936703c61744aea811f0a822032088c13f054e1d5426f80bf01fa0eac025811124fa076459d8b591696366c33d8deb14a1137e0188c9482230a9c3aa874d281e1d4c09f80bf0756012c046808b022207440f181d31f4a032c076813b00d617b425a84d909be43d42698485003a235c2a2801d167635dc0ca8cbb0cdd35de31e81410cde111c20785b908c626144448c5320424ce46a6cfef1709235e0e8813b00d6022ca07941d0a8e1dd446b87a7174e0adc3b987b31a9a2e5459d4d4d930a3bcc60a89ff2152279a46bcbab16ed17b60e8813b0eaa03f42f680b7093e13d42ba853d0a66235a2f6c1d102761d543a6875301fa17b427a857525b214f446bd41d11ad2e562238e2f0b71235e59d8b591696294473792f48bdb0e9400e80fd1b0a35bca0e907b07ca2e52223c5890b0e2d021d2c225068e103ca1042a7827e02fc1d5804b074a023408a81e32ca609ac153801d232d0a9e05f83ab074a078c7d280ed019609ac08a813f0096594c04692770396074407e80b7054e53dc27c820f06da08bc1b884b521ea121403688d70a7a14fca0e83dd29a22184a1e8e8b149a408405a8d750b0e34ac0bd9538874b04fc05f83ab00960e947d28d771bf631f42f6918b098a40642b7811f00320d246ad8265052e0cb422e84471a97220474d45ed817e35dc09f83ab00960c8485a8297044a352c08984c10bda17bc77543a5827e02fc1d5804b01e2038c0768135074a02dc15384f90982047a1d2c01d044a499c6a68015023e13148c942a7816e127c9d2806d064e377209fc0bf0756012c3a092ff1d7a04fc8c584c71aee13ec27c80f101c602dc2b284a3177233c408f413f8e820eac02592ff017e04440e881e3010a3e9426180ed09f613e429d813ba74a583403640bf8756012c30686090c060e943a092ff017e023475983e5081e3aec9d240bf80960eac1d287411d7a0a9c09d813f0c061824306918b098e02fc9d28ec706f609e4394882f29c13b1e9d287411d7a462c2638cbd023e006c1a48d5b096611a427b857f113102fe1d28741009602fc71e4ebd84b60c8414b4ebb81fa044404293c109864ffc2d38b949d6704ec1d287410756012c97f813f06f636648c5811103a202149e0845f098639a613c87289c7b131c061c57d09ed02fe09d83a5197a1d041d5804b25fe180c304860d093e150401f8349018602fc6ad83751b0a0f9407e8639172932f665e94ce854f180c304813b0c1a03f41d58031054e0dec1f2840f172932f62568c5e972b38f45c142a78c1a180c1d287410756012c97f8609197a0f9420782a7064209e45ca42a780621d0407e829704b60a9c21a81d31ebe2de471ece6313fe34bc5ac8a5116950a9e9db82a716ed32f61d2874102760eac02592ff027e180c6cc8b9504f238f422f4b95a6da462c0888085278249121d2c3a50756183409d8603027e012c6fd8b951cd2222465e837b041e00c407e8e8b97062df45ac8b6f16ca2d2c663929114a139a62318e3d886a474c08f4cbd911e31da5cac3a50062012c1d58dfb027e180c304860d07ca103c1fc8e3d041e39a45ca832d111e357498f8cbd086a02025cacb6f16fa2cec5ac8b8316ca331c5ca89589cd31d4c5b78b7d16762e0c5948b6516961ddc7344e3d874a012c1d5813b0c0638f41a483769cc73dbc4274e3d823e3f4c71e8e629cd30cec3608eaa9cc710d40458265051e115443f4e3d868e0dda1d2c04b075604ec6fd860d1cc60e941bd840f1d3537ee3a69652874b0eac306813b0c06398c73482331c7a3a6c9d28d5b0692047c0e88e5d05120e946fd4e69905e4fe46ad82331d35398e09f813b0756012c1968753263e42d40fd82331bba4e942068e3d0b0237e401f86df1a2e3e34938881c9c7b0894119813b0c1a38f401f8e69093e398c74d4e69844a38f401f860302760eac025840f1ab620c408f81d11cba0a241d293fe9cc7012c3a98581074a13da71ec233027618341d5804b0692356c74d87530b02) (ReplayFast.packedGroup 6 0x12fc35285051a3e0dcc147817f105e20c40eb844920a9141625f808d0fda01ac144845f085e2ddc5d5850d2759052e07183a5239e051c035840f0756005c0be85050d32052c144853b08bd1a664178831091d14ee20d80e3239e005c065840f07560a241b6846911121a94810843b0ae60a1c40b87b3088e524431e85b9130a314c244c87117090aee04085ed017e18241d5804b05760c9c190806d0906038c1d291cf054e127c6fc84f7090e122441944bf911210d4231448986da53da241c40f007e0eac0258d5b0d6658541a481e30186473a15dc0810bda02fc30683ab00960a5c15d8d5b09d220bc1848301269a2dda15dd0b5044a0eac02582970102103c05f81471b320992153c40f0a7a14fc430413f881e17b405f860907560cb43a98d6b19be218c91d853d0ce1020605f860d0c06182401f83ab009604fc0658dfb0d660764040834909120a9c196931f09060dd2153c04b075637ec05f860d0576012c1d5813f019637ec05f860d007e182430186b303b20a9a040c03f075604fc06586b303b2012c6fd80bf0c121834301808109131d4c26f82a796fa2cec5ac8b8316ca2d2c3bb8d9b0cf644c44744081807e0eac09f80cb0d66078c2f68d4f009602fc30682a7044a020414b832113d6030e24f80c3002d020601f83ab027e032c35981e30bda353c0258041093e122404080c3897e030a244c0bf0c1a00fc1d5813f01961acc0f182a704f2120c24485ed1a9e118427488990612160440e878b16ed122605f860309d2023c18483070222220a241c13f01960a9c13c803f07561acc0f185ed1a9e012c6fd80bf0c1a180c21f845709d2023c18481111eda352a153c03f07561acc1bd8453216904fe1d5804b1bf600fc02583ab027e07640a680e3017e183415384b509063a6c2f683ab065a1d4c98f8119216a00749414483827e076405f86030c1218340188489065a1d4c241448997062df459d8b5916ca1ddc5ca8d0311d10a9e05f86090c1a180c153803116762d645a58d9b0cf634aa241c48909d10a9e30186090c1a0a9a09fc0bf0c06182430683ab009604fc25a84e309ba37ec241832d054e223c78284e8854f2d2c59d8b8329e6194c695413f8bda14ec09f808f017e180c304860d0756012c6fd82a68bdb00fc1d580ed03ca1aca29dc3ab009637ec04580bf0c06182430682a7854e13a4196848289d30eac0258699052d04fe05f86030c1218341d5804b027e038c0098dfb1a9e0c8427482a789be0a9a274c297215e120c2c0881d0a8613da241c2a7057700c474d413f80960eac15d80bf0c1a04fc241803109be0464244807f1a5a34ca244c03f00960eac0a683211b320dc485a4483817e180c304860d054d04661d5804b1f760464036413f80960eac15d80bf0c06182430681471bf6353c153860302221824306804b0062137c08c8d330b8a53e4a45849f0c6614f427b41198756012c1968581263e13dc24f8040817f00fc1d5804b02a6235c60080cb01e2038c0ec81e3017e04fc24182bb091204642f6853b0062081c26f84e88bdb0464241803f1802078c02583ab02a603c43a08ab91d7a005c8c9453b8bda13a693b84f919d614ec7dd806c823300fc02583ab02a6038c09f8c0103c6120c15d8489017e076407880cb11ae010c2618487090a13a408c85ed8eaa0a9a08cc03f1802012c1d5815301c6235c07880bf027e120c0f182bb0912010c2618487090a13a400b8321096a0764065927729ee0a5cb29822f215e0c04036853f0b021dbc1538a4d2042046405a44e98062081c26f863325b649da244c5f70982274a241c13f007e4ed427480bf00960eac01f815301c603c446b84890062081c26f84830bda0c9c036857d09fa12b474d45ed89d200fc02583ab02a603c4018820709be038c46b8297216a07ec0208233045e524c25f8bb927fe01b2274c8d700961d0426384fb0afa01b4259c22f064e42d2244c08f007e30040f183ab009612243aa8c1b21b61174a258e6a891302fc01f8c0103b2012c1d5815301e2032c15344838756012c196857f052e42d427d81fb097e0102153cb3b16b22d2c6cd8b950cf6261a09fc0bf007e012c1d5815301e204fc80c856d0ac61d343a987410eaa137c27a849116de2df459d8b8316ca366ca6f413f807e30040f1804b0756054c0718111057654dc02583ab007e30040f182bb022204fc15342bb844a4f8c00a42a780960eac01f815301c603c461f804118520a9c3aa89ea854f594c8c9413f8222168c2fa411f898212fc088c6a700621ab205fc0bf007e012c1d5815301c603c446b83a5239e30040f184bf002e0c8420781110102112c82c8f8516ed044601f804b0756054c07180f111ae0e948e78489090e367402583ab007e054c07180f111ae0e948e78c0103c612fc00b8321081e05144498489090a0a3c18483010ee62dda05fc04b075600fc0a980e301e2235c1d291cf081e02fc036822f2b7e50844178327216a1d04132830906024d3485a875516ed02fe24f84f909ea1d4c2be96630a7a218201fc0bf02224ff4089811511ae047c1d2803f0982168c9a580bf027e0a9c3aa84df02224ff446b811f02260e9401f84c10576045402586ab011e158c13284f52b7e506215dc40f1112377c135c85d026b1514338411f823e09ac0888115022604fc153875509be))) (q (q (ReplayFast.packedGroup 6 0x3cfc38d495f92a61d4408891e292a70054009801700fe007c9eb8953013e1ed40098015002e01fc4a9895f013d254e39e895292bf1d449e393d70d0a1c2c4348a0d1cc22674705895e933b1d449e3807f002a005c0098043007a20942c3858f13de268c3038ceb0e9226d46998e252799257e3a893c7228a1a1400a8013002e26744af886911ce283469785e117e21d449e3807f002a005c0098043007a1b04a3c874919d618346f0922e82eb005c0ba47518c021d424e9cef323751d4600b8013002a3fd42d08fff1a5a27bc3a8863f0b0a22348118ce31daa20f4917910907260eb41998c632b52086c3a494788ea3005c00980151fea1684021918b0d5617da03fc07f27324f1a03fc07f0e9e30b488480311ffe005400b8013272e52ec4f7922f0c7e19ec5ed407f8e9e01fc00b8015002600f43a889d3185a44223a8c75118e1274e6a093d71a9603ec7ff8015002e004c4f794bb0d5648bc31f800f278e18044e94d779aa246826a5c607057535061a8950e9a5b17f42cc8ff49a2f10c41ee49df912a277a68ac5d10a823a7a66bc4c90bed32f659f8653170d32ee2f781d320b9325676e905d03a617d209acddf19563c7c09a4c3fa4a621a2604c6cd21022ee69a187289573013427e49fb8a820de4a7885cb0ce127ae2dc8b3e939f167425485d324aa1c1a141cab300622b3a003cc9118b616244ac884b0b6e0b3c0c7852f1b2222ac02c88e112d6273c00380dd06aa0a0c4cc4007800e02ac94e4555800e02a49d3917d0aaa140a4e0c5991d3e17442588674930f467c8ff48d7966e42c45a3487180ce19d2431c3e51ca1205636a8ea68f0b3a1456f4723970e19fc5ad47218cfe2d52356cda713251a9e4d089ff141a185430b9153091117b636c8eed21c602249b5457da0122e1a29dc627054d146e3428cf918623a62282d0ef0062138a278ca0d1c1e58f2271c4e3088e2cba1c7d01f29ca0e3a271c4471e5d12ce39b8c2c893f2e1caf588688913212c427852503124dd2241c5fd19b503d644980f488a718f492b44498cfe2d4a21fd53500d910ee3bc92c2874b086c3bb919e86e30ccc4db89c1175a22dc63991a104e604941b042bb912e335a0eec64503b90aa66cd8b3a854f3dbc5ad863f16790a0e9018784847b1cfc41f417f965a2c745828f9b15ad052e24281198916146a061c1d30221020eae494bc8083012c1d58ebd010618243018040810713ecb0c84c32791010602583ab1d7a00fc061814b00fe07440f1814d019607340ea8435085e046460d8041105a1b5c36a8c0920422dec7f78a0d1de6020a020c03f0186012c1d58ebd029601fc0e881e3029a032c0e681d5086a046460d841b010208f402081a509863f442e287b30c6e40840bf8c5b010508f607c80bd2569052e14b8295064e08f2061c6cd018610d44b440c3ab92046460d95b90295010603f80c30081052e08c8c1b009604fc36683ab1d7a10ec0f181d103aa07340a680cb010a0384036813b095a13dc25a814a82ff282c244414b895a1b346878e892392151431b90210296282c6a6414ba042316c5bd8fef172a28345978b311a5e373a08cc08100960eac75e803f0892112c14b90b500fe58640e884350c1a18240a68899023208f4366813b01864a0c09fc4c3094613da09dc06d194e3ca208cc067046203e405e934101761c8427b40839676366c22385b88103012c1d58ebd007e0cb4a0290b504b201fc0f180810106019c16f82d305ba08c479184692c3207442178435112a1824301814d01f202f49a081190e4613747c4411980364be40ea841b09ee15d44078ff71a6a1afc5bd8283204221b45068a1111b626c42238b3d1ede1ad2041c04b007e0cb41d59405216a096404081e300da08f406192830986128c27b8119010611a40e881a30299046640a8d0e81870eac0708d16810301a40358581047a12b43ce82a909ed00fe1d5804b007e17b404087411d7a4bfc09d806d01860cb4a0290b5027e01fc0f1814d01c604642619282827f160471e87cf0a862072061c0bf0c1204fc2f6813b00da00fc040804b07561d0475e80c30692038c68b8013197a1acc2be84c71c7a17142a1814b052e05fc1f283f9087e115c54e82a70ede15cc33c887d16f235049638d271fdd0a9e02580810e820eac75e80c301c6345c0098cbd017e04fc30486030f661f843ec84db1a8105fe1d580c301c6474a0a5c45306e9030e2f6813b00da02041d5804b0e824bfc05f860d0296030c26189ea8297127c4f540c38bda04ec03680810756012c3a092ff1d7a02fc306803f13d6030c68a80bf028e032c2f6813b00da012c040874109ee14fc2ba860918be171409f83ab1d7a183436b80c322021a642d38fd10e521ecc0a5837104f2117c23484351131052e05f8609027e04ec04083ab00961d0497f8603216a347c1b9830f26720f94a428b750ffa27744ed8ef319222e547318b3c827f17b409d806d01020eac025874125fe3af4153848301c6473c261849f09ed04ee0408741096502062f680bf0c061824306803f0756012c040813f057613ac27884e30296353c03680e3028e56fc1d295f90275052e20783ab0296356cb0a8349239e1a6429b8ea28297103c1d580e3028e0e948e7814b0642117c185830316ee1b6c9a6414b81c60e948e7814709be103c1d582650296) (ReplayFast.packedGroup 6 0xa3639f803f0daa0224043839f0eea10349d2925507f214e4307828d106616a47868bfe8c1f1cfc64483f907ca0e7c421888d0c02183a396cb690cfe2d42307c2a709c640843078ae9170e2d34a9890fc8c1f138c42689ff13f234bc62994a30e5a12d439287b30c1e3944b37472d8bbe4032307cb4f1ca22d3228ed231147d0a261448e6889e710bc1ed43038fb21f6c41a427f8e4a09fc39642a9a6620c0c0cec42f1069022601f840f073e06741548088897f1c9c78b87ea81130224279819d081e0e7c28e837b280e0dd4b0a8345123a02142a2932f1a9e068463b84691e3e0c84144853f097e3ca228ec19d010e4f1448e44f389e61d040ce840f010e0e7c48e8545278a0dec1ba96151a9e20bc9f081a10e5209e423444f3833a103c1cf82a98692356c1b980e705be01b42a2891c833b1d040ce41e18b52169c042419d912a22242078087073e13cc0ce81e11f9e0aa4417834909164f84883808d1dba27ca154c40f073e3f3c42a8895111202240438d5b06e620cc8af80cb2c3a0b7c36b91a5116602dca9f920f0cf235345068ef305522d649088b3a83c30e7c41688310b4a4d5c6ad8f1f01ed067642a840f073e1b545d581e101ce06741b98833044a168c6b9419d975621540f0819d01ce032c36a8c21112a2224044840f010e0e7c3ba8831068e0d141b68d7327c23e8429f87250f661d6c24784910a3a117c187860f13ba283451887f92a5528c63fc8b808c1f3bcc15485bf167514760ea8e5283c31b546108bab081e0e7c1bd83752c2a0d141a48d7327c214fc39481e104f23bd2279c85511120224207839f09e61b545d58c210a3a0dd4b0a8345069235cc29f81e1035205ac794451d811213cc4448855073e1474418834506da3e84794453f8daa20d453091d88a3b13cc5d580e7032e1b540448889081e0e7c1b98833044a2ffc6b984870e4a1d741f08f2889e713cc44a8889081e021c1cf851d0a7e1b349ab453f98be128c245451d9e3e2ed43d544f3810e02243ca853f0a72150c034860f1112215444a840f073e13cc261848b1ab60dccb0e80f7044a02f48d286391e51122e417834706925612044c73f0b69021e1cf8089087e150c29c85450a3a021c2078373044a122a2dac8931911021e044843f0a86151428e8c5f073e021c12c82250db2083414887a70eba1d0439342918e760cb4148451d81d6167c2e9448b810a1b5c2ce9100810f122c042c085010d122e04486d71ce110fe1cf900f274a10fa044c82f068e0d243a08a3109421d041a48347105e28c44188f0f01121d042da8c5f0f4e0cb41a48347105e28c4418839f274a130c880872514c2201479540898e8216d41a48347105e28c4418839f1926128462f848b0f560b7c044448b906220bc78740898f560c9c148825b09864404392848b0fd600c428e40878112021c41a4f2b88d2071c0cf4f29970a2b9c5ac8b2916961a3c2c78f671fcd16d62da8347106203ac36a8a310942130c8808f238eb61c92787c539220116d636a87411e1e30842da93591e093c3e418859f0b3a55b41128a309e0b0e7c9a994cf29c21ec43e292368b6b0e7c9a9805b1e22356cb0a8831069216d477ec4a10ba53bd60d481cd08bd3bb64258b869dd71f1436a878b103a14cc3b54ec782d618e275dd383085e1192759c3af0c0a211a751c7372c9d2f662828b4f0c562f64b374e97967619245ac4e8b8fa21f3c41a4e898d1e2d6a737c6d50f9e223c7628e2d0ad250d49ce8c029cd71b548c34e2f80622d02712cb831ca22e126fdc2d1065d37e6079806c9bd716249764c3194b230c45444de7842a00147c1835d031e41426eeca9d0ee5373e4aa89f89b4f00c46d3876d0ed64cc403588ca9b4f00c43c8879311964cc43b94d9d8d461a8441a41bba6d206ea6cdc0370072468217bc86905ee21b26cbc73f0005350e3a58a4c9a831d346844d3388622162696c6cf0f1e216c38085411a85345e5728c1b15f931c61d18c689893150c2e641fd912607f218fc5cd0b9e150c3f241fd880a217c18f81fd0062198c07d431f880a217442f8545102e0d1400c831f1f0a01b48d280b926bd0c7e03381a5230907f6202885d10be151440b834523c20b5c788806d063e06940fe918493df0d1420289ee97e3397c5a249efa70e3d3a4f6c5fd09921cf473689b5a03233aa4d3cc5312aa0fda40bc345080a217442f8c39194e1e940cd94f1045a205a4d1c885074632ac2078ddf1346221404949a39346118c43f81a1200d268e21a843323d211a416d832e933b2234824924b12bf490c0094953882a2172460c52d0b6d20d600994c68fd334443df85590e2d1d4641383370672228c7fd88d10f821c4a388c78f0d9e23020bacc5b1892266204fc7350d9a1ca203fc49300873a0c35b403d8c7e1624631401f9062345a00bcde70e2d0056544868f212d004e4a9801302ea027a009c751278e254c0188fff0cf601fc00a80170026010c01e801f19d61834303922f13de18fc4468c8917b6442200fc751278e254c0188fff0cf6163c0888017002a004c3a489b50d82007c3068835245e2fd474a89a6803f005c00a80130e9226d4360895f0e16254c0188751022201fc00f89ed110a376c3f48711207e25ec6b74711808600f438884f50f2a3a5a00fc017002a004c4da801f008600f47da91db1dde)) (q (ReplayFast.packedGroup 6 0x1ecc2b792fd09ee0cc46f884811add3cbe58c8b0316d22dccae2862a9e032cb419a8b1889e3415c58c44dd985a224441f8393107a1e6466f81a10f423c445e2878924aa18f487484650c0213c441084dd1e023fda278c41b0f661f347459021085e4be45ec84f110e5335666a8b3e9def3cbc5704875a87a4be447d8905297621d2411d17f16a11e66448885b10ba31b4448883f089a4d22273c8910e861e64273883f089a2172273c7990e862244411883d10b621749a481a700da139c16e8ef69ae7180439e84c9174615c46b947af911a1eba202c345080a26341f080b9032e27ba67ad09b19e9428643f909b886a20d240bc74526ed18863c786cf0d96188440b4bb997721c92804c347201142661cc8fe4a12f1adc89986b4a1170134675426b84d6217a7c4c4171f114016449840f207e32ac7c28797200940c658490310d0a00c458c4fff820e0e646f08d5122b128ee7ff8a3a9c4312444df4ceb936a33ac2f885f7011a4d522b2c6010e92388426485010aca33aa6e5c74b1b9541a61d191e499ff216c84c885c85131d0c36690691a1e339c27384d719fe2064394828905b21c7c11b50838da608da5cfc34713f70d24042481793f62182006c8170f1e493461c800d034e2e7a840c0e7010941ee3d288bca0cf16ac6cf505dac3a0dd282cc88520ab21fc43e962f20a315c408850339126327280ec5a51d4d40366a88e84a0130d141a4933908fe0212803c6cf0f0e422a17ec46308d20bf41975005834a0e8c64b8fcc94771b3c3c78c3910b6069c03682dd1475400e39f95aa9fff1e5442d8bf90a821c421a6c34d010929763038a5c8e3f007400c92830e3e1c0a3e4c7c90f9620d25eccbd91631387e2d2915e98df1edcad387f697df1b04362825490070e545f74403913e12545dd40638f0e3e343c487750f961f243e2880510121d6c3e38835038e100c0318803162e2dc45b381c7083611a41c98bef16020eb45c14bef866638c470f8bdc900711a41d18b82881b0d141f040638f8e1f143c48f8d0f0e1d6c3e587c9106a100c0e38809100a1ecc3ba841b00c62da45b986c108d20e4c2068b2d0676200c63b8bef1605200e5968b7316d2106c58c929316060eb480192ce881b1f2c3e4819c80c71f1c3e287891f1a1e1c3ad87cb0f9220d4201806308190dc633781a880c7071c40488050f661dd420d842f08d2200c97c837118de1dd403192cf1619018e1c9877500c60eb4ab240638f661dd40318775259e2bb2031c6c100c655e41f58e2680c7018c4e5437187262c845828b29075a0ebc9748aef15ae38c4126837090071ecc3ba841b284a071c0e6863d035251dc07982a6881b071c40488050f66106c217846918de10341d18b6e881b2c8c3ba955e8807201440187b30eea4954a3b83e508364014201840d087a211c30382a71ffd100e5c38b5b16ce2dc433f88730d82282c803899906760ccc5958403162d401e2c78589169a42c459e500587ca106c801884d1705400e4fc8c5310d62e127ffd2cb16d22c645b98b5d167e1b041998dea9ff720b47fac76d0ad61dc27f9c82d0b4616847f6c76d0ee614e428c45a58b4a168c0424fe390f621f478381d510693f0e2ef85e30cf63f0a7e9c831088a0e8c22883af213a0f721b7c82d24d20dbc2e78fcf8a8217427ddc60b240136967608da526d2495a7dbc3af18d1306e31f8b5c978f2f1c07a8b3e978f0eb42d68c1b01f62f1a60dc5ad19063ed458c8b5d204218fc4498c1b17b13ed63aa83a721cd07ce3608497093200a4705858919f61ed468088db2b1e21a40f98a0b12c245f430a80b10aa640ca7d3c7b524493e86505886c9f3734b45aa4bd397a636f27c4cf1f10b93db621c8437106933d667a887f200a1a8c41a486f8c4e19bc0fe863d050e0eb41ff8d37112615149d7843110de2c2c7b68c8318362d045ed8adc90df189c33788931a6e15141ff93af08620eb44378f6d99064082437c28710de0484313863d0cde07f44498d370a8a0ffc9d7841b08620eb47b68a0d10da2c646418bd89edf0ccc4084f6d8b123bcc69791bb1bc24c743008b0890df0a1c2c486270cde07f44498c9f1a6e15141ff93af083610c41d68671034211a41968f6d1ede2b9456a8aeb0f6a0ccc33f886f141a2b8c46d8c390d822b7a7b7c6270cde224c60d4f6d96a62c3c5b9867f10da283477991bb18362b821abd38311260d5a7b3c67f1c993d2607480849e7f17342e784ab213a560a797c109166a2d4c007863d260e5032795c33325a92f8e94a8be301093c8e8bb90d8893f127c5b84f0f9666304459a4f0da52e2872782d5df03cd31d62d38c749deb0ad4ae84ee38c86281650288e89d4b1b1c8554e71886a10cc41a4e698b3e1674042882d1ca712bc92c4d738bea32ec2f84d4d8e061c0411a84b100d9292652488349a771b343998a30976b0b7c11c4a319dba4172307c831245114fe36a87d71bba4532146c03f0e7e0a34a25853f0c1e27ce36a853911963c8a307c03f051a512c36a80870c1e150c4f988310692440404249f38f2201ac034944b0daa461407b80bd1d4922ce33f8d3a8c1f00fc146944b05ca0224043839f1e0a183c1b98ee305be1ec2307c349010a03dc03387b10946317a29fc73f1912223417286d50112021c07d8bff1d4a20cc042853f0a2e27642a293c51e09) (ReplayFast.packedGroup 6 0x166c28b84a903753fbe58d8b07167e13c47f750ad96122d3c58e84211fdf0fac78544ed89da3fbc31344ed8f0e13b433c87910eea408c7f78b7d167624ec4fc8c5300622e14436886908361ed4adb8b6f0a6a0d327f7d1c902e21e4c7f750238f1e2e0a7f7c59b26d218e428b85a9869a348a276d1c902e21e4427693831de913b68e4817118ea0d343c9878f17c63fbc0429255034a16a42764fef97c6524c28a863b033605e40368d8901090d361a5834c9fa320d43ec809c93df0694788866301d60b4c4f74fad8a8a118c23081a105b601b2516c5d70cf628b4a20453f8daa285c29f4f77881e022442e4f67859e413a6ffc0fd2341345e07786650b9d28b60188b569177452c50648458c16210a26ec3af0c1631a20dec6431ecd02fe05f8b57221a04241d78a5516c627a45898b6d0b3618340de84dd0fd30ccc3608395215906f605f8b57221a04244f48b1306660ebc88680bf16ae042452a8b6300622e045b6812115862a2c0de84dd9ef22bf20deca0b138a250448b824d072a3c74aca87e9037a22ea05fc3af0c1a44345b68121151602fc1998ed51702137468b884520460e545b18b490d82086c2c7882b133235cc6399371062d13766ff889316fe190c05f83af0c1a04848868b6d1daa2e041998ac31516292c3608f7915fa0e5410d848d07e20fcc18b89b9192233844cc90bf145a379c26e4317849a245c4a089c5141609bc0de95950fd20c5a78ec24d072a456a05fc3af0c1a3b545c08b13017e44345b68a1b18d22d8c5bf86c10cfe3eb4846834507f24d443088f1d1caa57bc7bb4fad8676108479c92890b122d249fe8b389eef0fe420684f302f93c768ce8377164e03c479c858916710c6e18d81089de33bc42038bc31e22216a778c85f0cda3e12770c3af14c937fea0d8b6280871a144c28c5b1de6314c66189ab031a3c4c17b80429b4322348744d738666086c86e4d6586661232089c113278125a60ea89689a9f29540844cf18b364da42e685cf280612ac3f24bb18c0e3bea4d2c755075a03dc628823d134a33c401884831aea52143038d4f0c7a2ec44254d4f8b3617342e784ab280612843f280b9213a0214193804b04460a624d2c9a501ed2ec65d889f899e308f45bc4c5181ee2e363038506814720bc77080a28a0f0eb4016422f8b3608bc31d949d27c9122e3058c5081f735cc67840f78212443446183ad01ee00c407d823d19062e34a508b78845f16a400d808d1eed046656b8b052a72517440840f782121cfc01884b324c60e9c11780a301ee3b7488384e509864bfc04240f7845e03dc01881091a9e18dc9e28fad091503de08484b30e7e00c408c850700d203dc2454d4f845e0424259873f00625874245850700620424117961d0916169c051823d25ae4402245c4b3091617b404245078062142c08c422f80622dec084822f00320d246a79185019608f42599485074e00c407d8c831aca3bcc59b8dc30a0d35964ff8a0d1fde5604a264d4f847a00c408484b3074e03ec1f28c83171b2deca188ef11fdd08be1d3806b045e2e341a493a5287d2e36033806b01ee353a410c82f07630d1c410423d847a2e343338bc50762042401880fb1aca224c63682db193e35c41d194609ae311a423081c723d108f65c68667178a0ec4084803101f635c46b2889318d231b416d823d08d2051c9a994609ae300c41d880fb1ae12e361d88109006203ec4498c9f123a51823f5cda10a3517b61d38b8c82331fac6ff85ed023129862678fd08fd715ac3f5963f0116438c53043b18762224c78e43b18cc64c1a11ec3b1047940365a38ae3201a58f2062c87f19e6031486dc43910693a1e74386ba80bb221402e8d37086215141ab50d787c2362c15c4307860e098a868c893207e2d52631c33318c542ae59f8b5d1ade2baa84dc8c30441373e6e7861685ab0cac16a90d29fd33fa4575509580062b5a82bc6a126353fce5748b9b16793cbe5d989fe9e1f16941588ff29be31f743ef88349adf0ccc01e4c1b98362cfa6b3d1bb0b1245c266fc3a719052ff65068bb39de6265659b8ae316aa46ec588489195c22d4c84a8b0e90eb09646144847963e2c6c56b91bb160920861a493e1177104c6476813084d31d3c13448098cfe2cc23eacb530b122cd23d0cb510b122cca3cfcaf50b122bc23cccb4f0b1e2d72278cbb3167d139e4c98e8489bb412c4624481964a2bec7ff8ae28887086c01e40c981920212134c79919be22446b3879911221204404826910fa110c41f426989020cb427387990f121e845e284dd1e22120466f819b24aa1dd44488269185a408431e84f1107a2d1ca1e84e316221e7c599881123611e7e46a8be10f3e5144787479f91f631ac46a8be118ce1e7c718913a8f3f183456944f186624be48f983b507ba110c423860d148e2afc5888b4715c606b459b426989ce1e643c487a1178a13747888481101218f4448906f09660e4c81084e308860ebc42c92f9168e09a45b484f1167d09a697c8ae31bc2264c4cd8c5b1dbe2c446338bb304d113764488ef88903230c448879909023c0c26e879f106a04443ea8bfc8f3f337c0d09255086a119226ec99517e512063cc84dd185a1e24273943d112220f43d08f1119be06845e292550c7a1e7c3ba86010c1a138c8108f2f009a21d423295c11d76106c41a857f1042)))) (q (q (q (ReplayFast.packedGroup 6 0x5f224fc0190301116e2fb85f50d461a84787420996822b6c78680d91611039e3ba87870f1e47240c1809101ce031c104845b093d14d65ad867b1699127e15386e1075a350c810849f109627e462988910a6a0a1c7f7489196922fc45a74535a042280c4d889ff1a5e3bcc15384e31bae178429a9131021e14b40d7849d03be240c4b5449fa0420a9c5298a93162e2cf45a689e1093d14d681082a709c60484448884b13f2314c29a8b39167e397c59a4891ab5e2f2c24f4535a04227fc8988ef3024643ca269c723093d116e06383ad1f65082610480c686930eb47a942098e9639a452e41bb9616000c58f4133817e2b92063c78f0122082407387870eea031c1a4846b02661dd43c3809101ce1e3c10480c706921d2436781bb0c023ecca0d883d088a2ffc2288f550b4a134a099cb7316322d745818b3f0c920ccc1ca884b02662f721a4cb87162e2dc458095eb069108164488b34818f506c073841b0e92031c22d846b041202443c787870eea1b3c29a86010409116e3c886cf2706116a29ac0c708d6106c10480e709a513c6324800e840b081476644d38e921e3c3ba86cf143620f42288bff08b73d546918dd10699031e3a4846b0836082407380910f221e3c3c387750d9e506c06386011f66169441e84511eaa2ffa063d41b10621d242d590a50946021406382a720422f64ac18205840a13c21b8c749143620f422d845106e111ae3a48607095e2974a0d8599009a47021a4c333072a3f92104c2090e923a32186c2b306190826235886501ce02443c987910f1e1e1c3ba86cf0e921834300804d0a0a22348248a4d065e0e4c29a86a90cf208241f2843d10fa1f74b3183490922429427b801d09a50d261538901167a2cd45978ad926520d22480c5b7131e3bcc63989ff109a2c5c5508ae88d532234824887b10fe1f7421a801284134124869883520a233a42b485ab041220ca29ac88d23be1ebc9c190d320a111ae44682fe88932fa408d434993662132073c0e7111a1d2464442a994e23f6404240e78d9e0d241a28791249e49a43c780910f2647243c387751a1a0e8c83a837501ce1f9404283e107ba1d843ae841b05520a9c83a834524463a9c24385a50d4a40842b9857508922dcc7768b0315d62d3c12683991365112681082a70376520c5b88b3d169a2ba450695eb024633ba1a4c349074629521a4c6a9068e0d24042846b06621e3c04887870dc211245298b7f170e2a4c5958b71167a2d6c3da8589174a0a9c5068a0b14221c8c77988db12c226c430b86150d6a16e42db86c90152148483244498f221aa4198878f01221e1c3ba86cf0e924e941d18843054e212c4ff89f918a62404102923919be181429a80cb06f6083c4f58d3913f6112269cc67f15e927ee126812493d719fc56e49019de64e941d18cd516e62cfc2dc80cb299e0dec581820f049a04943cfc60d15d504967078919073209cc092838c8d531e3c04887930f221e1c3ba86cf24460e8c9d2920906ea0a9c06584f1109627fc779853519aa27aa29ac2a7109627e462989ff1c163bcc91c88090b72219c412879f0faa2d5c3da8e1689e32e1c5958b7116022ba4a98833b2bd642621c7cd2f2cdd081e5c38b2b169a2c047ff8ae8840b0a9c81084e3037648e494c84f08377520c1538d3881231e4c01884ed01d2024410281bb040d081604880e90d9e1cc476183a324ce14d404240918122168407486cf1d861aa404284a32735024610280e909da02448e441bb8d9e166c0dd8a7121b902461c78090840b408c01880e909da47243c987910eea08145c28b29285e3f9c5058c9112762cec0dd90cf01e61bfca59438f895e433a102c5a10d9e081428b9489099e527ca54899e840b1b3c7a386a913f503a6074838f0b361e4c9b48d6281d300c4276947f0f260e3c9b4859b12021e443c7923501d208148af40e98f2613b41c781bb26d2166c8e4808501d2448a1c7c78f09da1dd46be838f17062ca458a8b3b21e22b9a1c7c6cf0eea1e3c01884ed1afa2404398838f17fd37763298b9a97ff515c5ff8b2d167e2bac5818b19073603644fe4bff844252fc84a9539160a24ec06c89ff157b3bcc49b85bf157a3caa1c7c78f0062240428384ed0eea35f43008bff1bba09041c74ddd970e5134a98886d1c22547a1c7c38f165a32f459f8aeb163222d45a7438f871e194cab886851fdd0e3e42589ff1c1e37748188685163a2b6c2108397071d37764258a03136227e462989ff1fde42b49818ff097ff00c43c789010d9e1e4c27687311bba1dd46be82e5002647240b592190e521ecc3ad84d724b22ffc4ec863b0c7a19e45ec8869141a282c7798c91109656ba878c0d92c8935f648084ed1afa43be886803128fd377628a87d91bba3c5a6bec9010f1e35f48778f79170543be01890ef1ef22e12877c7750f1e13b498789f918a61e443c992350d9e3de45948fe7006219e4a7985a10d6230866108fd09afb3de458a490180621e3c3c384ed0eea24045bf8b8116fa2c9c5898207259e000c4fc874b0906314ca209238920324046be50e3aa62547a6bec0310f1e13b40848b3b17062e145948b6f162a1ed432994b8920300c43c784ed0f261dd49b4890117062e145948b6f162a1ed46be92cea1bb1aa404247a981fa3002188d13906221ea20b7c16f0109425684a8ad48377) (ReplayFast.packedGroup 6 0x21a408c8627112e42c4a1842899f8e03143e68b7b1d1606ac3d98b770e6e34445aa8c2d112e2c441448ae3088e27fc506886910d648943488427168e2c6c85892a5166d111e5bb8fc7112e1cdc697844721623a145a34447926e3bcc5bb8fc70e6e30b4588839706662cdc5b080d90c92162470e86e90b790a264248b771f8e1cdc5aa8c2d16220ccc44b80c50f9a2dec3d98a191d662cdc1538b61168e111c3718a0b244903165bb8fc7112e03141448fc71d462dda50cc60b19cd0a265bd8fc716ee0a24571884916ee3f1c8708b23168e2cdc07b82a71431235e74288d6851312cc58840c59f8e2ddc39b8775111620640628a5f0511031644580c50ac63f8a52fcfc716ee1cdc52f8c2d1621361e0bb8ba69a231e045b04ccf8d361a5c41a4cc1875e293252fc84919822b5c57d83eb066a333c5aa864314be1232667ccc106a200c41104cc191863f1a5c8c625164f38446a240f780620424259862701ee2c861108118963f10d49e74291844a0a42089cb1f0bea17c408a811314612c7e4168b910b492c76745881c96372d843c18f9895af2b5c5bb4b058d2a4aaa56bcad729765212577c89720dd2b5e57d839915c529be53781cb003129beaaa81cb02f9019668887bf00c9206e39a84de84db085437741f99cd6206c54e417f854607e2092ce711b3a21fa08cc1190e7a04945908c88824b049458d8b1f15ae2bbc58e94e528ba05fc08c870b154e29bc58292f901b20e5c6338985131e2eb469488f118e646848c889f7025e04b479581eb11a209b40304b21963e2bbca728b1d0512049458d817f0232224c4468b2b165a40ec59289930daa32446a4960a95df2c7c1448119147318042648ceb0a0e0132517c77503790a266608289024a1804a2e817f0c1a2b5c58d81190e6e30b45828b9b131e31cc4618cce85130494300945d02fe183456b8b1b02321cdc6168b0517363bcc4ff889704d22cac1448775261d211e734932a824b28e408c8b8d1a9604640928b1f108e0134379c7310c0e12bc27c84fd098e3b0a092c1251a962c9a092c119171a2c844238aef292e4be458f8ad7108e2c141cd8b2b0eee05fc08c8a2f154e29bc425848d13fe0fc41f98e61126e1bcc37683610d7e03340929203048236442938eef0f6634e639e8726963f443408c48478746299408c446b9fbe02120bfc46b163604644238b2704d212cc5958643163e00c469c85fd02fd34e64238b27198339d408c417f82321cdc3058b251a6a05fc7354c558c1622ba591c607205d211e4238b2b112618f481f8b24908f211c2358b1b0c862c7c2cd8aef0fe211ac58d863d0232181c5328d630b9e17341c983a316424b8c0658491160a4be4a4b8c551379211e2358b1b171a04620bfc4b5048205fa349c1fb046d11ae2d6863f1b6e54e207dc73d0b4203ea215c693198104662358b1b02122c7c31f8eed15ae34e43f881190e9211ac0848b23154e29bc7db839307460eb497c884715de01344c2824d182a2eb41c68d8717ba040c3008ceb085612d438b4fb788d62c6c7768ad71a7204643a48109163e2c8c5268fb3165a2c74810911d1f4d34e659394bb273211ac58d8ad702122c7c1348b2b0c92046469c8749163a2f6c6168b049e1f1d246844ec3895e598c2c18d090e1201ac841446b9d8604642358b249ddb506c08c4e798c1639e2761c3ad14aa04626e8c6d10109361e12694e5071904666c381190c0e37445958fdb1649361e08c8d4b1b0d380e5f6838c9b6f03e458f4d879646423459581191473224c51c46a78cfe18fc2c48fa7141a3bcc0f985b68233042458f8119165a361c5908b1b0d4e2b5a667d4971e551a9e31f867f164616243608a2f154e29bc6db8f8123120bdc91c88d104d2008459589ad13fe063466786a725f220426dbc67f0c7e16245068a0b142200844b08a25136223dc8be90871a2e058a6c3c1191b0e2c8a08cc109163e2c8c59086c11b6e2cac6e8860d0c022c7456b8b2b163637b4593874f185a4be408c4ded8cf61924562937a9ba322346718def05764baa6dbcb25200a2c144ce86a9163a19e46db8ad71b9318347db4db7acd22c6a6c3c3af297618348468c69165530ae3a18c2a9afb2e7c1bc45558c0231f4026873d099233aa03cc5890c2e18542aa816300f2140a69cc67f0cf62cb47818b1c999f19242c48351145e2a9c427884b0f022c949ba818f031216e44c2895522fa19e4667867f165928e64bd8b248b87170c11680ea83bf28e40ef4d178d16460a003cc5b000e219a66fc33901a60d82201d0f90dda1bac10a840292534b3c49494c899330c1c6c3826298df221443e4bff81d620ca5fdd58f28e92e562d68b9497e30e046f64827904e471a5f4ccb720a52f663608c6e974309a482c4a718d0a3262204c031081129760189194943709a44d149eb973e53a229fc7d70a7d189619d9168851b12cc14645a38b4618924f0c17317f5240e2d295489203166c68b45ed868e17b21abc357260d169e2d38ba0912336dc1a6459f8fae380a07ccdc9047903ae2ce80f8810b03ac042416d82da02120b9c17301090386070808481cb039404240e381c602120bcc179010902ee05d80848183030404240bd817a021207cc59f010902e605c8084814b0294042401b803603e20bec01b02f9060600d81808237006c08d40198032)) (q (ReplayFast.packedGroup 6 0x2d3c5678a57175a2a0469486c11c0617a40859001067a236279fc77716e626dc4fc92df11d212445ae94d70211380e60a8bad1a5214a470142eb96d22c0c5b986c115d60e641268f3f0c0e2d3c1d18acf152e352c638884317022dec5c387771ea6166c7ef82eb0cf20504a4083f91f622ed420442eb9fbe09341cc89b305d62134425811907ca18f4753834528ce20ec36d80b89ea72d3c5ae902113664dea79fcb4f020e0e8c5b98b3f0a0a042460d91c32042421462d89991d2a55dc1fc81189ddb4e4c5c34eb38b3a173c2e680ef17564df22e5c0f10b9538866b881189bbf1e448e493a51b874204a334d7187d623fa1d8c10907622dea64fce731631323e3f489c4953303942e741cd839a00621b7c3450dba0dbc04283788ad71db43b8856b0a31291e30681090c4e113c28390ee9453506c4824a19874e3d4a482ca5507460eb40268e7491af1d242578c8f029207c237ec8930746103c2308469038e47e40f3413591ae1bf465080c51532241437e80c5026a1ecc5bd87af111a1bcc08c8b2321d228624fec9fd243124163d981350dfa24145bc88d71bb631bc0ea8111011e3b749b686d91942097a356c6ad1d31286e6ed896918dd27f630393ed095e03ac0fd8d6c932b15b46ed4947810a0dd2482c6fd120a0ebc09a8a38920b04d40628a4d16f5235e0628b7a8dfb2dd406287b30dfa235c5bc8ddb18de3edc4828b75018a1bf43d988d716f231bc20d8135110a20fc01885b5075a3bb2482c0c516ea1bf446b813516f22214b2748d796ea031437e813519822b8c0628b750dfa00c45aa8feb026a1ecc3d7888d0de60464a508b1125f239cc1cb88ff13fe036469788d68de70e8c5264481930a34a454440c596ea04d42408843075e0312240c60d018b12045bc87bb0f7a241458886f3135a26ac4d48ef31922314c7c38479128e031442586571f023e62062c48116f252d43ba8f7b0189251e5bc8dc3132a189ca7346f389022de44828b1115c61eec3de86f3166e370c06c8d1706660e5c47f894707e60fc43be8f98928f3c344fe8db716a91bce4828b1115c612045bc8a47150e1ef4a5a81350f66251c57d804d07361bcc3d3948516c2086c54a898702320fcc1f889ed168e1a1484b863d1fd62c8c53284450c0e166ca15823b19e244ac12f8727105e3cfa379c6f32969251e5c694b4920b2b8c09a83a3108612045bc86010c0e2d1c59b8dc30b0e048c4d689ab1de632446f991b312761afc71041238d0a446c35b87f3024628a2240c23d16aa52d409a87b31126439c2da8c9f07260ebc5888afb15c60ccc4828b3709022d1c221850116c112062c4868f001e120431e9306920b04d44498865296a16d4588833321ce0ebc1c98c9f047a2d548589021168e40342c7841b10b2120209ac1350e7a52d2288cf1f04d504d67e38eb316f604d45888fe5128e2d1c4828fe2826b221411e8a1b074e372c09a8ddf195614446b84fe3847a2d547428fe29fcb2dec7598fc7168e1ecc637841b1b663f8e6e48ae29f8f3acc3d98b7b18de376c7dbc4331b393dc60998b5716922c4ca298e849ddb2c4457d8b55072a0ccc8064ec98b1e0e5c199928e9ae33c4492a82db1ae13b0e065834500651bf637e8b729d672dd43a494850e7a2de4a5a87b316f61cf45b5875515f61d245b0803116aa4dec4ff8e611c622c4455f8a47150e54343d786070c02183408c8b37168e2b8c19d8ec89d4757ac5b84e7787d62a8261ac73120550ec636a8f47186a0ec2659c7c50ed92f9684080c8907720ec6c586350c7215a441a483b82ee2f922e5c377046a32cc2e8837509522e7a1bbc3770b960dea002c0df000a20ea706cfa71c1a33ea73ac4af0e92181c27e84f90ac23b0a692cd250c4d32e62cd959927a2143c3c586610c721d8c0bc49cf869a457a2e5c82f139e2e7a20bc417082b3c4420a85ca882f170c65c8ca701e6105c2e986ff095235f265cce771cea32e46e8c6d31ba139de2e185d31ceb12c4ad145cb8cda3c4465382350b960de470ec82f173e12a438345cb9e2208d43368ca70b961c1cb218dd09a77435430181151a7617c2708c87b10fa10dc6ce4dcd844236de31381189a231b54a934ce783460f7a656c2d707bd2c6e3dc8dcc94d30c2ca894a3b849a3dc470b460f906629a430780bd277e49ba006c00d1475297e1ca839915a928665aa8b3715c62c4457d839b18c1102e231846708160cba4afd0db10fd114e4dc8c910dd6212c2488452800f192400344479b3a5954358883485132ddc1448d4b1f8d0a265bb828907462cdc062810916aa162432484471f8e225ca1e94bb1df22b8c5a38df323e10a265bb895f16f62c4459b80c502122d5432484471f8e225c1448b4717b652ec571495f96222ddc7e3874f16ee03140848b55166e111c7e38897287a291c3f8877512be1ecc40c8a87157e15d43248dd3135a26ac77991bb000d257e2c4864910d239445068ef311b60d5443346e38666086c18b89990b0a1fa2223cb77088e2dec7e388970d0a3be45a3444780622d547e38b77112e19ec5a38289acd6415c4af40f7866632b455040c59f8e2ddc1448897018a2b8c50c80f6818b21245bb8fc70e6e30b45888333018a283449b828918a22b5c57d8447166e39dc5b044479f8e352c5bb40c585123f1c06287cd16f61ecc5bb8737174a) (ReplayFast.packedGroup 6 0x408445889791cbd097623685b50746316412e88430c1a183c08480b51fd2138c3fad0211aea01e46f089931a5e316c5068b952472229c761460f8746210c3068c5904ba11b42da80790636183c5068a0b1de634bc64888f10f6630143fa9447289a1ddc42586852ae11fd65068d2f180a1b541d180791316189c1c7811910662b042c28729040e12d484985df0eee1fd24c5c2a709c628346978079180a25e4065946707ca0fe4728820692f30a9c2718a0b1922283477985b9167a2cc49bd8b3291e30c6c36a83a31086183462c85b50e4a1c9c25a8ac100660e3c06584e320420a9c2ef85b9165d183e18d86d50746210c3068c5911e21ecc3938ac10c1d23c64bc80792042189c5d2811884bb01e4062846d0b6a23c4313811904ba5134b0d931084bb01e4062897904ba282a4bcc86900f123c603c846d290a031481082a71c9a2de2253d021290a02d46ba82a71ad22d9c5bf8b5b0d4e2dc2236c07906e2506c23683a31f66129c478902109c64944ac948f188da0e8c7d984a709c61d2493381e906e201e406286cd19160a9c8108c0910d212d426b8a0d141626fc6978c910bbe212c5a644a78e9211b41d192671f6607a41b88079018a04243668c8b1812135c4df84a68feb53d4210942488db37341b8941b08da01e23f5c67f16ad13c60998b3916ae13c45a443718aaa37341b885558d9e1d241d192670aaa031c3818701046a12b42519009274a370c03645558e920e8c933831b1916302426184d71bbe343a1b8c799221a1b3c0f487491472088408c855520ce47248528c090946135c2d4816d107a322c7e983708f331d24390c0c70aa916ce6938a1c8aab1b3c2aa45658d9e02442d9838e8aab1c0c3808a09095a128c2b5446d818a2ecc506872110d1113e6eb84910d6a29d474c426f942226c45068d2f1de6375c65b922d021e2f348df904283d3113c13781e90e9201e44498d3710b20ffc9838d2d19a21e94653841b0c7a0684062902110e60bf45068a11075e3bcc70789b10d6a15d42368b07165e36cc56c446d809a500424887eb168d113e0f48b2084df37340f4c7490b6904b63678f690f1e53443809227095a128c04787ef0ad501e603c874916f604b44498d2c825b01e43a4812d16f61b3c0f48703041e1c0425184ad14522c0c5c38cbd04de2c64504844f15d60e6c5e881190c4e15aa227cb7b14521d243678701094612b4523856a84df01e45bd86cf0e9207a438084a30e062e7c116826f071f0784419426f80f204b45bd8a29167e1b3c3a481e90e02128c2568703046a01b41169081173e2e1c65e849119aa16dc77989ff109e0f94a3341e980f204b45bd8a290eea031c3c78091221a2e1c66a804d215215944ff8b4f20420e3a096c079025a2a9458c412d84d22e1c58182bb29764e64303839515d62d3c59f8cbd066603645ed90e520420fac6db4079825a2dec77681e9163204b430382bb170201e45b98b0316d2086c3bb8cc717c228049679442825b2c0c0f48b19072a2c0c5b481e9163201e40968b8704d22e040848cd5167e2dcc360821b1c2a0ccc12690bf1ae6245413789c50fea385a096c10916ba2dcc10d8343170204b4a5d839321550d0e1a1937a825b2a5c52b8acf16e62cfc0848c1b19aa2d74360821b297616bc57586010736363406c91bb13122d3c81083391a5626144c5898f1de6126424b818d097230546948be1195e23c409682c886fb0d3441940798e7a01e487084c90c02225c886908a80f31cf45818b6903d22c6410d8a57152e2d3c1be94bb1b923eec5c08b87167e141465e8777109627fc4fc8e611de6255475b86ed2a5a2f346e382211d9a38a4361862711462d7481088f712f201e21becb4f16062da40f48b1904362bac1cd837d04d2352c5c38b3f0a0a0ccc6c6437d960607a458c8aeb07362da410d8b7b06fa4e4c07c90aa86fb2dec5c08b0303d22c641cd8b69170e2a5408c837d14ca2c8c22284511eaa03ac5bd86d50e7a2ee41d8c83309860d321becb3f0c4e084e6f68b5c83d32da45818acf14ae2a5c109873d089e2bac18d837d169e41a41d18c2d170e29945c08b7b0eee2cfc65e86d5109627fc5008ef31d52371c8db80cb01ae033c01981e91582453c39387b3188d0df622784b30aa90c6e8608b9e84270df410942eb8a7a13d2109c21316062da4175860118e24e6418d804d17022e1c3bb8b7b07462dcc360846d07621e6422989c48f3316847ef86c10e2a4b2425a87b30bea36944f5446d970e1ddc3608b5d0afa4dec38d92ed13fe12442c28cd51c1617347de87150cea12d429e8fd484272da4175860118e24e645c08b870eee2dec1d18b730d820df410989c51922114c425810918350df65b9824d16050d0e65489fe84270cc42eb8b690d822c0c38a92c9096a156c10985a11e8e197c2fa86dd13d5084e5c386c114ae2a5c5ae857d26f61c6c4ff846d1cc212ec663896f04264ac218dd399170218046388b870eee0e8c42185d716e61b0452b8a97049a4ff418d8f3f167e335460d90a9182a236438d89ff0e2a4b2424b8e610ab6331c25d820f042625bc7d8889f06860462175cb73160609345b48b730d820baca5d8b7b200a2e1c5c08f3f182a1c5496487b90d822e1ca5d8b810eee1e646948b4f159e295c701837d17d91e665a78eab11b22cfc4f487989c07))) (q (q (ReplayFast.packedGroup 6 0xc464883eb109e406c052c0a503f23244967820d0dee4e5c14d8777202a2d422bec2cd12161a0a052c20d014a32441f5857c8def295c106c0a519c20fac0188079041a30dc59f803115421e7a106c03103f202945b48c91041a55445c0420d976201e20fcc0a519c2083437b803114962dec01881090c162bac1f580e70d9e47f410781f894971bdc01880a5041a455403c874b19c221243668cbd0c162bac1cb8c1d041e2dec04887028def324473986f7041a21246fa82a692d347ac35488eb9dba25a237bc64322a915f6424857c853740545ab420d99c20fac19a80a5069201e476a839306be032c60e820f1886223441e8c3b006228644a88c9110924b3c42782cd0c7a14c415388eb115617542e788f90dee20c40758c99041a0a6c1de83c3036e02a4626816482670d4452f913e814b04cc0528bb100050a861cb8e7c826728644a88ce119220fac967884f0a620a84aa8895b0266292c6268659119222ac49388f91e4210841cb94c9183a463c897873780ee0592150c737014a28a464883eb10ca213c32c8c4d143225445af8a3f16c657a423c912d11e6247c1f583b52a9e3c842108a0d22825324707930d04a2094c1504737814a0d4439b84211b2e000c7dd848319622c9c5a1473787d63244967877519c21cc43668703041e264439b839702651cde05283eb19c21b3464892cf0eea1cc4381820f13220cd41b18025109e196429885ad1432254423c912d1156247c47082f1872e00120fcc3971321029664882f114ae04244328c9107d621241da92cf0eea0294aa88d5f16721b543e288970e6e07e43b640a599220fac427863d259e1dd47c386571466042450c8ce1066a0d441da8b330e621b34381820f13220d8c1c9929f112e2ce4a5884790ec652fc455822711c2029406fc39701bd295e6488a5694bb39dc56e4a5790920a9c7394a458daa32ca50cca1915562b1c6708a4514ae3074107807300e201bc029804f00a2230c54f821b156e401c7cc4a45958628645558ac719c232441f592cf0eea1ddc55f8ab70d9e297460e820f23fa291252ec395072e2a7c9598a9a94af295c56780031df6182c1cb8a9a94af39944618a9b07362a7a522cc4d1565286664882f08d071b948bc44bd806229ea239c4730c2a3a64291847b0aa6127484f84bc845700c41158079094f0eb43038f36845700c42538b8100f208ac5b4863d14ae2a5c59f81090c4e1c2c5968c370676286457580f9170e1ddc42589ff0c023bcc6978b4f0a0a46dc6e3966f020e3aac24b80cf0d06178c87c91ca943300c403c860d186d24169b48a8d23521bd460548b1894222bc2e847a59b524682253c03105b908c67ec8084845700c45eb803104561e94253810916f64da4048823123f908ae36680310456129c5fb8078894f00c45c2440989922ee2115c03104562e1416ec8c300f108ae01884a7045624145c2422b80622c6419984a715d61b3416e863d167e03644588bc50cd208ac653841101f2590c6d18b7b1036102476648b180622e1c5c286271c411e9601887a48df30d341f044a7806244345c242dd85ba00c445842dd80620b743d2863d0df247f41188bc526d22e1c5c28031167e47f41188227041e2c640848bc90c4e124408c8f0107d6129c4ff8ef3126e46dc69f900315d51be60188bd685bb0e4c01882dd0df208cc3d2c07917091be69fc837b24aa47f216ec031170a01e450c85c702121b3443c828d16f508ae018866304561b340848b8484571be45e287a5045600c48fe8a4520f60b74766840916f5291e0f09499208218e2510c5770cfa1ad24f5c831253616924f3c3e9189d26fe36d8517220229724c5c5a5241d25e6558823685d703ac2fd93f111ca17447de804d010a01b426082ea91e3324495248b181222dea411c9d9022218ca26fc73309bd1fd6367809123f9156625d85530ab218523f5d07310b51f5645588c511f2228c2378a208afb15f44278b868f4307840d381a31d8e145c06444db81ca1742253cc9f16590dae00e86dd0ad505be113823100da05bc88240c5818a136a12ec82315be378c5a140ab874611b403c825d0e7a04243fa80b5054e129c1b5872d01561e845458a4b15862bf45b1813316ae2db41e085890d8256d46f989ab138a282c68b81dd2b2a4b445de47a182120d443ea8ab716a22d7c57b8a7f147e1e843da8e5110d20f945068a0b141e519c7798e0b1922258475480cb218a084430b8615188e16f4244846f02b91f5608483810eee1f545a98a4315762a0c10cc84b140a27e44aa86170eee212c4fc8c5313fe3bcc434886d05ee1eec0db8b9912ee086429184970a05086638d85bd015243e2055ca5316022d9c5bf8b5b16e23a8c26985890d8228345058a0f1cc23bcc70588db03e625847548a8513ce43142de86170c2a364c10c84750aa602ac980472d8e5a1fac33f872307022d4a1b5c60100f220bc4188347068a2e7c7a58119098219e47f385f506d6283450580fd03a6383c64886ab22b224ec6748ad68feb103c44990050c1f3e2413544a784ba1cf408484e308da01e405a84a70fea11b412e873d00f20424099860f019602d408482a700f2129c81084e3074622c4a338fcd06f620bc198834505be395491c836b0ee2282c90284ff12c218545a848b187ca0fe491c836b14163244731460f9aea) (ReplayFast.packedGroup 6 0x1c40288073009e014c0018e8f04ea2b2c1348ac30f6a455c95f89dc84eb000c2218275155e2b0c037807100a201cc02780531d1e0bd4559828302120e045148ab685eb026404b809b0c8619ec4fa86b90eea1ddc4d58abf156e1b3c3a48f0f1a922aaa13ac555123209d42218ac300de01c40288073009e014c0018e8f05ea2b3c1c08fb3156d09d6037807100a201cc027805300063a3c04c8095072609d217ac8650506110c561857d135626bc6488ea926f62adc2aa891908863ecc3a4839305ea14ca2bec8650506190cad6455588862b0c037807100a201cc027805300063a3c04c809b13ba1ffc09a87b5133a2b3a299cac30132026c40087ff0eea43ec09a444388862a8c037807100a201cc027805300063a3c04a809729764e6454d8395155e041c12687a48887000c1d1809701361d3ca5d93990b5e1bcc54d8aaf0c0e2b3c342810909c63a1a17ac20f05e9000e039807100de014c027805100063e621e1c4a10b9909c63998b2313fa20147bd423f8d9a04ea001c4431596099c1e18003158e026404d83a30de612cc4218ac3047626bc75488010eee155455b423b959e40b43428601155d000e2218acb013201cc038806f00a6013c04d805104762b0c0018f2d0eee2004551800313ba24641ca9134800708fc11d8ac30006110c56583c30daa026404d82710e061ecc3ba809115661ff49de89da84e3000c1e186d50e0602444f98772847f0f0c36a82671b7208fc1a08726847f000c1e186d51f4508ee11d83c30daa099c7358db9068108ee3e28aa308862b2c1e186d500e601c40378053009e01441b88f2d04e208ec299823f048239aa299c91714322a9c1fe8bbe84e30144029806f00e201cc02783c306e23cb42218acb1a6a39ac601848504820d3411f8aa70166245a11dc05100a601bc0388073009e0f0c1b88f2d0f8a2a8c2218acb0daa08ec120823f122e286455383e118061db47c6817113e508fe10d8099012a09c211dc3c31cd5000e55186d504ce01cc038806f00a6013c0288a0900063cb411d823f127a07fc0fd82df0a6632cc561453388862b2c1e186d50132026c3bb8ac70e4e3c5c3d987db0ff6004c4ed80a509e62a9a1b8c7871489000e1338a0915460f0c0018371147a2b0a1b8caa304ce2824001844315960f0c36a809901362b1c8528c35214607fc3ba87271e2e1ecc3ed80130ffa276c64880a5109a2a9c1f284f280071bfc5228ac70daa099c299803105de2edc001859b06e1000e1be80028a671b543b687710fb2489a001c003154d110e1e18443156e34b44498ac68a633da4aad812c88870f0c56390e7272603e42da8393075e2aac5598aa315360ccc22144df8daa1f143c4876b103214cc211cc6d13bd0f0e39e8ac6877f12842e842e985d20c52178cb5b1eea2d32177c07917090b7636788bc85872e7c21f428d8daa4742109ca1f0d6d08361cf8d1e83ef4e0c1f041ed8d9e024426f8d0883234da441140df8eaa336a03cc19101be336c03c41918eaa01e206fc60700f22f1c65e8b870c1a2bac3008505167e037c5b481911632377477989ff05ba36ac5c0419185ba01e41d68bc7197a2e1c5758505169e1d5459f8b8116f61ddc42589ff1cc23bcc69785b70b72124406585ed032207b414682e52cde3f4481081e1137e540a0f6cb4f167e042410941918daa4fe487b8b7281bf01e45e38b8701be2c645bd86cf17ed059628b834c81bf212430386010c1a2cfc65e8505169e2bac45a862b165a26143138d29204259ba059c0a503f22e14002c1f7000a009c50c895119220fac967884f059a14c432c8421299207b47588c91259e0fac4278531000a0b340138a19118a029454783350afa08344cc800519224b3c16683eb109e14c450c80271192249c45588f912a20cd462780b302ca01dc0db8ac0815b55542fc400599c20cd41f58363004a07dc50c8c91259e213c2988191000a1b844e68c91014a0cd44a8916303f210845c2400599c20cd41f583631922213c0c88025132200142d880ad01be32441f5884f259e14c40fc8a1912a20cd446e88e111e622ac4ad82c322c62da41e184250c260592002cce1066a0fac1b18c91109e06449678531004a029450c8999000a03345478b6524064aba002c33519c20fac1b180a516ca32441f5884f03224b3c29880251432254419a895b126222ac46488f911c2249c0028c4f0c92108a0fbc0a519220fac42781f70c22406a0fbc3b506a2324405281f9259e1dd43bb83eb109e07dc2d6853108f228644a88ce1066a293c5ac8b7716ca51fc367881b0e06083c4c88363032222ac46488e1124e0bc20fbcc911432029452781f916761a7448f88f3254a2e1455d83eb109e4b3c4a88ce1066a3dac17783630b62034c211899903ee0efa177c02719224b3c3bb83eb109e14c423c8a1912a20cd445588c90afa23e448689271332087c17780b303da4042211cc91254a0fac42792cf12a20cd42d880d3133205940db873683ef108c21281f70d0d1cdea648d1d0e6e07da55dcc9107d6029442786111d2d083664883eb109e193c96785311432254419a820d15752b0689794c885df0fac19a83bf2a960bbc8974abb8afa2662542c4612816067a53ac6c11685292e5478a4f1739242e367951a8f3f1d1c939429b8ad2489c383420d8c26412c0f6954a83f3)) (q (ReplayFast.packedGroup 6 0xc45648bb806a000c463407d806a000c03e48ab800622aa45bc0031191016600180589137000c462482380062eea402c0031b211ff601a90428ff700d444d47f387322be457b838115f91e961d182208e6f0fe4279471f956214dc1b5470f839e4142343c33b1651196e5c28b2916de2d943608f388c8f2df45b78b6515fe2e143da824d08424cfa307c031081e2224307462b8e821b546104613873e155226dcb9f09b5149e0f1811502a100ee44790570075141e53785f489bf180c2f843bf881e0bf41df895289b7038c1ba42fb85f637ea25ec40f1bee29e49a8407f806a0bdc0c6807e878b182408943bd877a0f140c491408227044c6ea4219800600d432485890eee086203acb9f1062182403a43bf88d20b6c17e4113973e20c403ac0f1077d00d601a8a8e8077581441a40398e3e1ca201bc7410992180c0894035806a34a426d803714ed00d64c2803515061cf401c80310de6223453d8a6b164629cc8dd90e914c500e601a8a830e7a2a5c01c8a6b0746322453284bd14e500e626d8a77152e1a1401a8a830e7a00ec01c8a731d32266c76f80750c26439a03ac00314e6261426d8a770b0e54b454b8685135227e403a8a1500762a4c32991b5254e377488d884f0d6e149c7b344bd89b629dc342803b1d3234bc50689a9112e224c5458a930ca64a9c6dd87f3223500e626d8a77152e1a1401a8a830e7a00e401d8fbb1eba298a01bc037007617945288685097a2a5a26dc0351506438426f87f1006a2a0c245c73d221a28e201ac4db14ee2a3c28380350d82334453f4035ab1e272c45b862b006a122c01a958f13963b7c547850709b629dc3098f58806b136c53b8a8f0a0e1c34535958f1396299c28384db14ee2a3c7198a631dbe22dc01c8035006e0e6432d462b93963b7c45b8a8f0a0e00e401a80370c5629ac6e58a670c8e196e139820f071a0cec7d881188c8f141c26d8a77151e38cc5318dcb0732299a315c9cb1dbe2a3c2838d9b07260e5479d8a668c270e4c6cd45ed87f20d145fa948d1b3916d61cf85550e8e08cc9d2879b1f2914962fd91428a0f2a3c26f85b5152e141c53f83810a4916d62838a7f007200ec0188885111629ec5498a8b26f627fc7058cfc8a0f141c38580390076225c54587b50e2e272450788690cfe29ec51481088a4b224c5494507911a2a5a26fc8971515136e26f8a7b0b1e1c2c01c803700762a3c26d8a930cf6179c4c9899712c2272467e87150e2e29fc35f87b3150e039c28342cf8006190c474884f0c2a185c167852503122732283c76b0c864f6226dca8f0a0e136c543450784d22a2c26f8a7b0b1e175c01b803b110a2a5c81088bb1f4d136e26f8a7b0b1e136c01c8037007634b453f86c123851206240932a89bf2a3c385810900622a5c26d868509be266c6978edf141a2a1c72f8a8b1cf2298c67c841b00622a5c01c803700763d749868a6b1972046226fc031152e1a1401b803b0bc9136e54784db0e9e2a2a26dc03b0072136c53f8cfd1392283c360906d0b1e29ec0188e49152d136e3a48a8e891729fc01a8f1d14cd121e41684818da61b4426d42838006177c69589930c8e26e462d8ce1209908ee31f8b2e82630ad4156817302d21434036409b8f1209a444a8c23162a217463688950f1209a42c0813116ca026c57f8753247504c6367932c8137086c04d8269112a25ec59d87f11ad6025c2c483ff16520cd41f288d912660e541ae40a58ea649ca04dc89504d21b045b78b770e72137a04ccbcd0216120204bcb5704d22d6204ac1e326163002038c2a709c601c4ad782870666481412e4073a6f60972038c119174a28345058e0f014a438a037ce891699014e4be850280a3115414b829904b24d8a027c70f1db21db2024c725132a286a016c65b206d008e00180231f820122001cac7005a025c559810905060254557806f00e20144039804f00a63a3c0018a9f013240b44d48c531b761ed45d88ac2812f04c404a8aaf012e026c2f6413195362b1c0018f79153d02560018a9f18ba2b1a016c5b510ca000c54f8ac70e7e141c557802d1546315c1d3823b013218ac4d4841b18a621a455f87b308421b5455387251d4e0d141fc8d13090e02f41ba402d8a0e2abc2da886500062a7c5638095012e0eb4309848b005a2a6c11d8107072e04c44d646138a0e2abc3098acb0b6a2b1c55586871566189c55380a514163512343c507155e161c1998613159616d40018a9f158e1cfc04b809b0c921a3c97a8cef135a1ecc69788db1eea1afc49f4507958e180456380030a0e2a7a309c003153e2b1c39f861321cd18ae04b809b013233b467c461380062a7c1d68ac68bdb02642c78e868b6b2b3c563800319422a7a2d8c5a50b5f132469d457d882a174c25884a9237a35f217ac32d05e915563a6823306e620bc299cd53173d0bd61d5931e84eb05b403640998cf61a141414003958e09d456582f5159e2214018828304d22b0c04c80970136000c3d9813518de376c33c8533155618fc4fa877510ba33fc0358bf90ede0f24999453384ea2b2c17a8acf000609a47ed8134800709d456582f5159e2214141806f00e20144039804f00a6000c74782691586455c4ee89e31c1626c42998e191e5914ce04d82ff19a22aac97a8aae85eb09d4565826904ce219417a8ab7088728a423642f580de) (q (ReplayFast.packedGroup 6 0x25e76288eb23d5004604b8c9d05fe41c4668874915ba2d043798b0b02663e6c1998b3116b60a9c0088bdb07d619e45fa8118812f2c6c5ab80970e8630b41ab8b0a963732743f882ff08d9200e265951c86af0bfc8388cd116620a9c56e8b4120422f6a006cb5916aa4c1c69b854506ae10b4217883508361dd40fe8b0b07fe00349c98f8516a221bc0cd8af51dea200c12f8b530daa1f6469c46998d320d3250ac345242d2656047808b0221217e5bb888910be18f442e877512f630e47c28b650306265458a8b1b142a10c48d3875d10f928565b786c100622d6459d8589155e26dc4c28bcd14292c6e444892f9d8a47ac218892f0ad215b429f499580622d64444897b1676162442f8f85033606940c18c3916ca18f442e8775190241244ca8b6f0daa3ddc3eb90451d8a4eac52485ab1fbd26563438b3b0d822abc86389b7130a125c24c8c11041e0dec1d0839f15ce2bfc2dc80cf13290e164148c151a520e1258cd265096210fa581c39917b92bae4b0899295af31b4a164acfa20639b462087390f9e32ea565c3ad1a85172e02c896a8ac312bc27c84fd0ac243d48e0932a87530ea407286d117910ea630583a90b952b2633c8e9d288125de4bb85028dfb224c83586fc93c312bc52a8d630e9247042ea8e6913c11aae6de86aa91af03d41348e7511ae0132563c1b70c2d2476350965490e301ac43846fd8dfa247416d8f1095871b5455f45cb81e2172c9dc80ea957f1f643b94abb912642c255bc85517822eaa516ca2d16911e163c28b50951b041c6bb8e84948f17542e88f112c8603aa46bc8d71ce927c636b910092ef25dc46349e182920132145c4af0a8a14f4145912493b303cc6e8964100d9206e416938d01d51e8636794d10e0d1b8e622885d0cd631b2276c1d31af512fe30485d4889305e452342d18f6643ac15cc13516ed0a067349122845f0894106420b905e130c7fb41c58416007427681770b3610bc6c387a10572360c140863d0cc60b440ec81e3038a08bc2fc860717061d8c50189b115561ada168c42f1b0e05dc15c8d830cc2279488282d10f4202342cd863b1bfa0fec105801d0116396441781d708be050c11785fb0891050e0a181390ba10ae63d0842f1b0e082c00e81770b36072425f89d9148e142c2e985cd05724e0c4f2806705a247bc45744bf841600743d081c9085e05dc0458e59105e361c276859b0cc64da43328661057e0fec4f282d11d76117c37184bf2426397445846e390722dda25fc1c908be00c40e9808b0dc62ddc41b8897097d1b8e1c9859b0dc60ebc45846e3a87a00c42cd88990fe222c46008b8516ca2dbc58a86e315fd1e86217820b02ee166c28b89d926764da415689e48ec70a24425420b82ee082c1a69105085e46a2105c20b069a166c0ea81d3151a1d8c4ec420b8b360d3404689f103aa05dc1f1820b13c113b62cd842f09da2b023b1c17707ba46a42878e5b0f4201b2276c81b09da2edc3b182ad26d1206e25486d1003a2aec2178177011639641a2881b0572441240dcda310362ada15cc01d0116166c9b482b913b236f42859382957705dc045859b1b3e2aec9b4910513b2075455f85d31582142c28b806d0572068c6de4ac19b3e16a44f04abf8b3612a42d49402957705dc2cd8abb09520d342d494db23512aee2cd8d9f02ee10bc8d4882f068a368c3a58ab7863a1c1c1708cac956b07840bc863895671ff44364aaf8d0e2362555cb4b29e619ec0188b588c8b187430c89af0c8a226a553c913118921de43b8afe9077166c41d4aa3845a467254fc33306762c5c6408b2a870b0e142f14a9b9362113a473c2ab00d911d604c858f11ce0ccc7ee807f0086328c36486c10ffa228c78982f7118901fe2c792891332236c21489931356282c742807e80a7258464882a71096213c30b86150efe1df40c484750aa601640294a979caa1db2549cc9112c24a82452c8a511f12a3e584858f161529ee134884916da1b0453d4a8b9a5e378a006d0290e960032543cf45166929d653a8b44950708645af4489934227fc50686170c2a3f9c2444a7f913a201253dcb6304d22d9a53bc8bd1009292e57c838115ed0a0e0838014806b00d414140038006292a4e6c003139929ce001904e8fab00d400187d484df00d41374007806a000c00346e3806a1b8a537c03500062c6a201c003006a100a18bc035062d010e01a80428877000c21d4a6b8006379a533c035212d00be0018035005d298e01a8003187d1d4600180350ea1291601a8003229d122600184889473000c83f469d80061a720d6c0030359287e01a8db09437000c5fd4a19806a4192450c0031141008601a8020858f000c01a82c68d5f00d400186ae942b000c01a948687eb000c1fa4a07800600d46d649fd800600d4a04415d806a000c0ae49f5806a480a4f1c03500063a4a4efc00317e12776001937493ab000c9b949bf806a000c4ea49af806a412a4cac0350006416a4c8c0350006405a164c003006a0b224a9c0351591209e01a8826927f00d40018a06927b00d487f4933806a2ad2498c03521f1238601a90de91bb00d4001912691a300d474148cd806a404a464c03522a522a601a88a8801700d400548a5806a229244fc035113d228e01a88a2913b00d444e48c7806a000c5cc48c5806a000c46848bd800600d446648ad806a) (ReplayFast.packedGroup 6 0xb9457481410c02181c29a816f169905060a08e8c85cb0504660416f854e05bc59e42d1913e430a112c0310daa1f5c3938725098e130c7f6819586020d020b7c14117b61bcc58b414196f21d54580873d16e209340188011111a267429a8b4d02823b54a868c3d075e2c5c5468ae8828300c4008858f0eaa1cf45b8874916ce1b043a786070c1a0a9c59e8ae917b6378c58b899308162a7c4cc40e9868e4a6a048c647000b19e4354902100f200142cd814101221fd436784051716534441981190a1e2e7c0b78220800b19e435490210212189c08c80050966426a002c6790d524084313811902121b5403c819520620014505822501d21cc4381846d05ca1fbc1688ba4844b19e435480792042189c08c8195206200145058a2d02121b5442494471076554439f89f9129e2e9411287b30dfa1c9a112c6790d524084084873f00f2189c08c800514160fac36a8ba50e1e1ecc3174195945a19e435490210c4e046403c8849032a2e7c2b294470eee08941f293a5109a143c4fc894f105a3f1431b482d8cf21aa48108849032a2e7c2b28079044a4e941f281090daa189c08c863d29962f520cac1090daa189c4168c75252a024439892bb0e010506a2381950232219481088490cf2166c0a086d51066352c516877710a62e7c28b92950c7a19842108f9f14f9214ea23819502822e3441dd0630231050608c8865204219e4a22814107025104616909a832b219481086790c4e52042cd82ad032a51141c08d4b2881065636a837d0a2e2afc4cf8194871f0e8c5364225909219e43238109006212cc31383a30daa20b45cf8373071e0894055482d90a64a5240fc0d301b629fa406c4cb15e51c3e43290210cf2479a37ec97f103e2a741684647968e132e342867b00f200c400844058c4e166c4488d22855721fc43d87d31ce1027639e809c82cb0e847ce41538c8e2ca20a8c40f12f60d140a881531bd23c441568c0d080a11144f78d5a82a70d144bd878f17561e5480780f3087e11144c68e551e9d05462cd86631bee05c48dc8165107504de4bd85990bfe2adc7ed81531bd20ffc788866b0cc60aac1568137069a039471183db089611140a841378bfe166425084c10db6132c0f894110d5604dc27a41538bfe054c9c98b288997132c7994153876a1bf438783ab00960e9c5d5882d0556203436d80e51c46054a416cdf7231a31b2406c66b0556504440681f102a61284711480d81ca130490d470f9fb608821d3c0ef074d1bf6331890128de37dc2878c6c8c1f39b4264869b1461127e207808910c10dae25784871d410aae3358f110cc60aac1b543bf905a173a1d3c3ab1019099613281670f961db20e5cb4d16862d246ba937b1c5d05560e181cb02a907e6005896a83934064061811103920552008c1bb093e2d6c44281f9074e00441df8b0b16aa3f6c81f899d0d522cc431e8b410cf22f6c6e48adc8a23144442e43bf99561bf41df860e893f07e45ab81bb00222d44424877716aa26743548b410cf21c3c59882a7093e2c2ca86884b13fe18345458adc893f06ec424870f054e2cc45aa899d1682127c08c88b521762b7224fcb55037607e45ab83a715ea00445a883b5093d1c3e5aa81bb111a07e45ab83a715ea00445a8906b15ba270c585839b152a046424fc7af0fae24fc5a9440b8bda0e8c446849f011610d40e1840a893f51b424f8181173e00ca2f6c3a3111a32045fa85ed0e1e1eba0fcca4d161609a45ad81bb111652ec56e8a5716822d5471687c7023221f40fc841b2c95295e0dd899d16a929360dd855b8e9e1bca1d8c21b18c50c463de831086bb086c199839506ba389c6708783062d06ee0dd8b57001a352c59841bb80f20e9c52681bb00f200445a8855b16b60e045a983a7001a2cc45918a650e7a11142288b550daa3d545dc80eb0761293603c801116a2156c5ad838116a6003459883a314c9200e3dd88c68ab70034598939316a900362ad85ad074e00345aa83bf84d2224c1d1840f077e49340d0826a801b01e42ad83a70376224c006455b80f200445a885ad074e2bd45ad82a710062d04271902114ae2d5c526877716164a9c6b98e4d17b6156c0218be894af200c5a090210b5a0a9c97d8b0b17b652ec56e4a4d8b5a0e9c055480380f22d6c0088b5127322d5c1c0848b16a513e67798d2f15350e9e27c83a70c7a434227cc4f9054e0e9e1d38b3109f30eb46fa8f36874f0e9c7bc8adc874f13e458583a71f6a2d6a1d3c4f916160e9c3aa8a4d09f22c2c63e8601168200445a8902110062d4c2598b570eee2b14425480380f200445a8838111862d5a3a5d33d10d513e63aa84f916b60eb487344f989f2319c62e8b4089f33bcc4ff88c300222d446d58b5680231b84008888d1126225c03c8b5b16ae13e459882a70e96200c1d68f4d1616506c6418add16824084633826f10d2316c4d581229007004427c8897111a11b23d6c48510051d2e3a583a31f66004444984f9054e2d6c4468079112e408405587490c2608cc1f293a51ca23eac09a474b8232004444984f916b6223403c8b0b14ae282c3a58d4516811d2e3a58b0b02321eb4008888d037601e23d6c01111262d6c27c82a71ce627fc49b8b312b5629723a5c011111a01e43a581ba89f3004444b8a2886af368c38084fd06ae35e43d643578e0213f427c8791208d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac36a883b0c4e03ec26384c300e621a445387b30e4e3fb4159825e80e716b403c8071001a0344055883b0c4e0044048873d0ca6282c0398c910c1a02fc9bd840b168503ee36a8bb90e4a1ca41a582030f661f64857886309e50346038873d001a01e42d68653096652ec11081190c4e034469a8f2f0ec5034625a84c7098603443ba82891da239ac3e2825f0daa080c7f640d1a54e0822038c73d001a01e42d6865308da1b3415d84b327320244b2681190c4e138c94c88690f661c9439384d7214500360688c5d00f216b40068627002219fc112835103761d541d68071018a1b543158f79107e210c217807310d2229c3d98725098613941a6817300a20f72062c5ad10920312068cc5d00f216b40068627002219fc2c4822503761d54424865300e20344199800f08ea010c6d78b5f0c1a037c90289ab089d01c662e80790b5a003431380110cfe08941a881bb0eaa2124329832d112e52ec88a87b310d228345058ef31a5e01c2006c225037601e42d681190dee282c14183870cfe00340848c510daa03ea1c3c6011df60bc603c848b24710a0e11280790b5a1bdc50580911fcd08960dd85ad00f23de411281090c4e314436a811901f60244461865305e2161c1418ff115be0cec1a0d20514150bc65a48b431fce1ddc9c44283a5823f9a112cf7903761d5403c88490b5a004433f88c3075a3164039886d08360a0c11283d115aa2c246f68b0c850701e433f8fe7023108965d383f9068a5874a3340738b5a28345058d2f192201cc60241bb91863c9c3aa80790b5a194c15d83ad0c020244112810909c606ec141929903e63d3491c42838ca61afc367959324da2c420ddc5ad02121b8403c865309e206ec367959304de2d1a112c5ad10921b3410383d1037607ca103c55518be12b49d241f395aa2c246a489931bc506ee37086530376036406d8adb04de35246dd8f8105ee26ac3dd88d10d6d06ee32981bb15b6161c0218dc683770ccc3298bdb072e2af451b88ff135a28340c683f102830bdc533406f80621e6202fcca1044900d633f8e811fcd00ce0a08035006601bc2598b17167a017c5b38b8714a652ec44b8ae921c22d34a7e944d03e62c040d6cfff035901be01a874f00de30b458b406f80662cf40378b4d0212050439182a70376162402f8b6716e21b0401a8b8706a207cc58091491312125ca5d8b3d14a62ba47f980d9102226146958c151a5212e4082875083e7230c01a406f80de00cc0848141054e2cf40dd858900be2d9c5b886c1006a07cc408925e83e70ccc037c601006a3b9458b403580662cf402f8b6702822e1c5bf803509162dc408484d30e5a01bc0dd82a7141a02ac8a48e6103e6312a037c0350c0231f458b8333028200cc59e805f16ce2dc408484d30d8206ec506858911b500d601980350c4e04240a08b4d29fa51348868ae9040e041c1a0403582822e1c5a6803329fa2dfc59e805f16ce06ec03780350eaa0a9c3538b7101be0bc46f184b515d20e3c306840b10d1037e4c98d2f18b628346eb85b9092e298a01ac141169a00cc02f8b67160202ac58b838715d200d41cd81070666037a01ac033028202ac58b8b3d070e2ba406c8b0100be2d9c0dd8b4d29fa2e1c037839b006a12d439e838f169a05045c382830375102e50684f914210e1e1c3814116fe017c5c381bb169a2d9c8868e0d16e10e1e019814103762e1c5a68b7f167a017c5b382410d4e2dc45bc873d0daa1ca439384b50f66146c1c38014880b05cc1ee438f8f66329409a4349941625845068ef30c9616e40c3861684931ef4124891a8067352c01942e58aa222f4acd40df96e23a8c3608a3a806700cc06f82e50e7e120a172c0df00660b9402689ec81bf037c2538b0086831cfc02f8141170e0464a988d45186229c45068b5b096a383c4d2930d0daa49fa06fc141289a2d3401982e515d22e1c06f87b305721b541a0859b0732041c1a38b2b038a0df428b8ec10ee60acc2d34347964e45621a0c03302822e1c5a6944d01be0ae45bf87bb0f7a1ecc5a681410376163c36a826705ca2ba4a268b8700be2d9c5298399020e3a141038c311326106c2148ce11a26231c0758bff1d4e0cc458b914913320d84066893081bf0b945748141170e041c06f80150375037e1728ae9020e0e645bf805f16ce099c0a08b87006616b4529859b01be28345078e611c1e34bc75486250bca17846c98b2b150220942c98591048a22741c789632292126c37740df828221a45c340338282017c2538b0100662d9c5b886c11d4656cc26940338c0e037c0a0805f0c0e166c5b38b711d462c040198b1706031b046478e1680672c040a08b8700be166c5b38b710d823a8c1728ae916f23f7c1cc824d1c2e272c76f92a316560d147ec808500650b967bc8b010c16017c5b38141170e3b845b8824d20d6225c5bf8cfb138a272450784d30b3627a43f48b1684e3234435d405f8282017c30082ba82df1664257848080bf05bc02f84b3162e09c4a7e8b3d169a0504a2682e529762ba4103853b17b50b96461805f828209c45a68b8708da3c9c574810700be264c6978c5b141a33e4a988f4d0c4e0a9cad7427182de09c4514416fa8362d340a08ae9020e513415d860702122cf402f816f17b634bc58b8a0d154a134a15dc2bb0692110a0b7c63d054e181c4f041418062) (ReplayFast.packedGroup 6 0x52412180ef23922dda1c7c4af01d608b46b64263873e098a1c3c6d31ca50e1607585cd0b9e12ac7a4806c86d70cb43e28eeb087e082c16141c7865a118463b9273038e3a2a1a4cb9f0551025e36a8096867f181c15d432b85f60f7a183c89316450b264d689ff141a063435a884b109e232429589dc855718241b54283887210dc41a87d30f122fcc2b4876f07922172131c2330a664d5a130c4a3173d09763ef8d9c844b08dc892420986664642101cca701de291a0f9c6d90dae038c33941ef8b66296200dc01b1c4504ce52f813315d906ee1308263060e0c2468940218d9e407415a928d0eda0c24131401f803e008400686012a19058eb0e8ef481a307341f040a98d8202a2055c54b0aae3bba00fc00d004254343068021001a1bcc44680310022007c0688091015606ec08c8c970e92058c0f78ae11bda2d7a0f7c33b25e62b7c57b8fd70f0906ee08c8031002216245b68b49017e2b9474a86f30d821d245b14163968a28dc5a18a7501510346010855b001902ae00685ed004302ac010800d111a3342055c00d111a02ac38680208157058c01080ab01a200340dd899d16c106ee00680310022162432981bb017e2bf40628ae483771b043bb810082c7008405580d1003e003401880110b12194c5af8b6d06661ddc0b192ec81a3034401041af91163c1c82b8d9d12bd058e4ce943c81a33c0c00640ab8042007c006803100222c3c5159631161a02a47818b1281531624329937b0eee0d0c4ff8a0125da1c6c0f78e0b1d520b9c19f84970932002c44f8bd912fa231c34085031dc5008600f800d006200442c4865310920244055812101a2058c3f881bb01522c3c5159631161a4dec3bb92f313fe28044fc8ee31a5e008417383850aa617a446240a98b12194c05489ff13f2280c7798d2f12aa26c465185b9236a2f3452886150c2e1adc08781cb035e236c9848071066e22920e5ce99179a11ec06040a9a6f628fc05441bb9612072c53a85dc82c702ac05f8e050019017e1ca805e81a3506c05540a98b12194c0688c5b1922258447885b708f20844054861481a316243298993135603442dc8ef301af27fc0c68479175d034632989ab1326036c5d783f101a102ae00f8091001a00c400885890ca602ac0b18b0f14562c246f181071326266c62d89611dbe16e42db8615019e11bc29180d70dc22b2c5768399049a286419e838c81af003401880110ca602442c480ab02c62c246f1899312c218542d68c5b0b6e148c2dc80d7019e32444dc8a2b003e2c3c4249631161a266474a937b067a0f443ea88c322ba2bb20b1c0ab012200340188011237626144c78d2918e622340b1813318c204643d78bf520a2378c55083e521a636f45a387c705f5058e0068031002202ac8dd89851a522b2c0b187851685058e0068031002202ac8dd89851a5202443298589003e28d43608f6e8157007c048800d006200442c485ad10922b8456a83330156058c56f86c10eaa236c4ff937b07a2222c19683ad1aba0aac7388f650221058e0dd80ab95aa288c56d801f15c2024400680310022162432980aa828300c4008858915c2288c56a80ab95a604cc02f80ab15bd017e1998fdd0d823f8410d899911aa20ac46c92cd0972245c4c989c517c231cc4c284990bd2337ca9682c8803f007c39e800d00be0a240f98203028216b40b18091006200442c48653215227fc5018ef31a5e26c42db86b5092215d49a784b51f862b6c8dd8b0883e7003439e86f2803f003439886f302c6003436687310282080c0268091006200442c4865303e608244c28c5b1de625544d589ff0c2e1ad44ac8e7302b215d41f28119027e007c4e742098d9a07cc37085890ca616dc8dd849106662b6c6878d490eea264c4d580c11d55080e650800c83772b2c0064163801a22340b187e10fc633d20b1c88d1dce48f46ce41419b42003208dd2810b6d03462c4865312b227fc4fc8a031de625544d885b70c2a2884296846f12e9030674c8cb71f5e4bd2055c06f15c502a62378059186501c6054818702c500f609a8e4b0ec5003606885ad00e2042405586a5001a00f43a787f100f2004433f8653185a225ca5d822102320504434886d0f66106c88a832b064a046c42589590eea0f9440c80c10b0215fc22c92471069046e33f82f70b5a16244ff8a031de634bc4d88205184e097424986c11f02008446240c190961d8c3ba8f55103216042bf806d106a05a40eb83dd023603020a0c67f0b12194c5068a0b06923bcc6978c91184e16e412e884b12b2399c0a040d181560034038803d0e9e1fc403c85ad0212004433f8589109219bc32982bb185a225cb268c2b023203445068a0b06923bcc6489401184e16e442589590a5e05064ee80d9000d034633f85890ca621a443687b308364454195832508b211344a4881700da03443ba88e91e1a27e406589551c8206a2068d335103103161cc83b0815700340389399007b01e42d68109002219fc424865308da02ac72b8333007a048405f8a4b072a03141c087b5049a393451f8e5110d2246c3bf877d07e62844213842914e623347e540c594862a0a01ec849066619fc2c486531fd204cc06c8b9b1022448401e8f0d11fe261462d86e5059a0fcc62989ab02822d8a038c07100e74e64245407180e21cf400680790b5a194c04880d1018a)) (q (ReplayFast.packedGroup 6 0xab4788803307aa0f740d3806d0c7a0f945ff86d501d6348c7ec808d07060396065846b01ca1ebc6a58e571fd20ccc520438381d60e0c06443d581ce018c68980eb1fb20ab40b680b900da0f542a084398c0e17421eac0631a262ffc7ec80bd817202f21e5c2b3055a0714a409369106a15a48eb8ab507b2197a073c0631a26039c0ad882f1b7e0d320adcfd902f20f8a073c0631a26039c0ad83bf9fb202e41f1415b82b6039c0318d1301d620bc1a2834d0ee611fc2e6860b115e4274673415b80c6469c1df815b175619d20add38319b9039e0ad80e7077f151429b876e81cf018c0ad91a701cd056e0318d1301d63312073c0631a2603ac03680e706fa4d341578ec10cea174a073c06300da20bc6068675017b181c1df4063817a0f540318bff0daa1afc7ec8179002203ac691816d01720f2c20d93930862519c0738d4b00f2395c26b8d7481cf3a7c290867480c702f41ea8fd907ae342c36e859b039a01a42b59393033a056c03187d901ce21020adcd0b0b3210c42cd8079017a00442c281591c7e13fc810861d12c2282c45340bd817a342c15a815b1ff606720adc15b017a3bd415a86dd00221dd45e1803308620ff403c8bbf0f6606f221bd3bd1415004e21c8437002510f64428ef0817b03ac05e815b0022106c9c9842f086214cc2d4837d0a121afc36a8441087a44f4646811d0d4a140a299c43100f24e4c019819d02b600447ec86db0a260f4c3b987710f6628ba284c43100f2056c9c9842f033a03ac05e841b069a16a41be83e10d7e1b54156875f0ed2142406480fd070601b42998d4b1cae3fa43968333072e39ea299c3af0c1621140f28fc91f7d0e0e0758521023a182c7e783828a4317f468a45098022106c7a480b701ca01b428185630ada14842e385088a43151c2e4850992061a92281cc0b1a96395c7f48ec91ae902f61a28fd907f2519c77a80bd08d5056e2cd8d0b0b36067447785150cc24da431d9383055a056c1f0882f2c3d0e0e075860b1531061633f858f244a284448386150c2e26c450688ed002a0e0c35b86b5030a418429088f31009052636e814889f300cc00f8b3680931b543eb804884d73e4413544f39f1601b2278c6db0ebe05b41f040d181a20f6a272c5cd18aa174a26bc3332511134e36f8bfe8907046459443299e2209d2171c32905c512066c9880488eb174c2be84b10dfe568a22cc82319ed113e36e8d8e88873bc442a8442889b2184221ccdd055a3c42141c7c7110e0a0c43e440b8672228a1e8c4311ebd0f26059903c87871ecc28043b1911248fc67990a087370ffc444843117ea21f45e99050871f1c4c38b86c709750e1e4448125a4964124092438591121e3c61c8c6d17f212b43d0435791124f9a1a7c5a31c450d2e4ae8932867b1edc35740558af2015218dc4a30e0d0a161fc834506f20dd41cf8238815b1b7436d87690ad2159c056840c8077223c01d8eff1b3900ee447924100750a062d282b51ff509fe7aa8e5b039e066400c427581d60f0c1c241d5915a275a0adc30b03aa15c441a413185660ab409888350a12056c13a419d885a067213dc77d14ed09e63c0882284870e7c1034203a27222f434e401180222d620ffc6ed06b22132030c061118907de813833d071107b68138254831f063c1fa41918ff2307c450414d8e9a1b3c423414b875603840a641498696578209fc875131503be00f8032813f1ccc3668d09095e1dd46b680ef27d24cac303860903ee317c1c3809f0f1e47240a58f49050204fc20d81910fae273c6d3827e827f052c39986cd1a1207dc04f91c903fe1e1c3c784af01de4cac3038d6d027e22640a4414b8e661b34684809f0f0e03bc25791010eb6090a0a4c3871e920a040d08202827f1ccc3668d09013e1e1c077932b0c0e07b40fb8387179e1f5c4f98e132702090c5608ff8813f03bc04f89cf0291027e39984af03ee052c6b684c3027e09f404f424383ee1ccc2578d6d098604fc13e872a829307dc2578c5f070e1ccc3668d09235e052c9ad8281069e0522101c463050a11920c8c63d0cca40845c1884b13fe27e47078c5310da250a0a5c7330d9a34240fb879d03fe03bc9958607095e35641c3860927d246bc6b68833159a090c10184c70986052c7a4834d03220a040d082790f9a3ca213cc6cd0bd609e413d845f11d62c7c794424383ee1ccc2578d6d0d9a34244e3809f100e3ea2101ce8b270107fe0d19255050107de39981f70636052209fc0ef095e1ccc3668d09027e44042af966283ef1ccc36684af1ada42940ff81498d9a20cc077c4af235e1ccc6b686cd1a1239a41c7859b0d26282490c87b301de07dc1018a470baa4d6c2a286750fae0522101ce69095e46bc3998d6d071e1a4c90c86cd0e5228241078d090c0e459c30388770f6612d42cd88310406301c12183e51706406c58a8bd109e62ca2121c59b1706406c6b28b14840716642c288e3170a21a45068d2f0bbe2d2a0fbce69095e46bc3998d6d071e1a4c90c8f19141203ac41886cd1a121f146ac879d1aaa18b41108b2502d207da0a4c8310eea18f492a819b11c608841f08b2d1c9a2caa077ce69095e46bc3998d6d071e1a4c90c86cd1a1217040a484af0f3a201c0778ab88293170473484af0e661b34684814904061e8c02691f6829317047348733095e1b346848357009a) (ReplayFast.packedGroup 6 0x174009801f006609a431380050042224c1ff81e90a210086009801f06ce00ca009cb37000b00143138011076a004c019801f14660a1c578807f00422ccc0318b0728a20ccc1ca893f167238b403c835d07e60fc418b89b919223a946258e6700b2386a010c07f0e16004c019801f000a0a1c36780c700a601e401087b30f6a1db42278b39055a2a9411b900680a701fc38580130066007c00282870bda01ba010c0130066007c002828700fe4ca45788a330c4e00444048869141a282c7058c9112c2022c01087430e2e385c59c882500a500860098033003e0014143807f0e16031c01086270e41022e00f880910ca1b84519801109c60b3c3f8846c80ff004c019801f000a0a1c31382a7166a022c03c880900fe1cc407d80e70f8a11b2073c7310daa38247c9819511961dca03fc0050c4e004c019801f166a022c03c880900222ccc073807f089e229c3ba843680ff00140098033003e2cd403f808b8fae1eba03fc005002600cc00f8b3516660a1c03f808b04be04e4597862715e2018c58383950666514436a8011054e0ed403c848d07e21cf488687270f66061209cc6d5000a004c019801f0c4e00444ce85a500f20df49ed80e78f661f140de8777167102763ba84ff140901fe36a80050c4e1cf47e886d505663b444f9899e80c7004c019801f000a0a1c313834507f23ec4a338e55081a0f6c39b961d032e05f40e680e2802734dc00288930fd621bc3c7826903fa018c5e18797175602f431e81a10336189c009826b1b1620cc2c285a507c21d743b087af0c4e067403c90210d4a106c7b8808d05fa0ebc4368a0d14223bcc70789b119621ad404e8575040a38042b940139756224c3f5819b178609a441881390eba0f7c18580130286039c04685710ade01fa073c75d000a189c3f686ab01cd050e00281391756224c3f5819b17861d741ef80130616106c19881a110de1e5c3c781430fb206720a1c6272042138c03c87b303fa09a43f682fd075e152497e8873072629d4b188a0d2242278c77b40138fba004a09ccbab11261fac002886f00c62f0c05e834d10b20f4c0ce85130ee5039e4188ba2817b20bc278407f8be217e43028d7a80c7018c5e18bab1dea066c9834063800a189c15a80110e3e216c44280790cfe00143138011056a1c7c42d888500f22ac427f8d0b1ff6113c2d585850dba09a44538a0b12c218740ac8e5b28fa4f5453487ed0c02335a002d39300c602f40758e5b0b363d540ac83e504fe00442c280e700fe00cc00286a900f2050c09c8ab082871dd47b188a6827301e400287b309fe08ac30e40bd81ce01fc3d980631a1604e40a1834d06fa05b40bc81730eca37c41ed80bd0c7a0f9403c902104ea19ac728803284eb4dfc33a40bd9a1604e40a180bd06f9050e09c80631fb21b6c1ec81430ee211fc13a91a7204909d609c8fd907b21b6c0a1877108fe143427f8d0b07060d140ac84e50022039c03f87b30c7a19d421e807920421864115d25b10d1050e03181391fb20f640a191a7175615143ba80e700fe1ecc019863d000a19d4726822a82873f641a281390286174c2e6819718a9050e3ba81391fb20f3c1a28d0b01ce01fc03184a50952050c5d5806d05b609d42e788af1f7620dc0e183bf02f909d67ec803302720f3c68580e700fe1ecc031860b000a3d0413a831f038a0efe8288be2863f00cc008817d039e23a443f89f9193601e213ac83908bd050e03f813900ce05a43e493930f6104e603f8063063e3f641a281390eba0f7c92a8143094a27920a1c5d30b9a068c62a413980c601fc18f8fd9027209d40a1843882b7056c7784143894a050c03642759a16018c03f831f070604e47ec8345115e182c13a83bf055a0acc3b3806d094a1a64732856f1f7641ac405871d0fd90efe36d83df0ee2303c23f85cc87070f2c5db42759de23acc0adc8571eae3c4209cc60700c601fc09c831e81cf01fc03185991a16039c0ad816d063d056e2cc85fd027312847de40e781ce1664685807f00c604e4036852102b609d418fc34d1c6a0df213ac13900da3f64252850d09821a620adc0b91fb21b6c28695868273039c2cc8d0b0bfa018c15681390b9a3a7c1df8143905e0d3423f91468273018c2cc85fd01ce04e420382ad00d6050c8d4834d176e19d20a1c0630b3217f40738139080e0ab40358d0b079e056c33a4139855a0f6c1ef882f069a451c5db84850a0d039e2cc85fd00fe018c3ac80e50eba4e8c753837d07be039c0368bab05b604e413a85d1213a21c43118c0b0286512213ac5fd0b3211f42f8862310e104e62fe85990b9a3a7c23e909d0bea04e4a2440e780ce469c18f40e58a8a312203fc0e700fe0f341a6882f00c6344c1e582ad01d6181c9c98275094a3b045c980e500da225c2e781a1107a204c41b42758b9a3efc2a285370ed503969c984a51d822e4c03688971d9e204c41e407f80c6344c07382ad00fe181c13a407f80c60f541ee83e51a262ffc36a86bf01d6348c7ec80e707960ab431e81a71e2201b41c180e50192148407e80c3110601e401980050022018c5d3807f0fe2230c26b8a2b16122a3c642848889af0ccc2208b4516860d7457944418b1e4bbc2f0407f9aea395c199807e81cb039c0318d13055a3c4401983d507ba18f41f28bff0daa03ac6918fd901c90e0e0318d1301ce))) (q (q (ReplayFast.packedGroup 6 0x1ddc23b8825143e126c0f586f08043001408c836720d20882007c05300f2042400880730042224c6e49021016a02ec53a8a7b287a401481f96310c7a003c56f86a715c102ee084902109c601e40028f39023102d608484e3000a04645978ad9150e3a52039c0530212138c03c8005023209a40199021003e2a1c79c4053800a046430080531df63392029c0730c02001408c802100a631c411040218066007c05a4013802602ec06480211a96122c3038c7114524ff47f48033094e166403c8005023201bc19d842101a22db45af8af90eee0e6463d8c9108a64dec35f8f470021034603c80050232108419d8d4b0916181c0108c7114524ff47f48033094e034452587b52131034603c80050232108419d8d4b091600843038c7114524ff47f484a715fa2d8c1268b03128a383c4e48a0d19fa0bc425a8ac88043129c01040c9817601e400280c914ca0eb41d1883a819302ec3038d4b20ee0aec6ba40bb8c0e352c0028119111a543476a8def05fe0e4c05d8b0916922bcc5a18a95271d02ee303888d1bde267457d86071a963994a86800525f2223417f8b231daa0e4c4ce8b6b287a04d42cc883d1c2e09344e58edf071a03f461284c109b23ef42e88b970176134a009c4cb000a04640098e6500f210844368a0b192241ac44b8fbb09ba00cc3058e65000a44343aa941b28e2044c4f483e5189a0042009c5d7000a04642538607002603e49c9889318d22c8c1c980d10836108406440d18022001408c833b0bae4032009c6071a96013400281190676175c01980d10026039401880112a1a163c32183c713fe34bc46d8e850f0a1b0457040e58066001408c80791fd2041c3f9834681a3001408c8b2314ca22343d240c997420bba063c0b3132502fe08387e717b6036432883e707d2008c79140b780620042045cadf206a2b4a03fc0050e9204b2037cb9f1e9613042768c2480c70db4118405d8c8a190430c403d8be213b42fa402b905e07ca010c0051641003619d81db0206107c0af838d1c1e0702002c05d0066007c0028b371a96003400280b7168e0174019806f000a003401080790122564c5058c9100563e1c031803d0c7a195c3218011145201740198005001a008403780790122564c5058c91005611e40318a0d1c1e24dc0458333287a1e9c52588db00fe0e542c985911fd2310c083889b071a0914451403d80ba00cc002800d00de01e40488063145200f202ec08b00560ccc010800d000a09a411e93071126017442c8135002218f403c9021083621cc5068a111de6383c69789b1168e163c6d98ae325fa41ac59b8e4f0181022e253886f050e4c1c0774053875a31a2015c02b000a2c4444b88c304d200cc0068021000a0d142f68fb107f20e8c7728aa500f2083ca33943d051239545b086ed136e51ac20d846307be070c045402b800a00ac0fe8b10805701bc00280c71f6200ac1198053134a0042015c03300c60e8c05f8843004200340198091000a01bc5ba813500f2564c5068b47017e0e8c5078ea91a5e55f40268a550512014c3d38fe90fee00440158f3d201502fe019801f00de008405f8607016902fe037860708d9022e0a38f0480df00340108005111a10c482a40138c0e1d242b0400d801a225c77c800d8c02004c0068021000a01bc11e81fd29b20ffc449930710b234dc2888f111e2a3c7c2cc82d7011622c406884d280df004c0068021076a00cc00f806f167202d459a8af1166617b449f8b06816f00145ba406f804200340378079000a52143d38033026a004c0298011016e02fc7dd957d00fe292c0158e570c7a4da41ca81f10666509442582bf019610a44ff8a011522398475483f30a3a238205bc1c5000a022c4dd8cf10d2e333c1fd82a5033a0f6a045c599069a35ec7a8406f8b32477c73286a300de0d346bd811f0be901be3d791df1b3a0c1473284310bda16641f183db213a14849c14053800a04d4019828900a5004e461801301ea00cc0068005051217f409a89a500220eb476a8053837a01e2009c0130c4e00440108005001a50f42c4801f006607f458883330c7e204463c8ae2801b014c0068287206603ba006c053000a003403780530c4e004400281350116007c01981fd1a66216403c841b0cfe2ff4439408b80a6004a006c269035e00cc0068b3680df5364029800509f1018e00f801280a716642fe8053003a12a488b8fbd00c6022c0378ca71a6d022e2e8806b01ca0ea2037c0210cea0ebc6a740638bfa014c2cc84a90ba23ef43688ea7115d014e2cc8d9f00a60d342fe8599000a018c05b85cf00de019c0d390d680df166403180b700de17f42e8834d1b02022a063c0051621022e2fe8abb138101be0318e230b3202dc2fe85cf0ba20d3401094c11a9e241422290b080c7014c1a685fd0b3203240428f4914aa1d2446b806300620cfa031d11f10e219d414580e50449014e2cc805301721492029c5991b3d0086029809f0041014e0298d4b0041014e037848b00c6014c010800500660244303873d011600c42cd8cf100f24434a15806b00ce00f402691f7116218f4224408b80422c8c24580330122001444680791fd600f203fc59b0c1655747dd406f860e0082031c1fd006600841a280051a1a17b41fc83a300f22bbc05181351a4a00440de877505121cc46a64053971a0086009801f0066) (ReplayFast.packedGroup 6 0x12c00f43cf841e0f9424643cd833a0f7200ec01d0dae133c2d2848e8797067423143c78c2a422435b414b83ca052a191c0f901ca05cc559425b8e6a1b343e8825b06461cac40e84d50e010efe126861e87671b4c784426981e209a21d4c2dd07510bae2cc85fb095e23948cc8fbd082a0bac035831e869f16942f986b1069d00e636687330b6214042648038875f0a2c8af43ad8cfe0b221d4c2cd00d900660be801901c50e9e15d82a710690e8e42e885b059a31b21cac1a72a6600421c1d0411bfa550c17f436f8c12334a182c4b7092e1ab212fc19504be1db43b9801d0f2a15a4183424f92de25cc44f824f11590af618282bc850316941408f6d1ea90dae324858915250d9e3588df086bb44a423943198b1247744ac402b8d9a00aa060c67b0181037e34780de835b161c0d642e985d20c62000c3370001024e4148092838f1cec0e34283899e0a0a19fc6db06dd01be2fd806e8067113c01942698b8609a211bc82f046d0cee44486e28663019c757431f8c2219d218ec6110ce10066308801882fb18440be41818c22060218bc6110cdd0c2e30885aa860f184428c40118c72004217fc635002105e60bc801085fb198400842f18cca004216ec66900210b6e314801082d705ac008417182e200420bbc17700210b5e318801085ab198c00842cf8a160042166c66700210aee34d80108557145400842a78d2e0042152c51700210a6e287801083c30784008428b8b420042143c59b0021030631f80c0804b00943ea40df8b1e037a0d6c685035900060008a6a829f180c0a741c7873e071a124c42704910a0e36d87ac80a311440284075a462100a020c741008101be03a806e84ff1d4c1b542758c1e429a135c59d116109a620a8474847b01ac56b423b804a207a017c09f0ac1009e013802e81071d3404140818e820202014c029148908de3668672846301ac200422b8052286203cc6a100f1089630483a6840f1b5c9ed4205868a1cda0fec599088d07ce92a8fac83d71d34ae441e98daa267a0e6c5990a4904c615a8130838b19ac8c641c3859a1a0a0e0c79305b906e636c8874835f1b3443c41a78c6600420d0c63b0021065e15584af0c1239a47de879c830b0bbc06287b501f2034409a858b127a24b44b784bb0a9a3a42002c00510ed05ce0028aaa82a7001442f4147800a2aba0a1c005125d05060028152827300143434003800a000a09ac0050cb504ce0028e24825b00145d4411f800a38da08cc0051d35044e002950a82130014a3f4103800a41e207dc00515fd03e60028a4e81ef00141d940f5800a2df2077c0051131039e0028b8281cb00145a540d1800a2cea064c0051629031e0028ae6818b00145b740bb800a2d9205ac0050ead024e30a861b03724c1203cc4c509bd00ee2c792ec8063001403c80b50f8e00c40088b8316ca00ec0498b4b16de163c36080bb0eea304c002901b0d0e4bb205dc00500f202d45b2809316de1b04018801100762d2c2c787c7111e38b434380bb11f645ec483808b09fe15fcae193a10ede0b5441a40bf89fe23ec48386148177001403c80b516ca024c5b786c10062004401d8b4b0b1e1f1c447868711f6241c04584ff274226549d640b58f8e0a0c4438789256e37042088c6d10fa14dc99940938076223c3e38b8f1cde4eac0884091800a2d2c5948e9515cd01e604880790f8e1e1c22786cf0ed604c40188431111e1e7c6408e43063a0a6a048c0910f8e3b5a048c03b0d9e1f1c3c3876b00f200c42b48995244e57c203fcbe7089e0acc41a85a51b3a01fa045c005006200445a5858f15562e0c80d861480ff144c2b38e230bf101e63c3890a80e71d046dc405399221d8a024c34d080900ce3b681310ed500860028b76803f18242b0401387322e42007cfdd0c7e1b04220899911f64b3408689c5120e126429489770c290016029800f111a004c01087550e7a1d3c03f80051346024c019801f012202d2002c013001e219403f850500a600843a7873d0eaa22340028119011601cc6e480bb009201e45848ad52c623a5203cc8650a0a012405a888d0062004405f8adb0c7e01e205fcccb168608ec06240bb8026001408c8af3101a2b4c57680bf15e1022e69e813280ff003c8cd800f0c023b54009800f00a600843a7899d026a1cf4a1e888d0c02338c3aa800502320cec018801107262dac039851107ca2cdc2c48b1101ee022a039c00500e600ca010c88d2c9e321c0104073803e1342010c021009319e43548646804301cc43285050de622340188021006609a4024851107ca3b4a024c8650a0a1bcc010803321ce0eb4039888d009240fc05a863d00f22d0c56d80c515e501e64468ccb028101ce43285050de622340028119161240c46608ad51d2a1afc58889692c61014e007888d00622194009941b0e9233443798505004200cc03f864716222d1c37988650a0a00840198b37111a332c5714021800a046400f8091165e2b6458380c71bc1003e0098005023201e4007802108da2a941104021800a0464210941b075a40cc7d98033003e02445978ad90df630c41508011160e081c084400f8026014c00780210066007c5998013003e28cc5978079000a0464210833b012235145068a0b1cc2383c6978c9112a202cc88591631cce2c1c44d8805221a12cc4b38ad90df62ce42f28de1261a)) (q (ReplayFast.packedGroup 6 0x75e0b395e2839f180c02584e103ad04ee0358069039e04ec3678020839f003c061806b000a0f4c00d804b07264ae422a88608187003c44482ef000a006c07a80c9066618f433582cd0a7a150406885890cfe030c0628021185e02ec3a68eda818719fc06883d3000a012c00d8741006e343c27b80e5017612d406f8e98801f00141e9804b0726073c31e866b0a7a1504068800f0e8200dc75e84f71c7a03940b984b5106a34ac0f180cb0d660744061846307620ffc17784830842146a007c1cf0cd6034416685890a8201a407a80c906660314010840508320e141c380bb01ca05cc7f084b9001d1066241800500360bbc33f8f39026a1afc798440587fe3e120e7d03f0041066614c829b267200440d381cf03310b6e1569147033a0b6c4f243fb855606721f4c2b30fbe1db21f3c0e70192120c1f58c4d016d0f2e4d7917511450e5e698886912a621aa1bfced10daa113c3b582ab054a0a6c0ce8835270601221b1c7bd10050c3e6988f81100621a213dc30f0d7233bc4d589a90f7a1eec6488c5308f2212c7c0827a861f3e1c32c8d5685c334c47c088690f76234214cc6d50fb20fa2046c2990ed50206040808d07c50ac63b582af05330a6c0364293861202920ffc8691bb21ad20b5c4270852237201dc03b01c9006e1c9800507a605ac00d832d03a507ce018802083a7012c3a992b905be0a620ccc835056207a2070c68f0b1e039c07a884b1c9a4bb450289f90f661ef43dd86c309fe314c53e8f130a3e25da02dc3870041006e00d8020809f163c31f90d90b7203f434f401b872605ac02780b701920ccc07a80bb00363f6c4448bab00b603440a181e508c616240628e71070e15240728173001d006e1c9800502d6013c05b80c9066603d407c80bb0eea039c420937b0c8627fc4fc8a031cc23bcc69789551362038400d86090c060344072808b02e6072c75540e181920ccc07380b70c8603849bd8a03136207640f1844b1be238ea00dc0b700963e94600801b01ca49f42c7843503a623647af86c10189006e0258775006e006c062891d03fa4b7cb318e71092213d42f7913681c302dc0a180c50d824bb42c4858f01a2039482481fc809f0084002816b01760bbc02780f501921dd41c98bab00b61e5c11280d103320b740704199866603e43ba85890cfe18fc61780c5006e03940cc80991172037c4b084731331038611281e5009603d407081f30c060a2c0eb83fb276217bc17f41f3890603e407281730b0e351409a8f39141a283c3a08d2f1d524ae481d85e9061e042c40087f9126215dc3de88c6833f079416e80e08333264c5058cf900420dfc5d5903b044a0342027c7a702321d0401b86d501ca05cc07a80e70702032407c8775009e06644dc8c9112b6213449d8e671f0e01641ac896b1e4906664128993141610ac7c08cf9250a23141bf8971211e179a027c7a701ce012c064833301ea1dd41c98eab01a218240cc89db141621a46a28cf90f66120c20d8d13009e0a64187832710021ec42ba854309f906664dc8c9103fd03860b88ef50352078407082a50021055e301804b03ae10540ab88350036068c6cc416b852603241cb80c702d60794201416b87ce067c07780e7019210143ba839302d6282c64880b3109a120c1f283ca82d70f9c0cf80ef01ce03d417780c90666101400283931f020664190883505c207cc231816b0842107c241416b90da008433c81730cfe4724145816b05fd0b863ba841b033a21b44358ccd0906008433f87bd1176231c1f592cf295a24a48e488f9124227fc8978183126e432c1b1419988d2119c92a82e10836067443684190cf205cc33f819905160bfa20fc3fd0805105608a81d78c0630020cfc411080a39c4002839303ae0cb43cd888f033d075e20280c9072e031c3ba80052cc6107c0eb8d9d06421d3485a86ff086d075e20a87750726001420280c9072e031c738841f2cc610e4193832108ba20d408a81d7087a150c21b443d8fca1aca21cc775000a10140648397018e39c420f8439087a20d489b8020887b078c72e811505c258e40eb44398f22008221bc04b0e9a2b4220ac7750726001420280c9072e031c738841f01ce10dc20a8bf5061e2a1221bce711b3a1a8c1908461033e502c70890af00963afa20fc0e7016e23a450189b113fe34bc779864301920e5c06383330dc20014072858f25da007c06080d0882b02dc4748a011d5203d475c8880880b1dd414984050822039c07a80c9072e031c19980b7011e0234370800500961d3401780d1082a1f849c044158c7e162402588e9140626c45008ea913fe34bc779808f09d24bb418780c1100203942ba84c50c0613ea208cca70826054a202c293000a0e4c17780c9072e031c025874d005e03441f3877501ce03bc49d89f918a600848e481e5080a21b47f3841b09060ff423144058cf205cc33f860305160aac7d281a5034d09c607285e904e1100e8e4802085271e1c010416f822a078cb0c81550576075a017c60902de00ba00dc2930035100630487a887f7180c1458157126a00446c292d909e90fa6155876a87cf1e3c010430985ea1d4c196830909d21f3c04043e38ea60cb4047857f163a13a2168c2d119f90f662dc85bf0b12124405b84f521720bba1eac1710021052e02584a30296020a1e9c0c9072e031a00fc74d013e) (ReplayFast.packedGroup 6 0x4322046cbab01190de60b88ef486df0ad40244105820a031a1adc33708150d6625a8f72869f0cd44d7815d1246279c44d4343854a094a194c86d10d2106c3d9844c86430a6c008802f805e05dc3e44269a13a22bc37c41a38b9a128425581a3213a4dfc1a68269235621820d1d09d0642068c2038b9706510c866fb8ef500ce0ca2169c66b050e0c8416985ce86430a1c19085ce86770c1c3b94321850e0e541c185cc852f03c414b431b8b320eea169c29b07290b467ec846b06f10ae62cc93f2852f12ac25f4293859e02120aac005081e055443041bf837e4aa2147c681118d09a63d5806d1e22173c0d18860810717ec041400f84d2324c33580690042040c6fb8fdb026e115c1ff82ef01ca0424241800f08020d1a134c66b00d609a420783a101e2127c7e64253894227c20d3c2ab034d08fe1fc834506f20dd41cf8e550819088e36687330811080606383d31ade03220fecc950be107465cf93910109072641786dd0db6251a0cbc831272203aa0b3c29b0ee1056e1198e1d1631055e1b9882f06362e7a0aac08702aa03ec418839928b6031c5da816482ab0e4c04391c501f60e64063414d8c9237aa06bc033174d013e1fc82991da2067441a8177199100be0b880a51ffa05e200dc7b301ea0ae43da837f018900160278173000a00bc19680c900360f4c1c980810ea60c2417a84e9216a0a4c40e816704ae57e444a857501ce008413286cf04024d8cb068cdd03b2120c35d80b31355029615286db0ed501fe21387c104a61d2a03dc6d91d59013e002802f065a032400d83d3072602043a9830905ea029406184e9216a20740b382572bf2223c44a83e30b020bbc073804f26c600842d2876f19ba120c8a882a50166388c5058d1b1ac1013e3a981eb032e01b40f28156805f032407c801b07a600141c980f50096003c073802f05de02dc03d80d10b12013c01b80c5015202ec3a680c301ae4c2424180210d9e37c43b6807f0ed5035e35f80211be21db43b5807f02ce0a5414b83210fdd030e0f18414809f003c1c9800507a600bc177807b016e039c068864901ea032407c812101ca05cc050886706b6213c7238c9103b2264c02740a1930a316c7798d291356035a03dc3d3000a182403d8083829a008203dc02f05de02dc00780e70c860f4c002804b01ea032419980f900360e4c05d877726f627fc50089f91cc2382c754895500f6175c01b81fd018a0c841a186c125be2f64107821525da11c4147859704820b4203dc0b701ce190c01d808b00421b0427f859f018900be010800f01ce001400d807b005e1d343678d090ca60342017c02f001e21941e98083000901ee017800f10ca0f4c002807b0107020c08c407b805e003c00d83d3000a1d343678d0901a201ec041c03702e501ee367874d1a1207ac37080e701ea219402580c901f20e4c06287b52972120c03d886b083603bc0b9867f0c06030c0f2808300da0284099c29b2a39030e23183fd039d01ee1998a0d1416382c6488479254a0844427880511360d6c4b68967011e1764412893304a21c62017c00f01ce03d443280c9066603e41e98005005e175c01b860302320314370814d0f6a03444348a0d1416382c64880b308f24a9410888051136247c4b689670ca604cc1ad8359011e20942c5893304a2234c38c82a300f612ea047cef311b658b42de402f81ca003c07380f510ca0f4c002804b01920ccc00d8393005e182400f80bb02321ddc3a08ebd0daa0724047884b01c239344fc87b318a60dfc7f38482811f18f4321828705320bfc0aa8834805f039400780e701ea03241e9812101a2161c32980430b7254b41ad8e47109e349c170400f8036003c636802f10c101062c48c2e805f00bc1e9800500960e4c0208f11064e023c16981d70e8242d2047c00507a60104112802f0176003c1c980c303c6023c35f86c100424d3418180c4811f0f4c00d804106760bbc16a867f0c7a0324199808f01ca163c94488db00423ce420d89a1090639040ad40c39e221824636804b2c1a30040e8927d011f04dc0104041801e023c02082ee811f31b40a9404181a200bc05d800f000a0f4c00d804b01ea0324199839301860b740368327008200dc30181cf03ae076411e8223011e19e41a7408f800a003c16e806d00360e4c1e9804b064e00bc020803703ae08f410780bb018a03d43da860302de18f4047886919de28342ba8e611de6382c85b83d8811f001416e806d003608f4111886518da008409a808f02763fd441a4041800a003c16e806d064e21940178c6d07a6006c025839301ca05cc2c380211b8a010409a81d7030704ec7fa82da827720bc36d817907c1023e16e806d011e10b416d882f1819010602587411d7a1b5414c9411106a010472e40c38c7a19fc2c4831d185e07940d280c50d6600dc07e80e501be2942017c00f18da00141e9804b01ea032409083930dc207ac3a6802f02a601b406882ef03060794061863d05ba069433f8fa50d66180c07e80e514a209bc69782e11ec1030e53c8020801f01ac034800502761d0411f83d30186001409d8741001e01a402580511bee008209dc0c3001e2224177813b0cf219fc0b9828b034e0a6c010413b8186003c1e9800500360e4c09d874d11120e14072836f1bd204d21b7c5850b0e0dbc068438580d207140e7845710c1)))) (q (q (q (ReplayFast.packedGroup 6 0x342007c00b059a0422005c00b01360082005c00f00160bbc020c3570822054c63683ff0a6e15043d0802080170084007800b02e61b3c3c7808901a20394020903b1bc603f4063874d0766052c3804089883e003e0078020802b103c0a9400f8176003c06286c10016039407c80f5002a0bbc05b8fdb0736163c0b980d1090604e41c1863f02f60c1404881471332110425c803f136e26144e2810d021603243bd83871435005600580bb001e031407280f50f6a02240b98015007e182411280c906663ad416a840905a50056005817301ca031c083801505aa10240cb848305420322044c865001e031405d800b01ca03d4068858702e61a9c0c18134801f00843a0809705de02244bd80bd007e012c0078609044a01448fb8bab00da12841938dc5012a18aa05ec00b01ca031c08380bd05aa10240aa8347090502f600580e5002a30c43d9841b084202f42414089812e0bbc3a0800b02e61c2c05d80e501f203442c380412076378c2ef810b018e12d401f804b0b8a0324002833300e2060c2418d4508423ce45068a0b0d8a1b0c4988e0f12a2228c48892a311ee07d417683bc80e312d407c80f50c7e016c96688db1e7212444d08a0d09061a641ff83f680b711ec498861524b60c3a020c00b01a205cc07280f5132634bc5068d45090601c40c1400b801600841968753112a341c211402381b20ccc47d882b102231ac66c8c730ca219542dd8f2b043a264401180ff025d002e02d840f0c26008402d816d0176016c207815305de0e7c07a85d704ce034404480c50082060c17784830176031436087b501a203e409c8ba500fe28345058a0f1c16236c5128ea91a0225742c5800b2b760612020c7b50cfe010431f8869179655da044c0d100b6103c0a982ef0daa127c31e803f011202340dc8c29018e19fc2c487b30b4a09044348ea7141a120c7798e0f006a16e409592a280b7016c0108045808a068c07d85d705de032407a80f9000a0ccc08a80d102120b3433f85890c7e0a7c06287b5049a21a463f891b141a282c36384291c1e382c4b091a10e2e45f42ac8385015e093a08ac1a30212011409b878f07fe37a4788866d055a09a40e640458192068c07d80bb04360bbc07a800502120ccc0e780d1008a031412686c12b9a33ea022c2ef034604240e780d107fe001406480fb0176086c18e867f0b1218fc1008603099201143ec8303033a04547aa85a50be9011626486d504aa09040ca877309fe4b646c2861509ea2684022891904e5073e05d80fb019203d42cc81370bf60d0c06287b50601068e0d180d105de032407a8005047203143da823d0f1e1b3c1a782cd090642f45068ef3126e0cc40e781eb07510cc60688331018d0d3e33f8869141a1d347798701076646ec25180c71c46052a11ec0f505de03143da833301f202ec36080410306120c21090bd1236283450782511cc224dc46d8ea90ef62e244998480808319fc02042398346032401b80d105de0716063813f0cfe46ec4c28e2b0119068e17780c901ea03e408182390b3204dc05d8005066604c406287b50d8217ec0d182d510aa3c4433f82bf10d230bc5068a0b141e165470589511c723aa44ae820f1b2608f41a782ad0905068e0e28c6d0bf602ec2cc80f511ca173c430849103461dd496f8483136e314c85e425f876248fc44480b70fae1b549d5825f286a20d204bc8890e82025a15dc40f0789073e1d583a310c2104c22b81ce827f1b5409f874109920aec51842db89261ad435b82e500ae2342166c78f06f20ea416682da860f0b5411c8a7918da12c414d8710853f1b3c3c78733053e343c7b487d9095a128c50483070ee1107e11c8020866303645508f2b07ca107a130c3a9216608d4130862085b71b3c16d82ab0661107e53c820f0c7a233c365431d86f20b740cf42398d9e1e3c6a040e39caa038c11c86db00d61dc418e82a48833103c07982d51bed0b4e1698c6d1bed0a6633c867f051617c20cfcbab0daa37a414c82cd05b601b20bbc3ff033d00f614583a702ed007614586d510662e7c41082a5099e0074275803c80e318fc7c08070882b162431f89a688170ffc7aa840a881b0ffc1a2839506f20b74166806d055a3034206844520b9102e1a28ba7181a5874142440985aa0de20d3c21b137a14b47924089811204fc3ed83a6827f0a2c0dc86d5027e18ac37a9317054a06820bbc1a705fe05dc41a407180e221a447a8362811b1d047a14089873e103c36a8089093e029416e8b9f2a6a0232141c28b054a0a0c247418383060de61ff84091bee0de40f0418387fe0b741668bab00da0ab41938dc5030510261ff88611bee0f5415282ab0ec20d340ce921c86871b546888833099e00f213ac2870685065e207839f0392065c6fb80f31fbe3bf41a4416d838a01bc21f41318e821b5413a40bd87fe113468984431bee02f40758409243a0f74098825302d910261a684c31b2907d67b581f52545101e0858a88880b1a040d886b6880309046ff43e388b609742fb43838ef212647748382851f19f414743e18d9e1f5c0d7876d032a48621ecc4ff2225096e1b8825b0fdd0f4e32888c080e3162462d89610b7201c48be43bb85c21ada1cad24d05ba0b348de8f84870f1624325965c870b1a442a9861484ab13247be41f583ea0952082c0d101ca161c08243838b12) (ReplayFast.packedGroup 6 0x1e043c18643076a0bbc3f880f91f0e213c05e88ab11f2226c33f86c1010226ac4e28a0b00ca0bcc43684591306231a040c9670d8226e40408ea51332126c13689ae8103258467089b901260d541a98aad24f101f62cc8099001e0674153808080eb002c36080c901ce03e4241833501660fac4e28a0b00ca0bcc7bf88c500fa231c46f892700ea02bc426812d130e27fc4fc912f11b6253caa581872bad02be1f583350f0602f47c3865913f223fc246894f030e569203ac00b01ce032424183eb01f202bc05e884d025a261c4ff80cd043a398403a40bd8f0609e2057c3eb066a196406a88fe81370a1c007809907f6004204cc097001e4e0c4f283dd055a0d3403682a505e20042017c5cd0ba218f4065802e812f0bf43c58320812b003c1ee8d8b033a0e9c040c2ab034101c61d381a080c3163c70a405b9882100412a405384363c92023c3970ffd011621092a3199a07dc03040418eea010414440239a52314c2c7868f244a330c58282f703a9005e0248834802b002c00a80bb002e046407a800b01ce034405b8649018a1b043bb80c90e36212c4ff8e611de6331c163800b01ce02dc43380d0802f001400580d10176039c00a80f50eee194c42589ff1de6032400b80b72376002c07383330036031c3bb86531096280c4d889ff1a5e03e400e802301f600dc0b98baf01c900a600580e701a2194c0b9805f0775005e00582ef0176039c00a80f50eee0344329884b13f2314c5008ea913fe3bcc73080c901f200741998f81002d008e49b8e610436025401440179a62006c01180168053086c4de8cdf0051008e41180750b1a00b200ec3f1043a467a00bc8c706c615448b94015800a03440f9800b008a03140738653019202ec07c87f105de005407d8753065a00740638309002e012c17a83ab09d242d440e92b903ae095cafc820f26c615d4b068bd103b2120c35e8cdd00a626aa00ec0bb0d820364011800b01ce194c19988ff07e20fac00d82ef01761b0407c95b500fe007440282151f06094448f817f1271005636086530782086cada8015003642fc44d8823122e26ac4e28a0b117e24b44c081b3092609dc10988c703b6011a00ac829066e0ce400a8029131101160f980c9008a03ec02d80c700ae017e00580e70ca605cc5ed80e480b7005c04040458016039c32980bb04360ccc00d848d07e2011402bc28d00410116005833305de039c32980f902e603942c381ad0086481481c89ab141605ac43640418f8a0dfa017c35f1a0a214200bc32d0756074a00ac3371052015c952865d01b6005400b401d8b1a24cc01488050b7e3194ab7401b87e6197406d88fe802b0fcc32e80150b71005e6818a06802b263c7798c7313fe0d943748850801f05c47c6802e8017003c00b801500420bbc15d80c7001605cc33f841905aa0c6a005c00f002e00540108c9305de05442418fe7141a383c20b800b0282108407d813907322f7c8ac916d01c9005e007840f002e008453c8261001e103c00b802114f218f400a809b01ea0bbc068800b01f603e42c4867f003604e429884830e66108479c8fe7018a1b243638a0d14162844509824d0f6a383c6978e0b12c226c4581930d0e2e379430b80af036a0e14001824f071e0be414e8bae803703440078017002a0bbc010867f0b12103c53c863d0f1e0d144d38621130a26a448a820f001603ec2db85b90d6e12440658d0f1ab603141c983a1049a031c0948272802f034400580fb01f2003c20780bb0042026c07a815305de005c09c84830036011402d80c5008205cc00e40418516010202dc7b52069007600780d10042026c2078153002e120c07c800b01f602ec07a82ef003601140a08fe7141a28447798d2f1362007409084bd074218f41d485b90d6e0afc065818b1ab62ebc418804101c9007607d80c7003a3ffc0724045881e026c0a982ef001603d407d8585104a161c0728041018a1ed4ad990bc80830e5400586d5003a12f41d0883310aa2e7c4108283014a13ac277816f0605006e31f85890cfe3ce47f38a0b141e25847548de50c2e05840af893113ea0d8c21d87f90626238200bc021001e002c1a28017072a0de4206885507520b741d0919d0452038c6ad4017801e0d14010840f02a60bbc068863f0b1210544c28beb081e054c177867f01a218fc1a2823f1ab605641d0917d0816258420d8fa0801f003c00b88890205005e007800b05de005c010809b0f1e1b3c18380450cfe03942c780410211005e177800f0b5a0324199800b01f602ec010809b01ea011408480e502e6102475a858f018a1b5400b80410eea05cc07280f90035010620483ff10c20ca431e8f1114160f648a3401b8d861b1400d830f12ca24c420389931a5e26e44d681a6803728345088e611a5e26c420381f9034d005e1ff83331ae6236c3ba8a0d0651003e00b8041002e1b8406880c9066603e400582ef0042026c02280f501ca05cc007863f0ffa3e9c14f80c4802f0344064800b01f603e405d8017016e222431f85890042097c09280c501ca05cc02f401781760344064800b01f603e417780210136011407a80e502e604242c381ad018e016c0bb8bab033e006c062824d182e33ec00b84270852271425c8a39118d016e2c383330c7e037c04c8f7300e2016c05f40958d8a1bb2048c9d313410226072858f2122)) (q (ReplayFast.packedGroup 6 0x4852023c2ef000e03d406287b500021b84064807d008e03940b98dbb141602cc241804901a2008473486cf1a821dd48e481bd07fa05c417883d505fe0aac3b08dbd02210126329826e808f099c03a80d1008e031c03e80c90ca6001c06c833311fe0fc400d82ef01ea03143da80010dc203e4047877d04223934a1289ff0d161a242138ef31c1601244568ddd179a1fec4b985d913aa1c62048c6530f6a023c3be85791ddd023e3da88051046226c03b8967141a382c1a5808e81070cd46b8404780fa03e4064800701ea0bbc00080c500ea0344199804680ef3e0404140478036194c13387b500ee276c50580551a62011c3bf83f123ea0b1424640778036194c3da86e1192211e40398211100a226c4b3807701062834705895d1266266404786c70475020e69892d1118d01de025874d0756099c03b8f81085222845068a0f1236383c754824107161ffc14a80fd0aea089c0a5843680eb020c000407388f20844952882280e31a54212886c80bb1b3c1f48431050236741b38882808f208c450804680a719246e7884a800f00140f9800680a313047cb4049926e0d84064401786660efa003c017002a014c02480d100a20bbc06480f900fa005400b872f0d9a0cb40108787000d014600a801700a2014e029802080a30054028802080b7027c00a405386e2282478d40518f8a1e1c1bf825b1e35012600a809f002f0054024805b0442032417780d1004201f4329848301f21b8400b8a0d141628447798c9111e226c449d884f07ca0fc4029401789061e1c367807d0ca6031437092d106663e0400d805d00a2039419180171b7501762c4867f10d20bdc3d9876b09fe0f1c30a809111a10146145800f00a20ff49c182b105361f2c0384051851601740288325074d016e02482ef01a2032400a805b00420cb403e865301f21d1c37086cf0f0e0ccc003807301ca05cc19187fd10d2005e20d87b3002d001e3f88075141a282c77991bb000d01d633f865310d207fc3d9836b135501ce3c386cf051601741f29383091a0c8410785410e110176145800f00a23bd415383a704ca06743e5830c80b701f432980c9002a1d1c2418bd1041e348401040538fe22734295852f0d6a16dc33c85850b12014200bc00f1cb61db43b582b1014a0acc15583fd002d014600781a1054a0aac1a683cc80930054022c0210d9e1e1c750402f855e13ca00ec6430a9e02ac77140158042005405d80c90002011407a802f018a01f43bb80b726f627fc00e89f912aa34bc73080f90b5a1b543eb8053011613fc50b87730126147c024821b074a3c941f985ca809303940a187d70daa02dc07d8d950e8218ac03984c300f610d415b8e850092031c025805080a703143eb807d017603d405b937b13fe383c02d402f80fa02dc9bd89ff1cc2331c10a877725be1b044fc89550c8603e42d6802f01ca022c2c78d19155a11bc46d80b103f100be05b807d0c861ddc9bd89ff1cc2280475486c105ce331c96f8e311c162f642488215003a280c4d88e0f01f22474738802f07e60d4c0c892ed0f66165c2ca89af1106000c44d8679036243b2017c59900fa17ec199802e808b07cc000c045019202ec00a805d00fa03d43bb80e502e60bbc07c85ad00a627fc50089f91406398449b8e0f1a5e00747548c5313620bdc2158333061e3c4c000821b074a1bb41b083f3104a24c446680cd04e100062158f13118a244c45e892b06660e043bb82e903da20041c68579119a041c0858659000224c4451859125d9014e03e80f507021ddc07c85ad12b6399c7c3880510460164487896b00ea28345078e611c1e3aa41998053125a02643fc8f35062902663de836303da10a41c4407580fa03d44ad80f91cce3e1c411830e80bb0114072817305de032405d807d002a017438580750906026c030c0210fe201844fc8c5310da229c20d80eb0132190c2c780e081371c2c3f880bb00fa03e43ba802100821b543e286430b1e1dac27f8615134225844838d2f1416280c17b88691f0e02f44e8855d0f8501d6177810301910176064807d0b5a0314360807500ba008403089f918a621b4453841b01d60264321858f0201018642588e90c7a026a02ec6c1004201744fc8c5310da229c20d80eb00c2026202ec07d0f021e0c1da86c101f23e1c402891f066601fc151805d141a282c46d8a1f042a15ea02ed2d11e2622f2022c0bb00ba02bc0648015022a008403e82ef01ea1ddc07d821b130e0fcc1f880450906166407c810d13fe28044fc8e0f1d52314c7c088e10f66016a086c6d511d2043415981e9054a0df208ac0af02620082086c84b11d218f401e404580fa03d4aa880b3152a27fc4a08a0b1cc20bbc03e83810eee3dfc89c804482070f2403e405d8042005405d805d051a0312070c955158e26fa005c00b01c103be00583e681cf002c18f40e380160c5a045c00b0115036e005884081ab002c4bf40bf80165312057c00b0231024e0058a7c8103002c077407d8016039a032c00b0ced0176010800b05de1b043f880c901ce16b403a807d0cfe01949de88e9037a26ac50589ff0f7e1f044368e61003a1bb437582150102002c07388e913f2255407c8523092a3b8c02e8597036e000a032c00b05de1fc4073878100ca27fc4fc8a031c16314c4d882f301033e0400580e705ca374a032c00b01ce) (ReplayFast.packedGroup 6 0x2ce1ba800081630d1400040ab800a0372052c3f90001028e1b48000814308d4000409d845a000204dc39f000102661d080008123000404881e11cfd025600080f1050e1824aea85d105e20bf4250806d1f1e08a40bc82308123000400782b51dea1b74934878b02cd006600083a107f202dc6408431142a395417d837b08be03b40f18018810f000414583f9068a0252038c071040502163ec82ab142d012e000808704ea012c161407597ca0002013c001010a0cb403a873b010e09fc1448027274a10fc16180a3038e130c10584a1101e1ca427b82bd04fa0b8c6fc837a804f00040758581095620743d981bd05fa009a042c00104b20a42041c0012412019c00d406f80de000203dc243000101de1f08000807f1dd401f407580021cbc366826280e71b54703406580021b54025876d014a39545cf94a501e6239c042405fa6a2000202ec00105161f1436a8fdf0692081c53082a50e760654601405b800202dc39986cd0fae07047c992190e4a2a7426384c3067501660008733075e208401bc037027d015600087410daa1f5c6ca807b09860d22025c2870daa01ac17e8198809332d40004047800212bc078860922861754075881b24aa03a201fc589023500e601f8000801b1a04006403380021e1c36780a5173e20cc0f0822d2221009e2a382930ba50096000828b00da01940e090b305fe13642759522803f0a9499c401b80024e94036823502ae0002003c005000d005e000839f04660ddc07991c902b500560028959031e219a004c2fd2319001e32183ac800b0d44000c0050042000400387d7002a1b3405b807d0012034400b83d10cf20dac4c987330a021c941ac80e4802f000405b800901a2162400387d7002a1b8403e80c9090603bc059930913fe264c4d58ef301821404072400980b6001e00a86e1000202dc00380f5019203e403e8643002e034400d83b50042007c072817300122f6c050400982e60394068858900fa190c07c91b5011254b45e68009277a28144c989ab0a46072c2378eab066e08aa004c77d0efe01644b5849d0012043c5758024803f00042eb801b086202dc00b80d10b1201f43218007002a031407a80c901f21b3c00f80fb004e031c5cd898518b63bcc60a89ab13fe288447480730eea25bc19e83e91b3a220c6f881ab118e092c1c74027800210c405b807d0c86032419981bb009202dc2c485a50d9e02dc03e86430b52348c0a78051004e19e404e401f800202dc00b80d10b1201f43218007002a1b8406280f50192099c199801f018e08046b3807517361b241f8898518b61fec10f8bad135603fc48484051442082445e401f800e006c000801f0029009e367805d07d24e0c4929232803f10c4301874d0096030c6f88d13110616944da84c10b51006e00080b7002e03442c4807d0c86001c06280f5019203e42418113066a02cc1f58bd101064c244ff89f90036276c06986c70d92253c1e5889f1246007c07d8217004e313c02a815f14dd007e07c80c50d921b1c454890d113e01f406480b313b6001c07a826703861fec16282c1100253242bb89fc802f008400a8001016e0314019803901ca0324367801f01f6011c0638e851aa2005a023c001007202dc03e86430d9e007c21880c903760ccc02380eb00933d541e78148808f182436784af20fa3ef407391c900d614dc4bc8706803f039405b807d003e35040638775277a139a01cc021019200042cc8333016e01f432185a9095200e40e685fb11ca069413540398b3216a425485ff03e23ef406591c911fe0f9402e4033802a000405b807d0c86001c06280f5019203e42418113066a02cc5e889ff13f2276c1078955006603940b9808b0b1e34646f284ff11b6057c0b086bf0d8e1b2425783cb113e00843d0870514de1dd43a687f900aa03ec189889a806701f400080b70c86032424180830196073400a402981fa4af2000c0010dc2001c17780f5019203e403e804701a200cc0b9803906660c3c00d80731c8a00a201cc0e500fa001c17780f500920322019c05f021201f402380d10066000406483c30072031c03a83e5004214041118303085e3d5201cc07d05de16bc1458a2f007101d606c8653109e23fc4ff88291de6377202fc07d008e034432980010dc2001c17780f5019203e403a80e502e60ccc02f832300361ff4213842905c209ec72383f1119901d60198047006e032417780d1038a0082023c033013e0002019c00705de03d406480f900fa03143da804701f600cc0728dbb141a282c5078e0f1c16324475490c5228a3e1c23c8055100a226c50f835b104e236a019c007008e042407d82ef01ea03143da8081019201f401980c700ea034432980d90666093407b88ff12360f9420d846308c23d0419540758066001c023810901f60bbc07a80c50f6a020400080c901ee0ccc126891b0836032403e8007039a12bc065909d11ca18f447f83e507be0bec23040338bae001c023810901ea031407d82ef0f6a00043708081019203e403e8333049a092448d841b085200cc068801b049a1ed403a8a0d1416382c64890c51c2e11e410886c70476024203ac7b525a201dc462807312e227fc705838e806717fc2cc80c90666001c07a80f900fa0734257907d0196121c31e88ff07ca0fcc1f88145119a0bec77783df0eea0084019870705b2))) (q (q (ReplayFast.packedGroup 6 0x31417787b5015e011c063800901ca05cc6dd8107141a383c69785e110520efc07d8017004100260038287015e12bc00485fb039a05bc7de8402801f03d4003c1f301f201f400380d10ca6003c00a872f0d9a1fc4177802b01ca05cc2c38d49000a4a644c989ab1de60bdc582911b07a60b9200ac1f300fa00ac003817301ca0054068801b0c92162405d87f105de07bc06f93bd037e109c6f189ab14160b6a00ac07d01f2008401882ef01761e043c1800701a2006c3248589001e1c2c3f8867f02aa3bcc14680e5004e008c1da89f90029006e03e80f9000e034432980b705de02ec00d80c7005603940b98de31a5e0012015c057001d006e07c807d001e1ce400380d10ca602dc1778121013200e4015801b01ca05cc2c38005008634bc6e385df019612d401380a501821ca40fd8bb8804f01f42c38653090604e41a08d448037180c14584c903f9001e007809f03e601f407c82ef0036031c01780e5000e01f401780e502e6009c177800f0e160104030402f805e009e01380fb09060bbc00d80c7017604e41cc803500662e44072403580fa03e41cc84210cfe3f9c5068a0b1c1e32441c48db51cce443c885824501fe201444d89af13ea3ce2019c00f00ba0082013c07d001e0bbc04d8026805f003c2cc81570041006e0f9807d0206120c04c80dd001e0bbc00d811b005e190c33f8fe7141632449de884f0ec61dd41f287c5152e052a017c07d0036040c24182ef084200bc01981731e160f940a0403381ba003c04c811b159d00be007877500421f14032401b801e057c010400f83e60084007801b005e0bbc03e80f901a219243a28a3d0922017c513401fa70603a40b8961d021201b200dc02100360244007401b804201f407c8483005e0344007814701f61b8417780c50fe21b3c3c38139049a10840198ba51236282c1c983991922254406390cd22c624ec4e6851f003600d403380d9025603f400f4033801e1ecc01940358132020a017c045001f01f407c800f01760bbc0628021006a0ed405880a5005e034420a898513f224ec7338783002900be03e80f90cfe02ec3608103018e018c07d905f0f6600bc07280079d0a34bc003402f80fe17ec017407f80fa19fc3ba8f8d0f1a4ef40708a0b114e0562017c59900c6029408f802f0db605ac09781311caa20d4056876e806b003c177867f006a03442c4813480bf3bcc003403589060bbc007867f018a00d407d8139026a04442c780c701ca03cc0b2805f0a82039a01ac07d01f2120c05d800f0c860bbc33f80c504ce04e409a84211fce165c2ca8a0d1416383c64893bd1cce442c88780bd100a252c44e8251203e0e4406181270069003e07c807d01760bbc062807f012e0344329800f1416277c64880e5010e1d8a007c021001e021c06986e701c9025e03f8097026e008204bc07f050e02c40928097004101fe03e80f9018a02ec36082ef090604e408080d100fe03ec126814f141a282c4ef8e0b11b6324470b87150b16054c3df811680ff034401c807f018d054e03e80bb1cce043a03fc07d01f2194c05d86c100fe56d40a78a0d1416284470588db192226c40878d171266458445e414f80fa03e405d86c12b6a01fc2108f7f25a221b445e88ad12e6043c4ff8e0b11b627542ec8cfc821f01f407c80bb219a443c40241018272120c05d82ef018a040407d824d0222031c08780e502e6351409a8a0d1c1e382c98685db19f9044603e80f9017601fc126842107322c0c48d89411c1e1efc4dc8c91141a4574733910b1efe29da080c07d01f204e424180bb05de0314133810101ca05cc6a28fdd026a283450585931c1e3244733910f2216201445b889d129a0944951930d020e030a080c06f00120492078c28701e2044417e80f6807f192401f884a81d702c48af80eb013a060c3c88101239104662d2811882771b3c05880a51eaa0582099c6cf05361e440998ab1034236240bc40eda70602c407483db02e25642035c06b014203b2080c0e10201042e05281e1056a3bd47aa82d71586067206bc2870162029404d8153024a042c0b382cf04a500be15780d7089e06740ac80e1005d04de14380b1014a05fc0b68e55027504c60528131085e0dba08fc42d0566053a085c11f02b1018e0858153026e018c0ac418381621b543eb844f02c105fe0588287106504ee36e813a80030a5c000417ba33200020bbc2eb0001013e027800082df2764000416d85a2000206bc0d7000105ae0e4800082cf0744000416585720002015c02b00010586154800080c7018c00040ad815a00020afc27f0001056e235800082b30a140004005800a0b220abc81500010556002848882a708bc0004151954600020a7ca150001052e0b280008293482c00041478b6a00020a2c4db000105061e28000827f27ac0004137841a0002098c205000104be19f8000825b3204000412b973e0002094c1af0001049621f8000823f4c54000411b846e000208ccea70001045608f800082273d2c0004111abaa0002087d3fd0001043600283f48217091c0004109a68e0002081d57d000104067c7800081fb4ee400040f7a74a0002079d3f1000103c66ea800081df482400040eda4d60002074ccc900010386079800081bb03c400040d981da0002069cba7000103361b6800081930dcc00040c3800a0e72060c37b0001) (ReplayFast.packedGroup 6 0xbbc24180050cfe3f9c5068a0b1de63244001807d00021b54399809f007e0342002c2ef0906000c03e80010daa1ccc04f805901a203947658d448003000c00080b10016005436a80a5023e10c41e889571eaa2922000c00f00fa03e4004800b016e02ec9bd864313fe27e47798d2f12aa00040688589000e03940b9800501120d748da4007801e01f40038003001602ec3bb80b7002a050c00080d10b121f5c36a84c904aa14fc0ca84ff0eda3b8c06d85390cf201b45df8f5f05be10cc22292130191000603e800f0006001c00580b701764dec4fc89550fae1b5401280e50116006c27f80c70b3e024c2a2800080170044007807d01f2002c17780bb26f619fc4fc801304320342009c07d00060bbc32180b100e603942c780a5134d00460088003000e003c03e80d100160bbc05d8777023e013c06a8653127600f44ff89f9140603940b98ef31a5e314c4d88587160a0bdc43485b909261adc45e8123031623f40ef40118006002c13a80950006001c143800b002a1b54052811f009e04c404080db060620d40f38fb9010a0aac23280bf0ee60f5c008400b8016120c17780bb0026039401380d08027003c03e800301a202ec3bb801501f61b54264893b13fe27e47078c531fce351c14c83990c06031a005c003001e001c03e80f90026120c17780bb0eee005407d86d502721084188801701ca1a3c0058a5925123c2c327864d14161b0c36283ed100a25440ae891f22c9005e00186d50049004e001848305de09d4095801301e2031a009c00304ea04ac03980e5002a004c07d4015800601ec05d801701a2000c007807d002a1f5c04680e5016e00e46f680c6802f000c02a8015800601ec1778017003a034400c807d002a28744fc80b1014a105200ec0170032000c058807301ca007c05d40198906005c05d82ef001e01f4459937a802f0bbc001807d006e039400a8039018e041c00b80d701a2306449d40178006002403e803701ca00e406381070176099c241804b027203442c38017174a28345058ef31a5e236c64889f70bc6423c4b6802d021d005e00780e501a2161c063810701761ef43dd80171c1e34bc46d930d020a2a9c5f74017801e01f407c89ff141a01c200ac00f00fa000c3ba8777025202ea004c70b0007000c010400581ca02ec05b801f0031000e00280c50012005c001800f00fa03e405b80fb049a005406880e502e600740638399020e3a144d98997133634bc4ac8211195e3b7c0c682cb257a043200ec0070d9e1b8407d80b70242026400e80b1014a04b4218811f02a2052403580b301720cbc034845f03c605f200ec07d01a219242c7848302723f7400e88e9029a4ef402989ff0d92264c4d591191de60f4c1158dd6803b03e4007807d1fba0344324877f0efa00bc364815d1a3226844b089071de634bc4d58a032aea2eba00ac00f00fa03e4072858f008e05cc06386431bc20e640838993133634bc4d993bd1dbe26b43bf877d257a0774086884e8007005c062800901f60014015800d016e038c00a8003018d003636780a508623d5408c400380fa003c1cc80b701a2162412684830272003401188e9029a27fc50086c90d8e3bcc7078ea910ce2c0c00e80cf083a000a011c00f01f201f41cc80b70c861b3c12687750efe1df401786c90d8e057401185a51a4604ac25180510e0e13fc10793a713423bcc4fd8866804702dc2c486cf013a05ec381817509d613644a0802907c5005605b80990c060054011879123921e4c07b81e501b203bc0d48527030204aa011c007002a180c04c86cf016e00c4418812b022601e401184a300a2130428686a30b06028406680a307c6060427a806d027a06a2018c8330b4a02740bd80c9095a03da017c00f00fa03e43be877f0eea16243218c7f0632236c3d987b907de26843b5882309fe0a3c30a402b802e1b3c012c06f1c0d005e00380c50012001405d80b50d82005c00cc00f00fa001c07280bb0eee02dc321801b0076031c00c8138802f01f400780f90d8203ec12680b70c864dec054871b13fe03442488e0b01e633f402684b5000e17ec6754009802e1b3c00440239a4604ac3678707172611f412e85f0802f031405d8005002e039405b801f8072031c00dc00f00fa4dec7ad8e84802f03e403e800f0d8202dc32180a90e36034424885990bf601bc2e88fd902b5005605286cf013205440a481450b4a1434028400981360452002c007001e01f407c80c505de1ed405780050cfe190c0de88690eea00843bf877d141a282c50886cf1a5e382c4b089b1009203ec72890c5001203440238177018e03942c7868d228a34640ee86152232296a004c00f01f21ed42c4917d031204341db815d07721b1c97e400580fa03e400780c505de1ed400480d10ca6008400a80e502e636ec0028e511c9a28447798d2f03261dfc4d88de3175d0056007807d000e0a2c00480d10ca6031417787b5015e005472694250cf2106c2108483026603b200ac07d001e001c05786cf0516002406880c505de1ed43ba877f0efa012407d824d002a031c1cc8017023e0e9c01e8133004a066c00f83fb0341005e24181392af50056003828b015e0bbc06281210132005408f8149074e04ca00ac07d001e03e432987b50702120c09c90bd1afe0fbc0478a0d1136383c46f930d014e02aa004c00f000e)) (q (ReplayFast.packedGroup 2 0x378c06380992b8e02ca005c009000e039400280010206031c0838c31083604ea004c00300fa001c00280a501620004085804f0eea1e448e4879302e603b40b880ef083610bc0ce8ef5023a0aac03a8cbf099a2aa44fc893b01a1001e0018005014a02c40008e1f22be01cc09f815102c50016001800100b6) (q (ReplayFast.packedGroup 1 0x1dc8e480b122be02dc00a86d5023e003409683d1061605a4524400785de03e403e80050162029400380e500121a3c2c7800b01a219240aa8ef31a5e) (ReplayFast.packedGroup 0 0x2100060004003800501d6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h48 h52 h53 h58 h59 h61 h64 h91 h96 h100 h112 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2885 u52 52) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z828 65),Z3877,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1512,(R u100 Z2257 100)⟩,⟨⟨(R u71 Z302 71),(R Z3261 u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z985,Z3966,Z985,Z985⟩,(R u65 Z1675 65),(R u48 Z2386 48)⟩,⟨⟨Z478,Z3472,Z478,Z478⟩,⟨(R u71 Z1148 71),Z4046,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1857,(R Z2588 u122 122)⟩,⟨⟨(R Z632 u69 69),Z3690,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u27 Z1333 27),Z4164,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u100 Z2049 100),Z2770⟩⟩,⟨⟨⟨Z35,Z2910,Z35,Z35⟩,⟨Z870,Z3902,Z870,Z870⟩,(R u27 Z1547 27),Z2304⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3320,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3982,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u100 Z1721 100),Z2425⟩,⟨⟨Z527,Z3519,Z527,Z527⟩,⟨(R u96 Z1194 96),Z4083,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1909 6),Z2636⟩,⟨⟨(R u70 Z674 70),Z3737,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1413 96),(R u121 Z2102 121),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3101 u122 122) u123 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3926,Z898,Z898⟩,(R u96 Z1617 96),(R u48 Z2331 48)⟩,⟨⟨(R u65 Z408 65),Z3372,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1063 6),(R Z4006 u53 53),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1774 100),(R u57 Z2490 57)⟩,⟨⟨Z561,Z3574,Z561,Z561⟩,⟨(R u57 Z1234 57),Z4123,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1949 70),(R u100 Z2683 100)⟩,⟨⟨Z709,Z3783,Z709,Z709⟩,(R Z1452 u61 61),Z2147,Z2824⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3209 u122 122) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z948 u91 91),Z3942,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u96 Z1635 96),Z2360⟩,⟨⟨Z448,Z3417,Z448,Z448⟩,⟨(R u70 Z1103 70),Z4026,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1832 100),Z2541⟩,⟨⟨Z599,Z3620,Z599,Z599⟩,⟨(R Z1293 u58 58),(R Z4148 u53 53),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1991 71),Z2736⟩,⟨⟨(R u96 Z768 96),Z3830,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1479 u125 125),(R (R Z2193 u44 44) u59 59),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2889,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z835 65),Z3881,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1517,(R u100 Z2264 100)⟩,⟨⟨(R u71 Z310 71),(R u96 Z3294 96),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z990,(R Z3970 u53 53),Z990,Z990⟩,(R u65 Z1682 65),(R u48 Z2390 48)⟩,⟨⟨Z487,Z3488,Z487,Z487⟩,⟨(R u71 Z1155 71),Z4053,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1881,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z641 6),Z3710,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u27 Z1344 27) u59 59),(R u57 Z2070 57),Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3906,Z876,Z876⟩,(R u27 Z1553 27),Z2311⟩,⟨⟨(R u1 Z373 1),Z3325,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z3988,Z1035,Z1035⟩,Z1727,(R Z2431 u112 112)⟩,⟨⟨Z538,Z3543,Z538,Z538⟩,⟨Z1202,(R Z4087 u60 60),Z1202,Z1202⟩,(R u6 Z1920 6),(R Z2644 u123 123)⟩,⟨⟨Z682,Z3758,Z682,Z682⟩,Z1417,(R u121 Z2109 121),Z2801⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3158,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u27 Z903 27),(R Z3930 u53 53),(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1622 96),Z2335⟩,⟨⟨Z417,Z3378,Z417,Z417⟩,⟨(R u6 Z1073 6),(R Z4010 u60 60),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1780 100),(R u57 Z2503 57)⟩,⟨⟨Z567,Z3579,Z567,Z567⟩,⟨(R u121 Z1252 121),Z4128,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1958,(R u100 Z2687 100)⟩,⟨⟨(R u71 Z721 71),Z3789,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,Z2158,Z2835⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z952,Z3946,Z952,Z952⟩,(R u96 Z1639 96),Z2365⟩,⟨⟨Z454,Z3432,Z454,Z454⟩,⟨(R u7 Z1118 7),Z4030,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1837 100),Z2560⟩,⟨⟨Z609,Z3639,Z609,Z609⟩,⟨Z1300,Z4152,Z1300,Z1300⟩,(R u71 Z1999 71),Z2745⟩,⟨⟨Z792,Z3837,Z792,Z792⟩,Z1487,Z2201,Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2896,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3885,Z847,Z847⟩,(R u96 Z1522 96),Z2276⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3301,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,(R Z3974 u60 60),Z999,Z999⟩,Z1693,Z2396⟩,⟨⟨Z501,Z3500,Z501,Z501⟩,⟨Z1170,(R Z4058 u53 53),Z1170,Z1170⟩,Z1889,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3716,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u27 Z1348 27) u59 59),(R u57 Z2078 57),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2944 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3912,Z884,Z884⟩,(R u96 Z1564 96),Z2320⟩,⟨⟨(R u1 Z385 1),Z3333,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1043,Z3996,Z1043,Z1043⟩,Z1736,(R u48 Z2439 48)⟩,⟨⟨(R Z552 u44 44),Z3550,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1216,Z4114,Z1216,Z1216⟩,(R u6 Z1925 6),Z2675⟩,⟨⟨(R u7 Z694 7),Z3762,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1421,Z2124,Z2805⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3183 u58 58) u61 61),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u27 Z913 27),(R Z3934 u60 60),(R u27 Z913 27),(R u27 Z913 27)⟩,(R u96 Z1626 96),(R u48 Z2340 48)⟩,⟨⟨Z428,Z3385,Z428,Z428⟩,⟨(R u70 Z1086 70),Z4014,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1789,(R u121 Z2522 121)⟩,⟨⟨Z576,Z3591,Z576,Z576⟩,⟨Z1269,Z4133,Z1269,Z1269⟩,(R u7 Z1968 7),Z2691⟩,⟨⟨(R u71 Z729 71),Z3820,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,(R Z2167 u122 122),Z2839⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3236 u59 59) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z974 u52 52),Z3952,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1649 1),(R Z2377 u112 112)⟩,⟨⟨Z463,Z3439,Z463,Z463⟩,⟨(R u7 Z1126 7),Z4037,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1842 100),(R Z2566 u58 58)⟩,⟨⟨Z616,Z3645,Z616,Z616⟩,⟨Z1312,Z4156,Z1312,Z1312⟩,(R u71 Z2004 71),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z802 1),Z3854,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1499,(R Z2217 u123 123),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2906,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3897,Z858,Z858⟩,Z1532,(R Z2300 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3311 u112 112),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z3978,Z1003,Z1003⟩,Z1710,Z2420⟩,⟨⟨(R Z521 u91 91),Z3510,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R Z1189 u32 32),Z4062,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R Z1900 u69 69),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z667 70),Z3722,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1383 27),(R u121 Z2093 121),Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3097,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3920,Z894,Z894⟩,Z1576,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3341,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z4002,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1763,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z556,Z3568,Z556,Z556⟩,⟨(R u57 Z1226 57),Z4119,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1941 70),(R u100 Z2679 100)⟩,⟨⟨(R u7 Z701 7),Z3776,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1434,(R (R Z2140 u44 44) u58 58),Z2813⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3204,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z928,Z3938,Z928,Z928⟩,(R u96 Z1630 96),(R u48 Z2345 48)⟩,⟨⟨Z437,Z3403,Z437,Z437⟩,⟨(R u70 Z1095 70),Z4021,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1828 100),(R u121 Z2529 121)⟩,⟨⟨Z580,Z3602,Z580,Z580⟩,⟨Z1280,(R Z4137 u60 60),Z1280,Z1280⟩,(R u7 Z1976 7),Z2727⟩,⟨⟨Z739,Z3826,Z739,Z739⟩,Z1471,Z2181,Z2844⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3257,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z978,Z3960,Z978,Z978⟩,(R u1 Z1656 1),Z2382⟩,⟨⟨Z472,Z3446,Z472,Z472⟩,⟨Z1132,Z4042,Z1132,Z1132⟩,(R u100 Z1849 100),Z2579⟩,⟨⟨Z625,Z3665,Z625,Z625⟩,⟨(R Z1320 u122 122),(R Z4160 u53 53),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u48 Z2025 48),Z2765⟩,⟨⟨Z814,Z3873,Z814,Z814⟩,(R u96 Z1508 96),(R Z2222 u123 123),(R (R Z2881 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2886,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z830 65),Z3878,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,(R u100 Z2258 100)⟩,⟨⟨(R u71 Z303 71),(R (R Z3263 u123 123) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z986,Z3967,Z986,Z986⟩,(R u65 Z1676 65),(R u48 Z2387 48)⟩,⟨⟨(R u27 Z480 27),Z3475,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1150 71),Z4047,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1875 u5 5) u53 53),(R Z2589 u122 122)⟩,⟨⟨Z633,Z3696,Z633,Z633⟩,⟨(R u27 Z1334 27),(R Z4165 u60 60),(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R Z2061 u112 112),Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2911,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3903,Z872,Z872⟩,Z1549,Z2306⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3321,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3983,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u100 Z1722 100),Z2427⟩,⟨⟨Z528,Z3521,Z528,Z528⟩,⟨Z1196,Z4084,Z1196,Z1196⟩,(R u6 Z1912 6),Z2639⟩,⟨⟨(R u70 Z676 70),Z3739,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1414 96),(R u121 Z2104 121),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3102 u122 122) u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z899,Z3927,Z899,Z899⟩,(R u96 Z1618 96),(R u48 Z2332 48)⟩,⟨⟨(R u65 Z409 65),Z3373,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1067 6),Z4007,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1775 100),(R u57 Z2496 57)⟩,⟨⟨Z563,Z3575,Z563,Z563⟩,⟨(R u57 Z1235 57),Z4125,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1950 70),Z2684⟩,⟨⟨(R u71 Z714 71),Z3784,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1453 u61 61),Z2150,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3210 u122 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z949 u91 91),Z3943,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u96 Z1636 96),Z2361⟩,⟨⟨Z450,Z3424,Z450,Z450⟩,⟨Z1105,(R Z4027 u53 53),Z1105,Z1105⟩,(R u100 Z1833 100),Z2547⟩,⟨⟨(R Z601 u5 5),Z3632,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1294 u58 58),Z4149,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1993 71),Z2738⟩,⟨⟨(R u96 Z771 96),Z3831,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1480 u125 125),(R (R Z2194 u44 44) u59 59),Z2850⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2890,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z837 65),Z3882,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1518 96),Z2265⟩,⟨⟨(R u71 Z311 71),Z3295,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z991,Z3971,Z991,Z991⟩,(R u65 Z1684 65),(R u48 Z2392 48)⟩,⟨⟨(R u27 Z490 27),Z3491,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1156 71),Z4054,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1883,Z2594⟩,⟨⟨(R u6 Z644 6),Z3712,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u27 Z1345 27) u59 59),(R u57 Z2072 57),Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3907,Z878,Z878⟩,(R Z1558 u32 32),Z2313⟩,⟨⟨(R u1 Z376 1),Z3327,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z3993,Z1037,Z1037⟩,(R u100 Z1730 100),(R Z2432 u112 112)⟩,⟨⟨Z539,Z3545,Z539,Z539⟩,⟨(R u96 Z1204 96),Z4088,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u6 Z1921 6),(R Z2645 u123 123)⟩,⟨⟨Z686,Z3759,Z686,Z686⟩,(R u96 Z1418 96),Z2112,Z2802⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z905,Z3931,Z905,Z905⟩,(R u96 Z1623 96),Z2336⟩,⟨⟨Z421,Z3380,Z421,Z421⟩,⟨(R u6 Z1074 6),Z4011,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1783,(R Z2511 u53 53)⟩,⟨⟨Z569,Z3582,Z569,Z569⟩,⟨(R u121 Z1260 121),(R Z4129 u60 60),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1962 7),Z2688⟩,⟨⟨(R u71 Z723 71),Z3792,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,Z2161,Z2836⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z953,Z3947,Z953,Z953⟩,Z1640,Z2372⟩,⟨⟨Z457,Z3433,Z457,Z457⟩,⟨(R u7 Z1120 7),Z4031,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1839 100),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z610,Z3641,Z610,Z610⟩,⟨Z1301,(R Z4153 u53 53),Z1301,Z1301⟩,(R u71 Z2000 71),(R Z2747 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3839,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,Z2203,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2898,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3886,Z849,Z849⟩,(R u96 Z1523 96),Z2283⟩,⟨⟨Z315,(R u96 Z3303 96),Z315,Z315⟩,⟨Z1000,Z3975,Z1000,Z1000⟩,Z1698,Z2399⟩,⟨⟨Z504,Z3501,Z504,Z504⟩,⟨Z1176,Z4059,Z1176,Z1176⟩,Z1890,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3718,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1375,(R u57 Z2080 57),Z2786⟩⟩,⟨⟨⟨Z88,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z88,Z88⟩,⟨Z886,Z3917,Z886,Z886⟩,(R u96 Z1569 96),(R Z2323 u125 125)⟩,⟨⟨(R u1 Z386 1),Z3335,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1045,Z3997,Z1045,Z1045⟩,Z1744,(R u48 Z2450 48)⟩,⟨⟨(R Z553 u44 44),Z3563,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4116,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1935 70),(R u100 Z2676 100)⟩,⟨⟨(R u7 Z695 7),Z3763,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1425 u91 91),Z2126,Z2806⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3184 u58 58) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z916 27),Z3935,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u96 Z1627 96),(R u48 Z2341 48)⟩,⟨⟨Z431,Z3386,Z431,Z431⟩,⟨(R u70 Z1089 70),Z4015,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1798,(R u121 Z2523 121)⟩,⟨⟨Z577,Z3593,Z577,Z577⟩,⟨Z1274,Z4134,Z1274,Z1274⟩,(R u7 Z1971 7),(R u100 Z2692 100)⟩,⟨⟨(R u71 Z730 71),Z3823,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1465,(R Z2168 u122 122),Z2840⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3237 u59 59) u61 61),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z975 u52 52),Z3957,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1650 1),(R Z2378 u112 112)⟩,⟨⟨Z466,Z3441,Z466,Z466⟩,⟨(R u7 Z1127 7),Z4038,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1846 100),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z618,Z3651,Z618,Z618⟩,⟨(R Z1317 u122 122),Z4157,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2005,(R Z2752 u125 125)⟩,⟨⟨(R u1 Z806 1),Z3861,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1500,(R Z2219 u123 123),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2907,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3898,Z860,Z860⟩,Z1534,(R Z2301 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3317,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z3979,Z1004,Z1004⟩,(R Z1715 u36 36),Z2421⟩,⟨⟨(R Z524 u91 91),Z3512,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1190,Z4079,Z1190,Z1190⟩,(R Z1901 u69 69),Z2621⟩,⟨⟨(R u70 Z668 70),Z3724,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,(R u121 Z2096 121),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3098,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z3921,Z895,Z895⟩,(R Z1586 u91 91),(R Z2328 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3351,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1054 u69 69),Z4003,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1768 u36 36),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z557,Z3569,Z557,Z557⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4120 u60 60),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1944 70),Z2680⟩,⟨⟨(R u7 Z703 7),Z3778,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1440,(R (R Z2141 u44 44) u58 58),Z2814⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3205 u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z931,Z3939,Z931,Z931⟩,(R u96 Z1632 96),Z2346⟩,⟨⟨Z440,Z3410,Z440,Z440⟩,⟨(R u70 Z1099 70),Z4022,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1829 100),(R u121 Z2531 121)⟩,⟨⟨Z586,Z3603,Z586,Z586⟩,⟨Z1281,Z4138,Z1281,Z1281⟩,(R u7 Z1977 7),Z2729⟩,⟨⟨(R u48 Z746 48),Z3827,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1476 u125 125),Z2185,Z2845⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3258 u123 123) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z979,Z3961,Z979,Z979⟩,(R u1 Z1659 1),(R u48 Z2383 48)⟩,⟨⟨Z473,Z3463,Z473,Z473⟩,⟨(R u71 Z1139 71),(R Z4043 u53 53),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1850 100),Z2580⟩,⟨⟨(R Z627 u69 69),Z3666,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1321 u122 122),(R Z4161 u53 53),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z2034 u36 36),Z2766⟩,⟨⟨(R u65 Z821 65),Z3874,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1509 96),(R u100 Z2251 100),(R Z2882 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2887,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z832 65),Z3879,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1514,Z2259⟩,⟨⟨(R u71 Z308 71),Z3291,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z988,Z3968,Z988,Z988⟩,(R u65 Z1679 65),(R u48 Z2388 48)⟩,⟨⟨Z481,Z3479,Z481,Z481⟩,⟨(R u71 Z1152 71),Z4049,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1879,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3707,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1336 27),(R Z4166 u60 60),(R u27 Z1336 27),(R u27 Z1336 27)⟩,Z2064,(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3904,Z873,Z873⟩,Z1550,Z2307⟩,⟨⟨Z368,Z3323,Z368,Z368⟩,⟨Z1032,Z3984,Z1032,Z1032⟩,Z1724,(R Z2429 u112 112)⟩,⟨⟨Z529,Z3522,Z529,Z529⟩,⟨(R u96 Z1198 96),(R Z4085 u53 53),(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u6 Z1915 6),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3749,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,(R u121 Z2106 121),Z2797⟩⟩,⟨⟨⟨Z141,(R Z3103 u123 123),Z141,Z141⟩,⟨(R u27 Z900 27),Z3928,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1620 96),(R u48 Z2333 48)⟩,⟨⟨(R u65 Z411 65),Z3375,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1069 6),Z4008,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1777 100),(R u57 Z2497 57)⟩,⟨⟨Z565,Z3577,Z565,Z565⟩,⟨(R u121 Z1249 121),Z4126,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1951 70),(R u100 Z2685 100)⟩,⟨⟨(R u71 Z717 71),Z3786,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1454 u61 61),Z2154,Z2833⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3211,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z950 u91 91),Z3944,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u96 Z1637 96),Z2362⟩,⟨⟨Z451,Z3425,Z451,Z451⟩,⟨Z1110,Z4028,Z1110,Z1110⟩,(R u100 Z1834 100),Z2548⟩,⟨⟨(R Z602 u5 5),Z3633,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1295 u58 58),(R Z4150 u60 60),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1994 71),Z2739⟩,⟨⟨(R u96 Z777 96),Z3833,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1481,(R (R Z2195 u44 44) u59 59),Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2892,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z840,Z3883,Z840,Z840⟩,(R u96 Z1519 96),(R u100 Z2269 100)⟩,⟨⟨(R u71 Z312 71),(R u96 Z3297 96),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z992,Z3972,Z992,Z992⟩,(R u65 Z1685 65),Z2393⟩,⟨⟨(R u27 Z493 27),Z3495,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1158,Z4056,Z1158,Z1158⟩,Z1884,Z2606⟩,⟨⟨(R u6 Z647 6),Z3713,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u27 Z1346 27) u59 59),(R u57 Z2074 57),Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z2942 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3908,Z880,Z880⟩,(R u96 Z1562 96),Z2315⟩,⟨⟨(R u1 Z377 1),Z3328,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,Z3994,Z1039,Z1039⟩,(R u100 Z1731 100),(R Z2433 u112 112)⟩,⟨⟨(R Z550 u44 44),Z3546,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u96 Z1207 96),Z4089,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u6 Z1923 6),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z688 7),Z3760,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1419 96),Z2117,Z2803⟩⟩,⟨⟨⟨Z188,(R (R (R Z3180 u58 58) u61 61) u64 64),Z188,Z188⟩,⟨(R u27 Z907 27),Z3932,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1624 96),Z2337⟩,⟨⟨Z424,Z3382,Z424,Z424⟩,⟨(R u6 Z1076 6),Z4012,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1784,(R u121 Z2516 121)⟩,⟨⟨Z574,Z3586,Z574,Z574⟩,⟨(R u121 Z1261 121),Z4130,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1965 7),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z726 71),Z3816,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1459,(R Z2164 u122 122),Z2837⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z954,Z3948,Z954,Z954⟩,(R u1 Z1644 1),Z2374⟩,⟨⟨Z459,Z3434,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4032,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1840 100),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z612,Z3642,Z612,Z612⟩,⟨Z1303,Z4154,Z1303,Z1303⟩,(R u71 Z2002 71),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z798 1),Z3840,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,Z2211,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2899,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3895,Z854,Z854⟩,Z1525,(R Z2297 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u96 Z3305 96),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z3976,Z1001,Z1001⟩,Z1699,Z2401⟩,⟨⟨Z507,Z3508,Z507,Z507⟩,⟨(R Z1184 u32 32),(R Z4060 u60 60),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1892,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3719,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1377 27),(R u57 Z2081 57),Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3095,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3918,Z889,Z889⟩,(R u96 Z1570 96),(R Z2325 u125 125)⟩,⟨⟨Z391,Z3337,Z391,Z391⟩,⟨Z1048,Z3998,Z1048,Z1048⟩,Z1746,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z554,Z3564,Z554,Z554⟩,⟨(R u57 Z1223 57),Z4117,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1938 70),Z2677⟩,⟨⟨(R u7 Z697 7),Z3767,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,Z2135,Z2811⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3198,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z921,Z3936,Z921,Z921⟩,(R u96 Z1628 96),(R u48 Z2342 48)⟩,⟨⟨Z433,Z3388,Z433,Z433⟩,⟨(R u70 Z1091 70),Z4016,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1826 100),(R u121 Z2525 121)⟩,⟨⟨Z578,Z3596,Z578,Z578⟩,⟨Z1275,(R Z4135 u53 53),Z1275,Z1275⟩,(R u7 Z1973 7),(R u100 Z2693 100)⟩,⟨⟨(R u71 Z732 71),Z3824,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1466,(R Z2169 u122 122),Z2841⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3245,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z976 u52 52),Z3958,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1653 1),(R Z2379 u112 112)⟩,⟨⟨Z468,Z3443,Z468,Z468⟩,⟨(R u7 Z1129 7),Z4039,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1847 100),Z2568⟩,⟨⟨Z619,Z3661,Z619,Z619⟩,⟨(R Z1318 u122 122),(R Z4158 u53 53),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2011,Z2753⟩,⟨⟨(R u1 Z808 1),Z3866,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1502 u32 32),(R Z2220 u123 123),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2908,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3900,Z863,Z863⟩,(R u27 Z1545 27),(R Z2302 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3318,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1006,Z3980,Z1006,Z1006⟩,(R Z1716 u36 36),Z2422⟩,⟨⟨(R Z525 u91 91),Z3515,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u96 Z1191 96),Z4080,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R Z1902 u69 69),Z2626⟩,⟨⟨(R u70 Z670 70),Z3733,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1401 u32 32) u60 60),(R u121 Z2098 121),Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3099 u122 122) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3922,Z896,Z896⟩,(R u96 Z1614 96),Z2329⟩,⟨⟨(R u65 Z403 65),Z3352,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1056 u69 69),Z4004,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1769 u36 36),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z558,Z3570,Z558,Z558⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4121,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1946 70),(R u100 Z2681 100)⟩,⟨⟨(R u7 Z704 7),Z3780,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1450 u61 61),(R Z2142 u58 58),Z2815⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3206 u122 122) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z937,Z3940,Z937,Z937⟩,(R u96 Z1633 96),Z2348⟩,⟨⟨Z442,Z3412,Z442,Z442⟩,⟨(R u70 Z1100 70),Z4023,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1830 100),(R u121 Z2532 121)⟩,⟨⟨Z590,Z3610,Z590,Z590⟩,⟨(R Z1291 u58 58),Z4139,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1978 7),Z2730⟩,⟨⟨(R u48 Z752 48),Z3828,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1477 u125 125),Z2188,Z2846⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3259 u123 123) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z980,Z3962,Z980,Z980⟩,(R u65 Z1670 65),(R u48 Z2384 48)⟩,⟨⟨Z474,Z3469,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4044,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1851 100),Z2583⟩,⟨⟨(R Z628 u69 69),Z3670,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1325 27),(R Z4162 u60 60),(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R u100 Z2038 100),Z2767⟩,⟨⟨(R u65 Z824 65),Z3875,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1510 96),Z2252,(R Z2883 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2888,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z834 65),Z3880,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1516,(R u100 Z2263 100)⟩,⟨⟨(R u71 Z309 71),Z3292,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z989,(R Z3969 u53 53),Z989,Z989⟩,(R u65 Z1681 65),(R u48 Z2389 48)⟩,⟨⟨(R u27 Z484 27),Z3483,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1153 71),Z4052,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,(R Z2592 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3708,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1339 27),Z4167,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u57 Z2067 57),Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3905,Z875,Z875⟩,(R u27 Z1552 27),Z2309⟩,⟨⟨(R u1 Z370 1),Z3324,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z3987,Z1034,Z1034⟩,Z1725,(R Z2430 u112 112)⟩,⟨⟨Z533,Z3524,Z533,Z533⟩,⟨(R u96 Z1200 96),Z4086,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1918 6),(R Z2642 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3756,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,(R u121 Z2107 121),Z2800⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3104 u122 122),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z902,(R Z3929 u53 53),Z902,Z902⟩,(R u96 Z1621 96),Z2334⟩,⟨⟨(R u65 Z412 65),Z3376,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1071 6),(R Z4009 u60 60),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1778 100),(R u57 Z2502 57)⟩,⟨⟨Z566,Z3578,Z566,Z566⟩,⟨(R u121 Z1251 121),(R Z4127 u53 53),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1952,Z2686⟩,⟨⟨(R u71 Z720 71),Z3787,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1455,Z2156,Z2834⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3231,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z951,Z3945,Z951,Z951⟩,(R u96 Z1638 96),Z2363⟩,⟨⟨Z453,Z3427,Z453,Z453⟩,⟨(R u7 Z1116 7),(R Z4029 u60 60),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1836 100),Z2551⟩,⟨⟨(R Z604 u5 5),Z3635,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1298,Z4151,Z1298,Z1298⟩,(R u71 Z1997 71),Z2742⟩,⟨⟨(R Z787 u112 112),Z3835,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1486,(R Z2196 u59 59),Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2893,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3884,Z845,Z845⟩,(R u96 Z1520 96),(R Z2272 u112 112)⟩,⟨⟨(R u71 Z313 71),(R u96 Z3299 96),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,(R Z3973 u60 60),Z998,Z998⟩,Z1687,Z2394⟩,⟨⟨Z496,Z3498,Z496,Z496⟩,⟨Z1163,Z4057,Z1163,Z1163⟩,Z1886,Z2613⟩,⟨⟨(R u6 Z650 6),Z3715,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u27 Z1347 27) u59 59),(R u57 Z2076 57),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z2943 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3911,Z882,Z882⟩,(R u96 Z1563 96),Z2317⟩,⟨⟨(R u1 Z379 1),Z3331,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z3995,Z1041,Z1041⟩,(R u100 Z1733 100),(R u48 Z2437 48)⟩,⟨⟨(R Z551 u44 44),Z3547,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1212,Z4113,Z1212,Z1212⟩,(R u6 Z1924 6),Z2674⟩,⟨⟨(R u7 Z691 7),Z3761,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1420 96),Z2122,Z2804⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z911,(R Z3933 u60 60),Z911,Z911⟩,(R u96 Z1625 96),Z2339⟩,⟨⟨Z425,Z3384,Z425,Z425⟩,⟨(R u6 Z1077 6),Z4013,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1786,(R u121 Z2519 121)⟩,⟨⟨Z575,Z3589,Z575,Z575⟩,⟨(R Z1263 u91 91),Z4131,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1967 7),(R u100 Z2690 100)⟩,⟨⟨(R u71 Z727 71),Z3817,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,(R Z2166 u122 122),Z2838⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3235 u61 61) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z973 u52 52),Z3951,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1647 1),(R Z2376 u112 112)⟩,⟨⟨Z460,Z3437,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4034,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1841 100),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z613,Z3644,Z613,Z613⟩,⟨Z1307,(R Z4155 u60 60),Z1307,Z1307⟩,(R u71 Z2003 71),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z800 1),Z3841,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1491,Z2214,Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2903,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3896,Z856,Z856⟩,Z1526,(R Z2299 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u96 Z3308 96),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z3977,Z1002,Z1002⟩,Z1701,Z2419⟩,⟨⟨Z513,Z3509,Z513,Z513⟩,⟨(R Z1187 u32 32),Z4061,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1895,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3721,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1378 27),(R u57 Z2083 57),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3096,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3919,Z892,Z892⟩,Z1575,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3339,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z4001,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1760,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z555,Z3566,Z555,Z555⟩,⟨(R u57 Z1225 57),(R Z4118 u53 53),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1940 70),Z2678⟩,⟨⟨(R u7 Z700 7),Z3775,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1431,(R (R Z2138 u44 44) u58 58),Z2812⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3200,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z925,Z3937,Z925,Z925⟩,(R u96 Z1629 96),(R u48 Z2343 48)⟩,⟨⟨Z434,Z3390,Z434,Z434⟩,⟨(R u70 Z1093 70),Z4018,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1827 100),(R u121 Z2528 121)⟩,⟨⟨Z579,Z3598,Z579,Z579⟩,⟨Z1277,Z4136,Z1277,Z1277⟩,(R u7 Z1974 7),Z2695⟩,⟨⟨Z735,Z3825,Z735,Z735⟩,Z1468,Z2170,Z2843⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3247,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z977 u52 52),Z3959,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1655 1),(R Z2381 u112 112)⟩,⟨⟨Z469,Z3445,Z469,Z469⟩,⟨(R u7 Z1130 7),Z4041,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1848 100),Z2570⟩,⟨⟨Z622,Z3663,Z622,Z622⟩,⟨(R Z1319 u122 122),(R (R Z4159 u53 53) u60 60),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u48 Z2019 48),Z2764⟩,⟨⟨(R u1 Z811 1),Z3868,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1505 u32 32),(R Z2221 u123 123),(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3901,Z868,Z868⟩,(R u27 Z1546 27),Z2303⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3319,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1009,Z3981,Z1009,Z1009⟩,(R u100 Z1720 100),Z2424⟩,⟨⟨(R Z526 u91 91),Z3517,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1193,Z4081,Z1193,Z1193⟩,Z1905,Z2627⟩,⟨⟨(R u70 Z673 70),Z3735,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1412 96),(R u121 Z2100 121),Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3100 u122 122) u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z3925,Z897,Z897⟩,(R u96 Z1616 96),(R u48 Z2330 48)⟩,⟨⟨(R u65 Z405 65),Z3353,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,(R Z4005 u53 53),Z1057,Z1057⟩,(R u100 Z1773 100),Z2488⟩,⟨⟨Z560,Z3572,Z560,Z560⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4122,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1947 70),Z2682⟩,⟨⟨(R u7 Z706 7),Z3782,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1451 u61 61),(R (R Z2143 u44 44) u58 58),Z2823⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3207 u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z945 u91 91),Z3941,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u96 Z1634 96),Z2354⟩,⟨⟨Z443,Z3415,Z443,Z443⟩,⟨(R u70 Z1102 70),Z4025,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1831 100),Z2537⟩,⟨⟨Z596,Z3613,Z596,Z596⟩,⟨(R Z1292 u58 58),Z4147,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1988 71),Z2733⟩,⟨⟨(R Z760 u32 32),Z3829,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1478 u125 125),(R (R Z2191 u44 44) u59 59),Z2847⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3260 u123 123) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z981,Z3965,Z981,Z981⟩,(R u65 Z1673 65),(R u48 Z2385 48)⟩,⟨⟨(R u27 Z477 27),Z3470,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1146 71),(R Z4045 u60 60),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,Z2586⟩,⟨⟨(R Z631 u69 69),Z3689,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u27 Z1328 27),Z4163,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u100 Z2043 100),Z2768⟩,⟨⟨(R u65 Z826 65),Z3876,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1511 96),Z2253,(R (R Z2884 u52 52) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)

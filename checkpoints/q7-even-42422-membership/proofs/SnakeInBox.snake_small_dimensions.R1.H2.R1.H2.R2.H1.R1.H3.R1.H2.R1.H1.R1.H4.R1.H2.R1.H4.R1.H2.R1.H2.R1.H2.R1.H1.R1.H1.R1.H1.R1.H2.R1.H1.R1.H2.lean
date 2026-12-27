import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit000356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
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
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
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
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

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
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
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
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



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
private def s700650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7449976939) (lf 57349) (lf 57349)) (node (lf 31337759285257) (lf 3211543) (lf 31337759285257) (lf 31337759285257)) (lf 7852171301) (lf 122609439694991)) (node (node (lf 22541666164741) (lf 140203773485263) (lf 22541666164741) (lf 22541666164741)) (node (lf 1288081172219478030) (lf 3473719) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 16845889723) (lf 14295802005)) (node (node (lf 42334217707533) (lf 135256306548920) (lf 42334217707533) (lf 42334217707533)) (node (lf 10920940888539839889416) (lf 3277145) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 112713432342661) (lf 104576584825608357357895706)) (node (node (lf 149534722326536) (lf 140204310257855) (lf 149534722326536) (lf 149534722326536)) (node (lf 96768634470564) (lf 3342711) (lf 96768634470564) (lf 96768634470564)) (lf 58829040082955) (lf 70925010313305))) (node (node (node (lf 2483200005) (lf 15772246187) (lf 2483200005) (lf 2483200005)) (node (lf 7969822186296669536392) (lf 3473693) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228309015) (lf 123709085573321)) (node (node (lf 110510650499205) (lf 13577380161132323242088) (lf 110510650499205) (lf 110510650499205)) (node (lf 10773348927599102173188) (lf 3473729) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 8389107741) (lf 14967054551)) (node (node (lf 86321394720901) (lf 13946306040904549089338) (lf 86321394720901) (lf 86321394720901)) (node (lf 792726454291169416) (lf 3490145) (lf 792726454291169416) (lf 792726454291169416)) (lf 12027736550504451858438) (lf 68725718556701)) (node (node (lf 15944596496389) (lf 14167680482238421401696) (lf 15944596496389) (lf 15944596496389)) (node (lf 11142328850567594819598) (lf 3359103) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 42336231399437) (lf 1892581))) (node (node (node (lf 1006706695) (lf 59930162339885) (lf 1006706695) (lf 1006706695)) (node (lf 15944730714125) (lf 3309863) (lf 15944730714125) (lf 15944730714125)) (lf 9076653869361651826838) (lf 8855446076609906966728)) (node (node (lf 2885787659) (lf 1675407238955171892) (lf 2885787659) (lf 2885787659)) (node (lf 30239321546759) (lf 3457353) (lf 30239321546759) (lf 30239321546759)) (lf 4228341807) (lf 53332287332377)) (node (node (lf 25839664226315) (lf 68726792364093) (lf 25839664226315) (lf 25839664226315)) (node (lf 10994736881380184383498) (lf 3260777) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 48933166964805) (lf 1135030266232471708)) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526761) (lf 1425454) (lf 97318524526761) (lf 97318524526761)) (lf 121510062301325) (lf 16443547845))) (node (node (node (lf 11208351879) (lf 69826438324271) (lf 11208351879) (lf 11208351879)) (node (lf 990878240020267148) (lf 3522861) (lf 990878240020267148) (lf 990878240020267148)) (lf 12416524441) (lf 5973385237)) (node (node (lf 11476885643) (lf 1684415537855905846) (lf 11476885643) (lf 11476885643)) (node (lf 127005875298439) (lf 3457359) (lf 127005875298439) (lf 127005875298439)) (lf 1441222253663977528) (lf 14564368537)) (node (node (lf 96216999387275) (lf 69827243663455) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538124898317) (lf 3441009) (lf 33538124898317) (lf 33538124898317)) (lf 110514274869385) (lf 6376054863)) (node (node (lf 3691175943) (lf 3260685) (lf 3691175943) (lf 3691175943)) (lf 483381) (lf 12322920488879339946054) (lf 16040911047)))) (node (node (node (node (lf 1106053) (lf 8255299691) (lf 1106053) (lf 1106053)) (node (lf 10330428896601853558792) (lf 3326231) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12416622741) (lf 131405532684431)) (node (node (lf 40133852274697) (lf 140203773452463) (lf 40133852274697) (lf 40133852274697)) (node (lf 10551960982613441822734) (lf 3277113) (lf 10551960982613441822734) (lf 10551960982613441822734)) (lf 1126004372998013082) (lf 6376071255)) (node (node (lf 42334217805837) (lf 69827377979499) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318121824421) (lf 3391835) (lf 97318121824421) (lf 97318121824421)) (lf 125908377247941) (lf 53332555816989)) (node (node (lf 114910844559503) (lf 1148555359906676926) (lf 114910844559503) (lf 114910844559503)) (node (lf 96768634421388) (lf 3195259) (lf 96768634421388) (lf 96768634421388)) (lf 12175328519692063694858) (lf 1585337444088922204))) (node (node (node (lf 9463472261) (lf 62129722712109) (lf 9463472261) (lf 9463472261)) (node (lf 1946378251) (lf 3408159) (lf 1946378251) (lf 1946378251)) (lf 7986405399) (lf 123709085573265)) (node (node (lf 92919001391241) (lf 1657395039200706664) (lf 92919001391241) (lf 92919001391241)) (node (lf 125905692598437) (lf 3178821) (lf 125905692598437) (lf 125905692598437)) (lf 68723570745373) (lf 14967038151)) (node (node (lf 112710479126669) (lf 140204578791611) (lf 112710479126669) (lf 112710479126669)) (node (lf 1400875) (lf 3195235) (lf 1400875) (lf 1400875)) (lf 113812943986823) (lf 123709890928845)) (node (node (lf 46730922074117) (lf 3219847) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015105904807) (lf 3506559) (lf 105015105904807) (lf 105015105904807)) (lf 59929625468997) (lf 1876069))) (node (node (node (lf 1543626759) (lf 110016824868412175078228012) (lf 1543626759) (lf 1543626759)) (node (lf 51129237069837) (lf 3457321) (lf 51129237069837) (lf 51129237069837)) (lf 31339772715033) (lf 8855446076609906933904)) (node (node (lf 5033287691) (lf 16980549813) (lf 5033287691) (lf 5033287691)) (node (lf 56628003266567) (lf 3260747) (lf 56628003266567) (lf 56628003266567)) (lf 69823216672815) (lf 12691760790363645214744)) (node (node (lf 43431850270727) (lf 114852675792889672121417788) (lf 43431850270727) (lf 43431850270727)) (node (lf 129204361732267) (lf 3391851) (lf 129204361732267) (lf 129204361732267)) (lf 48933166964745) (lf 69825498701915)) (node (node (lf 99516339626117) (lf 3547567) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030849705) (lf 1835104) (lf 132503030849705) (lf 132503030849705)) (lf 936861435992506508) (lf 1892455))) (node (node (node (lf 13356032135) (lf 61029808201775) (lf 13356032135) (lf 13356032135)) (node (lf 120956816359564) (lf 3457327) (lf 120956816359564) (lf 120956816359564)) (lf 4094124075) (lf 7852433477)) (node (node (lf 1155085) (lf 17114783927) (lf 1155085) (lf 1155085)) (node (lf 1035927981531652230) (lf 3195219) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 175930450870328) (lf 14564270233)) (node (node (lf 113811198713999) (lf 115457138711704186634747998) (lf 113811198713999) (lf 113811198713999)) (node (lf 59927477723173) (lf 3539313) (lf 59927477723173) (lf 59927477723173)) (lf 972891882211819716) (lf 123710025162959)) (node (node (lf 118207768879239) (lf 3408145) (lf 118207768879239) (lf 118207768879239)) (lf 1532085) (lf 12322920488879339913230) (lf 15503777959)))) (node (node (node (node (lf 1089541) (lf 8255266859) (lf 1089541) (lf 1089541)) (node (lf 10330573028832560971784) (lf 3473689) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 16443154581) (lf 8781587041621250719886)) (node (node (lf 84122371432583) (lf 8855513644349823500462) (lf 84122371432583) (lf 84122371432583)) (node (lf 55528357437477) (lf 3506491) (lf 55528357437477) (lf 55528357437477)) (lf 33539064438813) (lf 52232775720983)) (node (node (lf 81000834017453136196747268) (lf 68727732002875) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318121824393) (lf 3211615) (lf 97318121824393) (lf 97318121824393)) (lf 1026932878649892996) (lf 53332555767885)) (node (node (lf 114910844559497) (lf 8658083965) (lf 114910844559497) (lf 114910844559497)) (node (lf 61027123585067) (lf 3309947) (lf 61027123585067) (lf 61027123585067)) (lf 129206509461643) (lf 123709958095064))) (node (node (node (lf 10000375941) (lf 68727060930661) (lf 10000375941) (lf 10000375941)) (node (lf 3959644171) (lf 3522847) (lf 3959644171) (lf 3959644171)) (lf 12416639127) (lf 114912724066449)) (node (node (lf 6198790635083801870468) (lf 132507124760752) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125906229502117) (lf 3162439) (lf 125906229502117) (lf 125906229502117)) (lf 516155) (lf 14430036119)) (node (node (lf 112711552835717) (lf 68727732084829) (lf 112711552835717) (lf 112711552835717)) (node (lf 32438613270539) (lf 3342691) (lf 32438613270539) (lf 32438613270539)) (lf 127008023109831) (lf 123709890863261)) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015105872015) (lf 3277185) (lf 105015105872015) (lf 105015105872015)) (lf 12249124504285601153092) (lf 7047258149))) (node (node (node (lf 4764917767) (lf 62129856929839) (lf 4764917767) (lf 4764917767)) (node (lf 51131384569877) (lf 3244331) (lf 51131384569877) (lf 51131384569877)) (lf 3825541145) (lf 745559)) (node (node (lf 80396297311661228071944203) (lf 139104664330421) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 96218610196615) (lf 3391821) (lf 96218610196615) (lf 96218610196615)) (lf 140200551833775) (lf 14564384969)) (node (node (lf 3154239499) (lf 139105000128732) (lf 3154239499) (lf 3154239499)) (node (lf 102816082649227) (lf 3260781) (lf 102816082649227) (lf 102816082649227)) (lf 57729259970569) (lf 6510338135)) (node (node (lf 954862087519273109) (lf 3457287) (lf 954862087519273109) (lf 954862087519273109)) (lf 132503030833297) (lf 1695823) (lf 7047274535))) (node (node (node (lf 22541129293831) (lf 132507192090831) (lf 22541129293831) (lf 22541129293831)) (node (lf 4228079631) (lf 3195187) (lf 4228079631) (lf 4228079631)) (lf 4228341787) (lf 14832836821)) (node (node (lf 24740957888523) (lf 140204310323383) (lf 24740957888523) (lf 24740957888523)) (node (lf 57728185999399) (lf 3342675) (lf 57728185999399) (lf 57728185999399)) (lf 42336097181701) (lf 8255152219)) (node (node (lf 927837190347636870) (lf 115457138711701987074490430) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11068532857727317475340) (lf 3309941) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 972891882211819656) (lf 123160269340878)) (node (node (lf 117659959222406) (lf 3522833) (lf 117659959222406) (lf 117659959222406)) (lf 4094107701) (lf 131405666967755) (lf 57731273269289)))) (node (node (node (node (lf 4630585349) (lf 16040943819) (lf 4630585349) (lf 4630585349)) (node (lf 119309428007049) (lf 3293467) (lf 119309428007049) (lf 119309428007049)) (lf 3825655847) (lf 114912858317001)) (node (node (lf 110511187370119) (lf 70926084202605) (lf 110511187370119) (lf 110511187370119)) (node (lf 55528894341157) (lf 3350935) (lf 55528894341157) (lf 55528894341157)) (lf 4094074909) (lf 7986667591)) (node (node (lf 112709673787531) (lf 69827243499579) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716168319113) (lf 3375457) (lf 101716168319113) (lf 101716168319113)) (lf 47834058006599) (lf 53332555702301)) (node (node (lf 936845489248256140) (lf 70926889525345) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11142112669538808283150) (lf 3416479) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 128656686538890) (lf 843877))) (node (node (node (lf 13221666949) (lf 68727060930605) (lf 13221666949) (lf 13221666949)) (node (lf 102814874558603) (lf 3309861) (lf 102814874558603) (lf 102814874558603)) (lf 16577454263) (lf 132506252353737)) (node (node (lf 7379454317793767399556) (lf 68727329300565) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1368103) (lf 3342663) (lf 1368103) (lf 1368103)) (lf 8523341879) (lf 53332287348809)) (node (node (lf 7527046280383705464964) (lf 68727731888189) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58827831894059) (lf 3506533) (lf 58827831894059) (lf 58827831894059)) (lf 1035941177416278150) (lf 139103053717661)) (node (node (lf 10182981059645553180693) (lf 3350935) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 8781442908838841073806) (lf 1245208) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12249124504285601103884) (lf 7852564549))) (node (node (node (lf 10134560903) (lf 69826572574799) (lf 10134560903) (lf 10134560903)) (node (lf 10478164998020038606868) (lf 3375405) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12416639129) (lf 1744981)) (node (node (lf 13624254603) (lf 69826975162423) (lf 13624254603) (lf 13624254603)) (node (lf 127004935774343) (lf 3539277) (lf 127004935774343) (lf 127004935774343)) (lf 8657559613) (lf 15101272277)) (node (node (lf 5301723143) (lf 16980541660) (lf 5301723143) (lf 5301723143)) (node (lf 1417261) (lf 3309935) (lf 1417261) (lf 1417261)) (lf 12101532526851584983048) (lf 69825364451407)) (node (node (lf 1677910023) (lf 3391755) (lf 1677910023) (lf 1677910023)) (lf 1080961229026328720) (lf 61028197556239) (lf 7986798663))) (node (node (node (lf 40134925950983) (lf 132507192058031) (lf 40134925950983) (lf 40134925950983)) (node (lf 6375530511) (lf 3326259) (lf 6375530511) (lf 6375530511)) (lf 8254873627) (lf 14832804037)) (node (node (lf 24740152582149) (lf 16443449529) (lf 24740152582149) (lf 24740152582149)) (node (lf 57727112224777) (lf 3359063) (lf 57727112224777) (lf 57727112224777)) (lf 11953940565910847266820) (lf 6376087579)) (node (node (lf 1224988445433233416) (lf 140204578889919) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 97318390292621) (lf 3228023) (lf 97318390292621) (lf 97318390292621)) (lf 58829174317131) (lf 1843297)) (node (node (lf 48929945346069) (lf 3277077) (lf 48929945346069) (lf 48929945346069)) (lf 4094074917) (lf 122609439695047) (lf 62129453998121))))) (node (node (node (node (node (lf 90117) (lf 8255283307) (lf 90117) (lf 90117)) (node (lf 48929945329673) (lf 3227927) (lf 48929945329673) (lf 48929945329673)) (lf 7852171285) (lf 131405532717199)) (node (node (lf 40133852209157) (lf 140203773485231) (lf 40133852209157) (lf 40133852209157)) (node (lf 1288081174635429910) (lf 3506487) (lf 1288081174635429910) (lf 1288081174635429910)) (lf 12550758555) (lf 16443416725)) (node (node (lf 24740957888517) (lf 16510550200) (lf 24740957888517) (lf 24740957888517)) (node (lf 89464347826474012186542088) (lf 3293529) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125908377215173) (lf 1810525)) (node (node (lf 97316511015053) (lf 1148555360443678942) (lf 97316511015053) (lf 97316511015053)) (node (lf 792728653582860428) (lf 3449251) (lf 792728653582860428) (lf 792728653582860428)) (lf 50033081278475) (lf 12987084341976450695256))) (node (node (node (lf 4630683653) (lf 1126030764498567338) (lf 4630683653) (lf 4630683653)) (node (lf 972878684850667656) (lf 3490077) (lf 972878684850667656) (lf 972878684850667656)) (lf 7986470967) (lf 132505178595529)) (node (node (lf 92919001325701) (lf 1657386792662171752) (lf 92919001325701) (lf 92919001325701)) (node (lf 10773348927599370608644) (lf 3506497) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 33538661785629) (lf 14564384967)) (node (node (lf 95117487743109) (lf 140204713140459) (lf 95117487743109) (lf 95117487743109)) (node (lf 828755251310133384) (lf 3514795) (lf 828755251310133384) (lf 828755251310133384)) (lf 12027736550504854511622) (lf 68725718491165)) (node (node (lf 29139004497941) (lf 3162371) (lf 29139004497941) (lf 29139004497941)) (node (lf 91277957943849737030778894) (lf 3383707) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 59929625469003) (lf 1925349))) (node (node (node (lf 1543577607) (lf 68726792233005) (lf 1543577607) (lf 1543577607)) (node (lf 33537051025429) (lf 3326247) (lf 33537051025429) (lf 33537051025429)) (lf 1515577) (lf 8265082710607389065360)) (node (node (lf 5033271307) (lf 1675403389523623988) (lf 5033271307) (lf 5033271307)) (node (lf 56627600613383) (lf 3490121) (lf 56627600613383) (lf 56627600613383)) (lf 69823216705583) (lf 48933972287513)) (node (node (lf 43431850270731) (lf 114852675792889672658419804) (lf 43431850270731) (lf 43431850270731)) (node (lf 10994736881380318601226) (lf 3309929) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 57729259987013) (lf 1135028616360984732)) (node (node (lf 117108525703317) (lf 3457285) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318524526737) (lf 1638472) (lf 97318524526737) (lf 97318524526737)) (lf 121509793800333) (lf 16443547813))) (node (node (node (lf 13355835527) (lf 61030076637231) (lf 13355835527) (lf 13355835527)) (node (lf 120956816408724) (lf 3359023) (lf 120956816408724) (lf 120956816408724)) (lf 833265998702641304) (lf 6241820741)) (node (node (lf 13624369291) (lf 1684411688424226870) (lf 13624369291) (lf 13624369291)) (node (lf 819750800968704134) (lf 3490127) (lf 819750800968704134) (lf 819750800968704134)) (lf 1441222253663977528) (lf 15101272265)) (node (node (lf 113809185431691) (lf 69827243663423) (lf 113809185431691) (lf 113809185431691)) (node (lf 59927477723179) (lf 3457393) (lf 59927477723179) (lf 59927477723179)) (lf 114912455614601) (lf 8523604055)) (node (node (lf 5838659591) (lf 3326221) (lf 5838659591) (lf 5838659591)) (lf 483383) (lf 12322848423038629232654) (lf 16040911015)))) (node (node (node (node (lf 1138821) (lf 7449960523) (lf 1138821) (lf 1138821)) (node (lf 10330573011789929414664) (lf 3375385) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 16443187381) (lf 131406606491791)) (node (node (lf 40134926016521) (lf 131407143362735) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351717) (lf 3326265) (lf 1351717) (lf 1351717)) (lf 4094124077) (lf 5973401671)) (node (node (lf 80999653353768227677749252) (lf 69827377979483) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716168335525) (lf 3178845) (lf 101716168335525) (lf 101716168335525)) (lf 117111747289221) (lf 68725718605901)) (node (node (lf 97316510998665) (lf 1148553160883421374) (lf 97316510998665) (lf 97316510998665)) (node (lf 1433647) (lf 3219847) (lf 1433647) (lf 1433647)) (lf 129206509478091) (lf 1585337444088922200))) (node (node (node (lf 10000343173) (lf 68726792478797) (lf 10000343173) (lf 10000343173)) (node (lf 3959660571) (lf 3440927) (lf 3959660571) (lf 3959660571)) (lf 93696104730989123407757334) (lf 132505178595473)) (node (node (lf 110511187435657) (lf 132507191877809) (lf 110511187435657) (lf 110511187435657)) (node (lf 99517145063557) (lf 3260741) (lf 99517145063557) (lf 99517145063557)) (lf 95509714816837451367415836) (lf 16577716439)) (node (node (lf 112711552868493) (lf 138555311341754) (lf 112711552868493) (lf 112711552868493)) (node (lf 32438747504683) (lf 3228003) (lf 32438747504683) (lf 32438747504683)) (lf 127008023060679) (lf 139103322218709)) (node (node (lf 46732801155093) (lf 3227907) (lf 46732801155093) (lf 46732801155093)) (node (lf 96218744414351) (lf 3539327) (lf 96218744414351) (lf 96218744414351)) (lf 51132458639373) (lf 7315726437))) (node (node (node (lf 2617368583) (lf 1957999) (lf 2617368583) (lf 2617368583)) (node (lf 51131384569883) (lf 3506473) (lf 51131384569883) (lf 51131384569883)) (lf 3825639465) (lf 8855446076609772716176)) (node (node (lf 2885902347) (lf 16443547861) (lf 2885902347) (lf 2885902347)) (node (lf 10847144912192706764806) (lf 3293515) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 8523341879) (lf 123709622509769)) (node (node (lf 3154255887) (lf 114852565098911132447113276) (lf 3154255887) (lf 3154255887)) (node (lf 102815948431499) (lf 3457387) (lf 102815948431499) (lf 102815948431499)) (lf 57729259986953) (lf 6510338139)) (node (node (lf 117108525670533) (lf 3358983) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030849681) (lf 1966192) (lf 132503030849681) (lf 132503030849681)) (lf 990906280989769868) (lf 7449944167))) (node (node (node (lf 7305658333200028598407) (lf 69826438094895) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1812127759) (lf 3506479) (lf 1812127759) (lf 1812127759)) (lf 4094124059) (lf 5704818709)) (node (node (lf 15944059559947) (lf 16577781975) (lf 15944059559947) (lf 15944059559947)) (node (lf 1384489) (lf 3227987) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 8265118743802991411352)) (node (node (lf 113811198697611) (lf 115457138711704186634747966) (lf 113811198697611) (lf 113811198697611)) (node (lf 59927477723149) (lf 3178869) (lf 59927477723149) (lf 59927477723149)) (lf 7969930299079227113608) (lf 140202833862871)) (node (node (lf 118209782161559) (lf 3440913) (lf 118209782161559) (lf 118209782161559)) (lf 1532087) (lf 100949364644899552838074382) (lf 1108016365720617126)))) (node (node (node (node (lf 872488965) (lf 7181262891) (lf 872488965) (lf 872488965)) (node (lf 84122774184073) (lf 3522841) (lf 84122774184073) (lf 84122774184073)) (lf 1098979476296204436) (lf 8781650092566125297806)) (node (node (lf 92918464454791) (lf 9372022478413690945710) (lf 92918464454791) (lf 92918464454791)) (node (lf 29139809902597) (lf 3178813) (lf 29139809902597) (lf 29139809902597)) (lf 68723570860077) (lf 6376054855)) (node (node (lf 81000834017453136398098436) (lf 68727731871803) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101716168335497) (lf 3244383) (lf 101716168335497) (lf 101716168335497)) (lf 1026937276696404100) (lf 68725987057749)) (node (node (lf 792713258540826760) (lf 70927023743073) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 61026049810447) (lf 3342715) (lf 61026049810447) (lf 61026049810447)) (lf 128656686547147) (lf 123709958095056))) (node (node (node (lf 11074117765) (lf 62129722662989) (lf 11074117765) (lf 11074117765)) (node (lf 6107127819) (lf 3178789) (lf 6107127819) (lf 6107127819)) (lf 16577405111) (lf 132506252353741)) (node (node (lf 7379382255801213173892) (lf 132507124760752) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125905692565637) (lf 3211591) (lf 125905692565637) (lf 125905692565637)) (lf 8523341883) (lf 16577650839)) (node (node (lf 112711552966797) (lf 68727732084797) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831877675) (lf 3391845) (lf 58827831877675) (lf 58827831877675)) (lf 118211393151111) (lf 139103322218653)) (node (node (lf 46732801122309) (lf 3293443) (lf 46732801122309) (lf 46732801122309)) (node (lf 131403384938639) (lf 3309953) (lf 131403384938639) (lf 131403384938639)) (lf 12249052438445024641036) (lf 7852630117))) (node (node (node (lf 4765048839) (lf 69826572574823) (lf 4765048839) (lf 4765048839)) (node (lf 51131384569869) (lf 3260715) (lf 51131384569869) (lf 51131384569869)) (lf 11511025036863824265240) (lf 185823505596500)) (node (node (lf 9597722763) (lf 1135041811574325428) (lf 9597722763) (lf 9597722763)) (node (lf 127005338443943) (lf 3440973) (lf 127005338443943) (lf 127005338443943)) (lf 105015844192430) (lf 119311441666201)) (node (node (lf 5301723147) (lf 16980590836) (lf 5301723147) (lf 5301723147)) (node (lf 129205167055019) (lf 3211631) (lf 129205167055019) (lf 129205167055019)) (lf 57730333745161) (lf 69825498701903)) (node (node (lf 954862087250813060) (lf 3178761) (lf 954862087250813060) (lf 954862087250813060)) (lf 132503030800529) (lf 61028197556295) (lf 7986864231))) (node (node (node (lf 40133315338247) (lf 132507192090799) (lf 40133315338247) (lf 40133315338247)) (node (lf 6375563279) (lf 3227955) (lf 6375563279) (lf 6375563279)) (lf 8254906427) (lf 14564368581)) (node (node (lf 42333143932939) (lf 135805189939383) (lf 42333143932939) (lf 42333143932939)) (node (lf 57727112241161) (lf 3391829) (lf 57727112241161) (lf 57727112241161)) (lf 55531042054213) (lf 6241869851)) (node (node (lf 1187857) (lf 115457101795695841518534718) (lf 1187857) (lf 1187857)) (node (lf 11068532865973856059404) (lf 3342709) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 972891882211803272) (lf 139653010940118)) (node (node (lf 1253401) (lf 3178773) (lf 1253401) (lf 1253401)) (lf 3825639461) (lf 114912858300559) (lf 62129454227529)))) (node (node (node (node (lf 1409392645) (lf 16040943787) (lf 1409392645) (lf 1409392645)) (node (lf 828746454143238280) (lf 3326235) (lf 828746454143238280) (lf 828746454143238280)) (lf 3825655831) (lf 123709085573325)) (node (node (lf 110512261111943) (lf 70926084202601) (lf 110512261111943) (lf 110512261111943)) (node (lf 55528357404677) (lf 3375425) (lf 55528357404677) (lf 55528357404677)) (lf 8389107765) (lf 5839052823)) (node (node (lf 95118293049483) (lf 13946306041455445885018) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716705222793) (lf 3408225) (lf 101716705222793) (lf 101716705222793)) (lf 56630151028807) (lf 68725987057693)) (node (node (lf 936845489248256136) (lf 8658067569) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11142328850567594852390) (lf 3473789) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1679437) (lf 876645))) (node (node (node (lf 13221798021) (lf 62129722466349) (lf 13221798021) (lf 13221798021)) (node (lf 10470252682) (lf 3326245) (lf 10470252682) (lf 10470252682)) (lf 12282290327) (lf 123709085524113)) (node (node (lf 1138699) (lf 68727329300533) (lf 1138699) (lf 1138699)) (node (lf 30239724216359) (lf 3375433) (lf 30239724216359) (lf 30239724216359)) (lf 516143) (lf 53332287348761)) (node (node (lf 7527046286980976582794) (lf 70926889492541) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 58827026554891) (lf 3539301) (lf 58827026554891) (lf 58827026554891)) (lf 1035945575462789254) (lf 139103053652125)) (node (node (lf 10182981059645284720644) (lf 3391749) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8781505959783715651726) (lf 1277980) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 121509793849541) (lf 7852564517))) (node (node (node (lf 11208302727) (lf 69826572574767) (lf 11208302727) (lf 11208302727)) (node (lf 10478164998020038606860) (lf 3391789) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 101716973658265) (lf 6241853525)) (node (node (lf 10403045515) (lf 69826975031351) (lf 10403045515) (lf 10403045515)) (node (lf 100617059360903) (lf 3359055) (lf 100617059360903) (lf 100617059360903)) (lf 8657559609) (lf 123709622493337)) (node (node (lf 43433863536647) (lf 2089087) (lf 43433863536647) (lf 43433863536647)) (node (lf 33538124898341) (lf 3342703) (lf 33538124898341) (lf 33538124898341)) (lf 12101532535098123534344) (lf 6376087631)) (node (node (lf 3691192343) (lf 3490059) (lf 3691192343) (lf 3691192343)) (lf 1080961229026295952) (lf 61029271330887) (lf 7986798631))) (node (node (node (lf 13745036271621) (lf 140203907735759) (lf 13745036271621) (lf 13745036271621)) (node (lf 6375858199) (lf 3391797) (lf 6375858199) (lf 6375858199)) (lf 94905178124558541550600218) (lf 16443482325)) (node (node (lf 42332338626565) (lf 16510779608) (lf 42332338626565) (lf 42332338626565)) (node (lf 57728185999369) (lf 3408215) (lf 57728185999369) (lf 57728185999369)) (lf 11953940565911115702276) (lf 8255135819)) (node (node (lf 1224988445433233416) (lf 140204578824415) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 95119232770189) (lf 3252619) (lf 95119232770189) (lf 95119232770189)) (lf 43435877294091) (lf 53332690051161)) (node (node (lf 31337759301641) (lf 3293461) (lf 31337759301641) (lf 31337759301641)) (lf 4094074901) (lf 131405532717255) (lf 13282160193960349040680))))) (node (node (node (node (node (lf 90119) (lf 7315742795) (lf 90119) (lf 90119)) (node (lf 48932092846101) (lf 3277079) (lf 48932092846101) (lf 48932092846101)) (lf 93091568025198314593222676) (lf 131406606491847)) (node (node (lf 40134925950981) (lf 131407411798191) (lf 40134925950981) (lf 40134925950981)) (node (lf 1288081174635429902) (lf 3178809) (lf 1288081174635429902) (lf 1288081174635429902)) (lf 16845856939) (lf 9003002018649834291348)) (node (node (lf 42333143932933) (lf 16376332472) (lf 42333143932933) (lf 42333143932933)) (node (lf 10920940896786378440712) (lf 3342681) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 117111478853765) (lf 53332555817037)) (node (node (lf 97316511015049) (lf 1148555360443678910) (lf 97316511015049) (lf 97316511015049)) (node (lf 96768634470540) (lf 3162491) (lf 96768634470540) (lf 96768634470540)) (lf 58829174300683) (lf 1585320401457348696))) (node (node (node (lf 4630814725) (lf 68727060930667) (lf 4630814725) (lf 4630814725)) (node (lf 972878684850651272) (lf 3522845) (lf 972878684850651272) (lf 972878684850651272)) (lf 3691307031) (lf 114912858284177)) (node (node (lf 110511187370117) (lf 1657395039200723052) (lf 110511187370117) (lf 110511187370117)) (node (lf 99517413531813) (lf 3522881) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810925) (lf 16577667287)) (node (node (lf 112709673787525) (lf 140204713140411) (lf 112709673787525) (lf 112709673787525)) (node (lf 828759099802173576) (lf 3539297) (lf 828759099802173576) (lf 828759099802173576)) (lf 118211393167559) (lf 105181121531399715726983196)) (node (node (lf 46731190542357) (lf 3187075) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524510375) (lf 3408255) (lf 97318524510375) (lf 97318524510375)) (lf 51132458688525) (lf 1925351))) (node (node (node (lf 2617319431) (lf 110016824881924623630630988) (lf 2617319431) (lf 2617319431)) (node (lf 51129237069845) (lf 3408169) (lf 51129237069845) (lf 51129237069845)) (lf 3825655849) (lf 8855378520966094717072)) (node (node (lf 1812062219) (lf 16980549861) (lf 1812062219) (lf 1812062219)) (node (lf 30239724199943) (lf 3539273) (lf 30239724199943) (lf 30239724199943)) (lf 8523341883) (lf 53332287234073)) (node (node (lf 1140973575) (lf 114852675792889672658419772) (lf 1140973575) (lf 1140973575)) (node (lf 102816082665643) (lf 3342697) (lf 102816082665643) (lf 102816082665643)) (lf 40136939708425) (lf 1826911)) (node (node (lf 117108257235077) (lf 3482023) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030849709) (lf 1671244) (lf 132503030849709) (lf 132503030849709)) (lf 990906280989769924) (lf 15369543845))) (node (node (node (lf 11208417415) (lf 69826438291535) (lf 11208417415) (lf 11208417415)) (node (lf 120956816408716) (lf 3408175) (lf 120956816408716) (lf 120956816408716)) (lf 1531963) (lf 7852499029)) (node (node (lf 13624500363) (lf 17114783975) (lf 13624500363) (lf 13624500363)) (node (lf 1035927981531660455) (lf 3539279) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 175930450886716) (lf 123709622395033)) (node (node (lf 96216999387271) (lf 69827243532351) (lf 96216999387271) (lf 96216999387271)) (node (lf 59926403964941) (lf 3482023) (lf 59926403964941) (lf 59926403964941)) (lf 119310502109321) (lf 8523604047)) (node (node (lf 5838921751) (lf 3293455) (lf 5838921751) (lf 5838921751)) (lf 168229171806260) (lf 12322920480632667160590) (lf 16577781959)))) (node (node (node (node (lf 1138823) (lf 7449960491) (lf 1138823) (lf 1138823)) (node (lf 10330573028832560988180) (lf 3408153) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12148056213) (lf 8781650092566125297862)) (node (node (lf 40134926082057) (lf 140203773255855) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140078370853) (lf 3359035) (lf 29140078370853) (lf 29140078370853)) (lf 4094124061) (lf 7986683991)) (node (node (lf 81000833945388945089052676) (lf 69827377979451) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92919941079177) (lf 3244381) (lf 92919941079177) (lf 92919941079177)) (lf 125907840311429) (lf 51133398229021)) (node (node (lf 114908697043081) (lf 70927023841393) (lf 114908697043081) (lf 114908697043081)) (node (lf 61026049810471) (lf 3244411) (lf 61026049810471) (lf 61026049810471)) (lf 113813212455051) (lf 1585337444088905816))) (node (node (node (lf 11074084997) (lf 68726792478765) (lf 11074084997) (lf 11074084997)) (node (lf 6107144219) (lf 3473695) (lf 6107144219) (lf 6107144219)) (lf 12819308727) (lf 123709085556937)) (node (node (lf 110512261177481) (lf 16175186128) (lf 110512261177481) (lf 110512261177481)) (node (lf 125906229469349) (lf 3293509) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 14967038103)) (node (node (lf 95118293049477) (lf 139654822969530) (lf 95118293049477) (lf 95118293049477)) (node (lf 25841543503883) (lf 3260771) (lf 25841543503883) (lf 25841543503883)) (lf 118210990497927) (lf 123709890928797)) (node (node (lf 29139004465157) (lf 3252619) (lf 29139004465157) (lf 29139004465157)) (node (lf 131403384971431) (lf 3211649) (lf 131403384971431) (lf 131403384971431)) (lf 59928551661581) (lf 7852597349))) (node (node (node (lf 4764852231) (lf 69826572574827) (lf 4764852231) (lf 4764852231)) (node (lf 33537050976269) (lf 3522857) (lf 33537050976269) (lf 33537050976269)) (lf 3825639449) (lf 712789)) (node (node (lf 5033385995) (lf 16443416757) (lf 5033385995) (lf 5033385995)) (node (lf 10847144912193109417990) (lf 3342667) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 8523341871) (lf 15101272279)) (node (node (lf 5301739535) (lf 114852675792886373586534460) (lf 5301739535) (lf 5301739535)) (node (lf 129205167038635) (lf 3178861) (lf 129205167038635) (lf 129205167038635)) (lf 57730333745221) (lf 53332690001999)) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318390276241) (lf 2064508) (lf 97318390276241) (lf 97318390276241)) (lf 990904631520952460) (lf 7986815079))) (node (node (node (lf 1122313) (lf 110621361574202983892762670) (lf 1122313) (lf 1122313)) (node (lf 4228079639) (lf 3522863) (lf 4228079639) (lf 4228079639)) (lf 8254890043) (lf 7852433429)) (node (node (lf 24740152582155) (lf 16577781943) (lf 24740152582155) (lf 24740152582155)) (node (lf 31338833174565) (lf 3277139) (lf 31338833174565) (lf 31338833174565)) (lf 46734412161093) (lf 6376104027)) (node (node (lf 113811198697607) (lf 115457138711704186634616894) (lf 113811198697607) (lf 113811198697607)) (node (lf 11068316684945203691532) (lf 3228021) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 936859236700815496) (lf 140202833862863)) (node (node (lf 100065759912070) (lf 3457297) (lf 100065759912070) (lf 100065759912070)) (lf 12483739828) (lf 114912858300615) (lf 62129454243913)))) (node (node (node (node (lf 1409359877) (lf 109412288176133265261412394) (lf 1409359877) (lf 1409359877)) (node (lf 101715094462613) (lf 3244315) (lf 101715094462613) (lf 101715094462613)) (lf 1499191) (lf 8781650092566125265038)) (node (node (lf 110510650499207) (lf 1974385) (lf 110510650499207) (lf 110510650499207)) (node (lf 55528894308389) (lf 3244349) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860061) (lf 7986733143)) (node (node (lf 86321394720907) (lf 69827243630683) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716705222821) (lf 3318163) (lf 101716705222821) (lf 101716705222821)) (lf 1026937276964839556) (lf 53332555767837)) (node (node (lf 936828446616682632) (lf 8658083953) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 61027123585063) (lf 3375485) (lf 61027123585063) (lf 61027123585063)) (lf 113263389532298) (lf 123709958062288))) (node (node (node (lf 13221601413) (lf 62129722662957) (lf 13221601413) (lf 13221601413)) (node (lf 6107389979) (lf 3227941) (lf 6107389979) (lf 6107389979)) (lf 12819292327) (lf 123709085556881)) (node (node (lf 7379454313395251101828) (lf 16174940336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1026919682362613892) (lf 3260743) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 4228309039) (lf 9076798002144061472918)) (node (node (lf 6346382602072256233604) (lf 68727732019293) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 58826892337163) (lf 3424613) (lf 58826892337163) (lf 58826892337163)) (lf 127007486173319) (lf 139103053717709)) (node (node (lf 10182836931263069331460) (lf 3318163) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 7010555477762724118670) (lf 3342721) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12249124496039062568972) (lf 7315693637))) (node (node (node (lf 79187223900077411688054791) (lf 62129856897103) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10478020865789331144716) (lf 3309867) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 101717107875993) (lf 1761493)) (node (node (lf 10403029131) (lf 2023543) (lf 10403029131) (lf 10403029131)) (node (lf 100616656707719) (lf 3457357) (lf 100616656707719) (lf 100616656707719)) (lf 139650796044470) (lf 14564384921)) (node (node (lf 43433863536651) (lf 139105000128732) (lf 43433863536651) (lf 43433863536651)) (node (lf 1053944578930204810) (lf 3244399) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 12101532535098123534404) (lf 6510338127)) (node (node (lf 954862087519248516) (lf 3211529) (lf 954862087519248516) (lf 954862087519248516)) (lf 797232803100295312) (lf 43435743043599) (lf 7449927751))) (node (node (node (lf 22541666164743) (lf 140203907735783) (lf 22541666164743) (lf 22541666164743)) (node (lf 6375858203) (lf 3277107) (lf 6375858203) (lf 6375858203)) (lf 3959775259) (lf 16443449557)) (node (node (lf 42334217674763) (lf 1144050110474928310) (lf 42334217674763) (lf 42334217674763)) (node (lf 31338833158153) (lf 3424597) (lf 31338833158153) (lf 31338833158153)) (lf 55530236715013) (lf 6376087627)) (node (node (lf 9346855575561) (lf 140204578889967) (lf 9346855575561) (lf 9346855575561)) (node (lf 11068532865973856010252) (lf 3162487) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 1663051) (lf 139653010940110)) (node (node (lf 13745439023113) (lf 3195157) (lf 13745439023113) (lf 13745439023113)) (lf 3825639445) (lf 131405666967751) (lf 62129454227497)))) (node (node (node (node (lf 2483134469) (lf 16846250187) (lf 2483134469) (lf 2483134469)) (node (lf 972861642219094152) (lf 3375389) (lf 972861642219094152) (lf 972861642219094152)) (lf 7986421815) (lf 132505178595533)) (node (node (lf 84122371432581) (lf 70926084186217) (lf 84122371432581) (lf 84122371432581)) (node (lf 55528894275589) (lf 3408193) (lf 55528894275589) (lf 55528894275589)) (lf 4094009373) (lf 7986667543)) (node (node (lf 112710479093899) (lf 13946306041455445884986) (lf 112710479093899) (lf 112710479093899)) (node (lf 6789194545579406164104) (lf 3440993) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 43435608825863) (lf 68725718556749)) (node (node (lf 936845489248239752) (lf 8658067553) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11142328842320922066958) (lf 3506557) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 51132458688581) (lf 876647))) (node (node (node (lf 7231862348606289805445) (lf 68726792429645) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12483518602) (lf 3211559) (lf 12483518602) (lf 12483518602)) (lf 16577388711) (lf 132505178546321)) (node (node (lf 1006739467) (lf 68727329169461) (lf 1006739467) (lf 1006739467)) (node (lf 25841275035655) (lf 3408201) (lf 25841275035655) (lf 25841275035655)) (lf 8523341871) (lf 48934106505241)) (node (node (lf 1171471) (lf 70926889361469) (lf 1171471) (lf 1171471)) (node (lf 10994520702001000833034) (lf 3178857) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 1035945575865442438) (lf 1135030266232471756)) (node (node (lf 10182981059645553156100) (lf 3416479) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8781505959783715618958) (lf 1376296) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 112713566560397) (lf 6778560549))) (node (node (node (lf 13355786375) (lf 62129856700463) (lf 13355786375) (lf 13355786375)) (node (lf 10478164998020038557708) (lf 3457325) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 12416622761) (lf 5973385285)) (node (node (lf 11476787339) (lf 65427854778423) (lf 11476787339) (lf 11476787339)) (node (lf 127005875364007) (lf 3408207) (lf 127005875364007) (lf 127005875364007)) (lf 8657543225) (lf 14564368585)) (node (node (lf 5301985295) (lf 70927023726687) (lf 5301985295) (lf 5301985295)) (node (lf 24741897609229) (lf 3375473) (lf 24741897609229) (lf 24741897609229)) (lf 12101532535098123517960) (lf 8523604059)) (node (node (lf 5838675991) (lf 3178765) (lf 5838675991) (lf 5838675991)) (lf 1080961228892078224) (lf 61028197523471) (lf 6912794663))) (node (node (node (lf 22541129293829) (lf 140203907735727) (lf 22541129293829) (lf 22541129293829)) (node (lf 6375858191) (lf 3359031) (lf 6375858191) (lf 6375858191)) (lf 12819325099) (lf 14832803989)) (node (node (lf 24740957921293) (lf 16510779576) (lf 24740957921293) (lf 24740957921293)) (node (lf 10920724715757726105608) (lf 3424599) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 117111747322053) (lf 6107521051)) (node (node (lf 149534722342924) (lf 140204578693311) (lf 149534722342924) (lf 149534722342924)) (node (lf 97318390243469) (lf 3277175) (lf 97318390243469) (lf 97318390243469)) (lf 58829979623499) (lf 70925010329693)) (node (node (lf 48929945346057) (lf 3326229) (lf 48929945346057) (lf 48929945346057)) (lf 7852236853) (lf 113813078204559) (lf 13282128667113555558440))))) (node (node (node (node (node (lf 141837671120900) (lf 7315742763) (lf 141837671120900) (lf 141837671120900)) (node (lf 48932092846089) (lf 3293463) (lf 48932092846089) (lf 48932092846089)) (lf 12416622757) (lf 122609439662223)) (node (node (lf 22541666230281) (lf 140203773452495) (lf 22541666230281) (lf 22541666230281)) (node (lf 1288081174635397134) (lf 3211577) (lf 1288081174635397134) (lf 1288081174635397134)) (lf 16845856923) (lf 1761367)) (node (node (lf 42334217674757) (lf 2056315) (lf 42334217674757) (lf 42334217674757)) (node (lf 10920940896786378424328) (lf 3359067) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 125907571875973) (lf 68725987057755)) (node (node (lf 114908697059465) (lf 1148555360443547838) (lf 114908697059465) (lf 114908697059465)) (node (lf 95119165653132) (lf 3187075) (lf 95119165653132) (lf 95119165653132)) (lf 12175328519691929477130) (lf 12987084341976450695256))) (node (node (node (lf 78582687194285503361908741) (lf 62129722712141) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1269787) (lf 3359007) (lf 1269787) (lf 1269787)) (lf 7986405415) (lf 132506252353743)) (node (node (lf 110512261111941) (lf 1657395039200723048) (lf 110512261111941) (lf 110512261111941)) (node (lf 95119098552453) (lf 3547567) (lf 95119098552453) (lf 95119098552453)) (lf 68723570810909) (lf 14564384919)) (node (node (lf 95118293082253) (lf 139105067163835) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099802157192) (lf 3162467) (lf 828759099802157192) (lf 828759099802157192)) (lf 127007486189767) (lf 105181121517887267174711324)) (node (node (lf 29138736029701) (lf 3195139) (lf 29138736029701) (lf 29138736029701)) (node (lf 97318524477583) (lf 3473791) (lf 97318524477583) (lf 97318524477583)) (lf 59928551710733) (lf 15705358564))) (node (node (node (lf 4764803079) (lf 110016824881924623630630956) (lf 4764803079) (lf 4764803079)) (node (lf 33537051025421) (lf 3424553) (lf 33537051025421) (lf 33537051025421)) (lf 3825655833) (lf 8855446076609906966672)) (node (node (lf 2885804043) (lf 16980549845) (lf 2885804043) (lf 2885804043)) (node (lf 56628540203047) (lf 3244363) (lf 56628540203047) (lf 56628540203047)) (lf 4228309039) (lf 12691792317210438565912)) (node (node (lf 25839664226311) (lf 114852675792889672658288700) (lf 25839664226311) (lf 25839664226311)) (node (lf 96218878664843) (lf 3359083) (lf 96218878664843) (lf 96218878664843)) (lf 57730333745223) (lf 53332690034767)) (node (node (lf 117110136316053) (lf 3514795) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524493969) (lf 1687630) (lf 97318524493969) (lf 97318524493969)) (lf 8117504253868195217548) (lf 134155788124324))) (node (node (node (lf 13355901063) (lf 69826438291503) (lf 13355901063) (lf 13355901063)) (node (lf 990878240020267148) (lf 3440943) (lf 990878240020267148) (lf 990878240020267148)) (lf 4228358203) (lf 6241820693)) (node (node (lf 7453250302387237781643) (lf 17114783959) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1035927981128999046) (lf 3162451) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 175930450886712) (lf 15101272217)) (node (node (lf 113809185431687) (lf 69826438225983) (lf 113809185431687) (lf 113809185431687)) (node (lf 33538124849165) (lf 3506545) (lf 33538124849165) (lf 33538124849165)) (lf 119311039013001) (lf 105785658228184424664186958)) (node (node (lf 10256777044238889312262) (lf 3375377) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 1499317) (lf 12322920488879339945998) (lf 16577781927)))) (node (node (node (node (lf 9262121092) (lf 8255266891) (lf 9262121092) (lf 9262121092)) (node (lf 10330573028832560988168) (lf 3424537) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 16443154597) (lf 8191291231262545068174)) (node (node (lf 79791760605869319544422404) (lf 9372026984762366017710) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 24741763391493) (lf 3391803) (lf 24741763391493) (lf 24741763391493)) (lf 8389107771) (lf 5973401623)) (node (node (lf 81000834017446539126980612) (lf 68727732002907) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716705222823) (lf 3277149) (lf 101716705222823) (lf 101716705222823)) (lf 954875284611965060) (lf 68725718605853)) (node (node (lf 114910844559501) (lf 70927023841377) (lf 114910844559501) (lf 114910844559501)) (node (lf 34637770743823) (lf 3277179) (lf 34637770743823) (lf 34637770743823)) (lf 129206375243915) (lf 1013431976714764496))) (node (node (node (lf 13221568645) (lf 59930564993069) (lf 13221568645) (lf 13221568645)) (node (lf 32437539397643) (lf 3490079) (lf 32437539397643) (lf 32437539397643)) (lf 12416639143) (lf 132505178579145)) (node (node (lf 110512261243017) (lf 16175186096) (lf 110512261243017) (lf 110512261243017)) (node (lf 125905424130181) (lf 3342661) (lf 125905424130181) (lf 125905424130181)) (lf 4228341807) (lf 16577650887)) (node (node (lf 112710479093893) (lf 2072701) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827026571307) (lf 3309923) (lf 58827026571307) (lf 58827026571307)) (lf 127007083520135) (lf 139103322218701)) (node (node (lf 46731190509573) (lf 3260675) (lf 46731190509573) (lf 46731190509573)) (node (lf 131404458746027) (lf 3244417) (lf 131404458746027) (lf 131404458746027)) (lf 59929625468941) (lf 7047258181))) (node (node (node (lf 2617434119) (lf 62129856929871) (lf 2617434119) (lf 2617434119)) (node (lf 51129237020685) (lf 3195179) (lf 51129237020685) (lf 51129237020685)) (lf 31339638497305) (lf 745557)) (node (node (lf 5033517067) (lf 139104664461493) (lf 5033517067) (lf 5033517067)) (node (lf 100617059377319) (lf 3375437) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866543) (lf 123709622509721)) (node (node (lf 43433863553039) (lf 139105067245789) (lf 43433863553039) (lf 43433863553039)) (node (lf 129204227498123) (lf 3244397) (lf 129204227498123) (lf 129204227498123)) (lf 48933166948361) (lf 69825498701911)) (node (node (lf 117110136283269) (lf 3424519) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030833321) (lf 2080894) (lf 132503030833321) (lf 132503030833321)) (lf 990906280989720716) (lf 7047274567))) (node (node (node (lf 13745036271623) (lf 140203907735787) (lf 13745036271623) (lf 13745036271623)) (node (lf 6375563287) (lf 3162419) (lf 6375563287) (lf 6375563287)) (lf 4228341803) (lf 102762974726248130400518164)) (node (node (lf 42332338626571) (lf 16577650871) (lf 42332338626571) (lf 42332338626571)) (node (lf 57727112241189) (lf 3293523) (lf 57727112241189) (lf 57727112241189)) (lf 55530505183301) (lf 6241869899)) (node (node (lf 927820697673220230) (lf 115457138711704186097745982) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11068532865973856059428) (lf 3277173) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 972888033719779464) (lf 140202699579599)) (node (node (lf 117659959230615) (lf 3490065) (lf 117659959230615) (lf 117659959230615)) (lf 1482805) (lf 122609573945547) (lf 62129454243881)))) (node (node (node (node (lf 2483101701) (lf 16846282987) (lf 2483101701) (lf 2483101701)) (node (lf 101715094446217) (lf 3277083) (lf 101715094446217) (lf 101715094446217)) (lf 4228325431) (lf 8781650092016033906830)) (node (node (lf 92919001325703) (lf 62129856946281) (lf 92919001325703) (lf 92919001325703)) (node (lf 55528088969221) (lf 3309885) (lf 55528088969221) (lf 55528088969221)) (lf 4094074925) (lf 6376054807)) (node (node (lf 95117487743115) (lf 69827243630651) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318121808009) (lf 3342687) (lf 97318121808009) (lf 97318121808009)) (lf 1630279) (lf 68725987057741)) (node (node (lf 7674638247921714299016) (lf 8658083937) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 61027123585039) (lf 3391869) (lf 61027123585039) (lf 61027123585039)) (lf 128656552321162) (lf 123709823844560))) (node (node (node (lf 11074183301) (lf 68727060930637) (lf 11074183301) (lf 11074183301)) (node (lf 10404369013426366930954) (lf 3260709) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 12819292311) (lf 132505178579089)) (node (node (lf 7379454317793767399558) (lf 2007157) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1026919682631049348) (lf 3293511) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 516151) (lf 1777753)) (node (node (lf 7526974222789667537028) (lf 68727732019261) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 32438747488267) (lf 3457381) (lf 32438747488267) (lf 32438747488267)) (lf 127008023044231) (lf 121510330736797)) (node (node (lf 10182981046451145187332) (lf 3326211) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8781505959783715651750) (lf 1179664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12249124504285601153036) (lf 7315693605))) (node (node (node (lf 9597689991) (lf 62129856897071) (lf 9597689991) (lf 9597689991)) (node (lf 10478164980977407000588) (lf 3326251) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12416639145) (lf 1753300)) (node (node (lf 11476770955) (lf 69826975162455) (lf 11476770955) (lf 11476770955)) (node (lf 127005875314855) (lf 3490125) (lf 127005875314855) (lf 127005875314855)) (lf 4228358201) (lf 123709622493385)) (node (node (lf 3154239495) (lf 16980590812) (lf 3154239495) (lf 3154239495)) (node (lf 1053944579064422538) (lf 3285391) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 12101460469257547055112) (lf 8523620447)) (node (node (lf 1237015) (lf 3358987) (lf 1237015) (lf 1237015)) (lf 1080961229026328744) (lf 61029271330891) (lf 7449927719))) (node (node (node (lf 40133852209159) (lf 132507192058063) (lf 40133852209159) (lf 40133852209159)) (node (lf 4228046863) (lf 3309875) (lf 4228046863) (lf 4228046863)) (lf 8254873643) (lf 14564368533)) (node (node (lf 15944059559941) (lf 16577896633) (lf 15944059559941) (lf 15944059559941)) (node (lf 57728185999397) (lf 3473749) (lf 57728185999397) (lf 57728185999397)) (lf 11953940565911115726917) (lf 8255168603)) (node (node (lf 1224988445433233416) (lf 140204578889951) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 97318390292645) (lf 3211639) (lf 97318390292645) (lf 97318390292645)) (lf 50033081294923) (lf 139652943757518)) (node (node (lf 31337759301653) (lf 3227925) (lf 31337759301653) (lf 31337759301653)) (lf 7852204085) (lf 114912858267791) (lf 57731139051561)))) (node (node (node (node (lf 4630618117) (lf 16846250155) (lf 4630618117) (lf 4630618117)) (node (lf 972878684850667668) (lf 3391773) (lf 972878684850667668) (lf 972878684850667668)) (lf 4228309031) (lf 114912858316945)) (node (node (lf 92918464454789) (lf 13577380161132323242088) (lf 92918464454789) (lf 92918464454789)) (node (lf 10773348927599370633253) (lf 3440961) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 8389107757) (lf 103367511432038939215052822)) (node (node (lf 112711552835723) (lf 13946297033705294348346) (lf 112711552835723) (lf 112711552835723)) (node (lf 828759099802173604) (lf 3473761) (lf 828759099802173604) (lf 828759099802173604)) (lf 56629748359175) (lf 51132995575837)) (node (node (lf 1220629) (lf 8657969249) (lf 1220629) (lf 1220629)) (node (lf 11142328850567594852366) (lf 3539325) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 59928551710789) (lf 194620672491620))) (node (node (node (lf 1105927) (lf 68726792429613) (lf 1105927) (lf 1105927)) (node (lf 1286173) (lf 3260711) (lf 1286173) (lf 1286173)) (lf 16577388695) (lf 132506252353681)) (node (node (lf 1812045835) (lf 1675407238955302964) (lf 1812045835) (lf 1812045835)) (node (lf 56628003282983) (lf 3424585) (lf 56628003282983) (lf 56628003282983)) (lf 1040447) (lf 53332287332425)) (node (node (lf 1140973579) (lf 68727329235005) (lf 1140973579) (lf 1140973579)) (node (lf 10994736874783114616842) (lf 3211625) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 1646665) (lf 1008927826794610844)) (node (node (lf 86321931657349) (lf 3424517) (lf 86321931657349) (lf 86321931657349)) (node (lf 8781505959233624260750) (lf 1409068) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 121509793849485) (lf 107598678076773038304034852))) (node (node (node (lf 10134610055) (lf 69826438324303) (lf 10134610055) (lf 10134610055)) (node (lf 86321998758028) (lf 3506477) (lf 86321998758028) (lf 86321998758028)) (lf 12416622745) (lf 7852466261)) (node (node (lf 13624270987) (lf 1684415537855905878) (lf 13624270987) (lf 13624270987)) (node (lf 127005338427527) (lf 3440975) (lf 127005338427527) (lf 127005338427527)) (lf 175926021685304) (lf 119311307448473)) (node (node (lf 81605370723237347941498886) (lf 70927023726655) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 59926403964965) (lf 3408241) (lf 59926403964965) (lf 59926403964965)) (lf 114912455614661) (lf 69825364418639)) (node (node (lf 47830433718279) (lf 3244301) (lf 47830433718279) (lf 47830433718279)) (lf 450613) (lf 61029271330831) (lf 16577847527))) (node (node (node (lf 40133315338245) (lf 132507191861423) (lf 40133315338245) (lf 40133315338245)) (node (lf 1288063580033433614) (lf 3424567) (lf 1288063580033433614) (lf 1288063580033433614)) (lf 12819325083) (lf 16443416773)) (node (node (lf 42333143965709) (lf 135256306548920) (lf 42333143965709) (lf 42333143965709)) (node (lf 10920940896786378440740) (lf 3211609) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 125907840344261) (lf 8255135771)) (node (node (lf 149534722342920) (lf 140204310388959) (lf 149534722342920) (lf 149534722342920)) (node (lf 792728653582860428) (lf 3309943) (lf 792728653582860428) (lf 792728653582860428)) (lf 50032947060747) (lf 70925010329689)) (node (node (lf 48932092846103) (lf 3162391) (lf 48932092846103) (lf 48932092846103)) (lf 3557072917) (lf 131406606491851) (lf 1925227))))))
set_option maxRecDepth 524288 in
private def p700650 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x298c5d18b5c9b1b21ec4564bef97de2f1a6c5c3c9178136260bf839f1b0f33644f34d85916a2f2a6a6c6670de635343294d83846e2e446c0cb15143135fe4dc8b729afb05340bf4d7b8c722f0a6bcca9b1aef2e8c5134d75827a05740cc83cb178135ce4e689e69ae32ddc4714d3f846e34fc3294d47888209ce5de82cf178109ae135817f13d627b44e089c5141e2c7c10781d904de001c6a3878484d705141358007041e351c5078b8313d62c740bf82730f0935be1828d6d8f5a230a6b5c84b10f6179c5e34d69807e01b40388073177a2f0c23086e91206088421f86b303e1359e15e8398935726ac0034d659a86195a6b1c87d115d35860bf8d5f996a137a60dc39f18360e626aec55d0aae1f3c2914d5b9006248269ec007046e34f44d54d5990e221dc3d34cfb99f61e2a50dc9b91435355e50a82369aab2a4c2554d5396f62baa0efc1df041d06de0db87510f1135462f185571a9f2b6c5d18aba9a8f1bcc33389a31a8e26aa6a6c6f30cce2b9c5758d47934a26b44f98a151a8d352e5e18d498c7a22d26a3c23707c206f26a2c6a90fd5350e473844318ba240c47e86a1129e260c6a0c87519c1343e68782371a7f2bac69ecb7b142934ee43d88b29a73114461dcc3b17792e165c38b849a6f139c69accbf0f1934ce25b8d318f1234be65f84e69a5b2c8c5514d2b8c7a2f0a694c443088e113468081bd119227cc1f689a508ca349e53783e49a4b1b04336878d181a2532691c9f91a4330440034d1f8da215a2517c9c7145d347625b81e1050d06de3c687890cc21d2c0db8d1b8ca627cc5c38ae69a33087421882249a2f27cc68acb8714dd344e43c88730f4d34460578bbc9a1f1aec36086529a1b32d42724d0b996e22a2684c1d7041d341e2728d05996a05fa681caa509c5340647e86a5120933fe336894699fb1e3467dc17f19f32c7c67bcb6513d933d60bf8cf389d232d665a89ec99e32c94677c4e5154b27245524ced80ea0af41078ceb860a2844524cb65149133a665e878899cf332c3c64ce5934a2b9c3294c25964230944a44ce3993e1e22670c86f0f4d337e4e68ba112dd33761cf8cdb963233665d18a6299af027c0074cd5981a1e32669caa50f1233464e48b24999f08dc1f28a1516f629ca666c6550e79332e64f88a899932d945b14cc7978e21ec5e54cc588062532661c21f044a01640f84cc18f0e32fe5518cbd96462c8265dc6ff046d32e62728cb796c632d65b28aa09967083c658ca9f195f2e0c507424184822eec113819f01d2097a656c6d9195529364e48a4c995723bc4814ca997462e82653c6d912053296367821e99472e645cb4ca181422f0a64fcb6316ca2c7a64ec987179d30366068b96993719c43508656993302740074c9792da25bc3e988e2992b2e5c5cc8a9c9927110c2228225192302a45de47b3928e25243d988c2991f14742f149e193622782646c7f91151322e28085729913266c25084e4990f10cc2168986990b0fa41f58462990726544cd8bcf179a1dac6384c818cae31c43968bcd09422eea155c00b054e0aac1aa83ed18b223a44414c7f824604945df883b178931f63b6888d02d218a430a4c7b893a31e61bf8bbe9897212c42c8c4b077531de0fa81f90ab9134646388c9118a195c1f68c370ed6239c268898a98eb25544648c6318b3133c62c4c738ed63132638c72b0cad31be3b588e7130d318e4628c63186e239c4c24c6d8c761ccc5f94c6b8c761b8c2b84c698eda22344c44c67930630dc46288fa98cb133c492898698c7231c32b4c618eda18a43c74c5f84362ee262ec8c511f9220e44189231309316e4c1898b124a316626883ec98af23144ac4c5592aa24144928bfe98a706840d28c1298a313c42768c13800e304c3294c4f8fc2260c4a788fa989b239c35a46d98d9a1b62625c169178d31263c987970d421b6636c8656988f126424683e4988b05940b0800e98870f945388a73135226b451e8a5118860e6c1cf82cb04f21f6c4b84c4386821e7440882cb12de09e41d04c41866e05441cf4c3f810e2ef461ec3cf116930ee1e988b4987323dc1934c37910622243d34c35944229765b28a5c8a5f15cc2b884ff0a021e9c297800e986718b436b85730ae21e3c27e8c318d52195a617cb67114d30b658d8c2b97322b42614c169032d309e5118c2596462e72611c62b0f0a1d545e34c2191622f2a60fc7550f093076597879e98371f5c1654c198f661eec1ba4c17800e26d44d94c158f161e343aa8719178e187c5e24bfd97fa001c609caed18232d5c4d74c0f93062f3a606cb991635302e4398bc098132e6450f4c078f1630165138ba31631300e43e8bce9803241448188c911da0fb25ffc45d08ae0fb22c7c5710ae613f427f86570a56140429687a7001e163c07346d78d961b5c32b4bfd8e121c543294bfb933e13a25fcc71b0f192fde259899709c52fd637186e717862ee4046821097e71b8c3cb4bf1822e0d1c1c14bef8b16172a5f6c4b10e9608d414182850092079a169cbbd05a62f025f5c833104e1e7a5f4c6190a0218345f3c58d001d2f963a3874d0ca50c8e1918bbc97c71494281865697c317342f685ce97bf2ef45df82a907112f7631884ff0b9d2f6e42788550f3d2f6606f859897af173c2f985cc97ab183430a80df0b2d2f4e41d88a897a315742aa80470a45) (ReplayFast.packedGroup 6 0x26145378d9f179d239e5e48983036e080439e899f040a1c0c3c68b1f138a27b40bf8b63163626f45cb8ad1088e0fd42218bcd1c06362c6ff80bd003606f44738d650221362e4ee89df134a26b45378b6d1bed35964cf849f10723492473c66b0cda193c4cf88371a4a22944a185b1091e20242ec83e50b1229cc5bd8ac68e7b08140fb8703179209045e5873d11ce2f3c4cb8dac930f0aa43d348e7888636946b24741847e1d0239ecbcb179a11445de8201040a111c38183f51792267400d878d163e362c4e283e513da29d40bf89b1017a26bc0038149028e2f1c5e0887f079222ba0dbcbc91306261c39e88e71796267c5dc8443033e03a40db80fd01fe2efc5e287350cae1b5468089031192231447786b311d61e9c1f68221069a0e1418b8386836f2ee438183f50886090400d8bbb036a1ce439d89f3178a195c4d280ef0daa06dc4d18b19000e37446e98145139a37b2709c4e51c1e0f9453a89b1135e001c0398e11829205fa707c4af0966300e6018bc099a318745e348e79772110c120801b01d2369466880fd01fe2efc5e283cf116a22bc32b861d0daa240c1a488eb11ce224c704c81b070933462218da517721c0c32b86d51c1233426f1c8e7179d1cf66f1873c9be31d4c4b84de3847e378a6f5c87910e61e9c1548df1063d345622983e51a2a2a1239ecbc9179a1c0c5dd873d0e6e195c00d899d048233426c5c48f1642271c55184e5095e362c6f54e0d80e6156c026817e99a30fd40da89f513522a1c1758bb908861b5422989030836105c4738bcf0eae0a0c5188cd1036d37ae25784b31782358c5e7473d8886369439e49879772260c2218bc90482006c5de8987047e03fc12680eb178a378c39a86570daa37ac704c9971b9d37ae5dc8bc50e6a195c2218e091bd5382e3cc886c9c132ef422283f50cc23732703c17f1c0b33e43c44e0393e627ec4d289b514de2dc46fb4e018aba156c0bf866b009a37f669181ba9bab37544f94df7972a0f926f1c4431bf9261e2228bb917920fd4221824100362eec0da89f3134a268c53783e5130e1ce439d8bc50cae03bc36a800700e212c40a28dd11b7f05fc6f78cff9aee279a4c3c3f5088a006c0da89f3134a29bc1f289fb136a2dc45e48703179a26744c38bed8f1a2e562478b1b164226f44e38b97154613942398cff0f65261e1fa8445003606d44f989a514de0f945e6848f179226744fd89b516e22b9c4ff8bbb0e0619844c387370cae1a1c32989130f662e544e68a2717d9261e33083f5088a006c0da89f3134a29bc1f28bcd091e2f244ce8241178a03bc6e649838e06110c5e48241176e260c1268dbf03ee11441028bbd1bee36b45e78dff1bc61cd432b88e71a02240c4a7878d0d422c844c389c7095a2a8c2724de3888608fc6f14dff847e37f66d287409bf7139454d8aa3139a271c5138b2104fe305409e81989bf31d541404df7847e2f244cf8bcb1bce378a6fac79f09f62c9c5c38aa886932414462838506920d1460087a69be70f944dc8a789be30eb41c14def85060a1402480071346269c4d289a913e628040dd864d03cd37b651382849bd71c0c36a8dd11ba633c43c34de98ea202f41424de787a618dc45a4de5897e2f3a6f1cda50e7d378623283ec9bbf198435c8ddd9a3606ea6edcb191bb32e8c56d4dd7800e27746eacb871345374e25f8dce9ba31d5c6e7cbcf11ce240a6e6c1bb13e626944d189ff14de2b9c00383e50962371c6bc84e49b972e8c54d4dc78962371c5f686529b931a5c0f3469184fe0a1434881e69b8f1d440f182829b8b13946e1c4bb178136ae3ab84bf1b561e226dfcbb90886067c6df86570daa087c6e0c6b3120536fe32a86710cf6366410f843f11fd36f646489529b77327c4524db9993e1e326dac4ad131136ce4e28b631151350e1a48bc099570a941c44c93970e2c9a4c1cbc91b4e195c4c1899f133a265c5e58bcd1a862f3a4c1cbc9192607dc1028451177a369c32b8bbb176e1c0c2218241033e03a46d68bcf11ce36d41f58cab0e7635945e28bcb0f1a2c7c4e28b6312061a8412f823d01c2260c5df83cd0709260e473883b114a3404425894f130532ae6498db507d62f2422381f7040a369c32b820117761c0c1fa8443033e03a46668cab0b361b445e1825f1b6608f26dbc27f180a1e326dacbc9088e07dc1028da70cae09043818dad179e239c1008bbb0886067c0748db704be240c3508db91b6a0fb26dcc8c91a0136de5e48da70cae09043818dad179e239c5dd83f5033e03a4666859b1b521b443508bc304be36cc11e8db5890e11fc4c34db38482006c05d810d13ba277c4d289ad134629bc4fb800707ca06f42588db18cd61e3458c8b1d139a27045138abf04fe01342ab4daf8c1e2f1a6d6c757097e1e1c6d5cc05050536a622189029b4f110c6d2c6710cf624126d1c0bd04fd366e23d8a2917322a3a649cbb90886067c6498da50ce2366c21f821e99270fd400d81b513ee26b44ef89f3134a29bc5db8bb90886067c6cc86d5043e089464981e90d6602741f28da311fd369632b86d503d6087a6d1c00f08ca02ec1f6810d1192166c6664c99812232626cccd991985368642d88a499af024c66b4d9f89660f926cec32901cd366e33889029b3319c432b4d979a6a13926cac9c716421e326c9c47706dd36461d088a51b1f)) (q (ReplayFast.packedGroup 6 0x2b45e18cd7040208140fb83f5179209046f383d3178a22d43158bc70eaa2fb41278c23163227344578a2718060a0a5f6c7550482006c0cf80e91776387451389cd15762c643c28b978cce1c142d581bd0aae27cc28c8ce4930f0f4c5f8887310f2261a488c58d0b1614bc459c6dd0cad1756120801b0976139454d89cd144e09fc05e81571bae04322d6c5ad178a22cc5e58bc9179a26740548451177a08140fb8bb7048203a45cb85d5049e1e3458c8b21139a271c5138aa3122206740c9861f027a37e45e34911878e370c64445d5979a267410283f5003624443898707037a27cc4fb89a5135a29bc57389df0692194c5f685d492232674102844700361e34692849f10722442692c99d07ea006c6c58112980f372c5314bed8ea2301a5cbc5ad11662f2c5e48bcd133a02a42288bbd040a07dc2238bb707ea090407480ad19ae2f0c05d8bed049e09340d2878d16362c7c59089bd138a271c5cb8b63154634944a68d29078e3712694cdfb11520d243f98a791afe230a692c01b1072362c0874bed933a006c08689dd13be26944d68a6f13ee2db41f281bd0cce2fb2560c9c5158116b64598bcb17922f344ce80a908a22ef410281f7088e2edc120801b0e2e20dc3c68b19163627344de8a2715a22e5c2d68d291a4a2444701c0bd09ae09fa694c3f5088609340d28109129a25245df88b7079a23f46808325064e10f43f382a5055223d41f687a712b611943ff83e514de29cc4d289ad16d62e3446189210f721bec2d845ad97922f344ce80a9040a22cc5e587170f1a2c7c4e28b63163a270455f8b1b137a2e5c41b8451177a08040fb8447176e0fd4120801b01d202b466b8bc30176349412681a5021216b45df8bc7079a058c6fd88a5095a12ec4258bc1068e0eea692c99d040a1e3422383f50036244424f8d8b021524464ce82050f1a111c1fa8d251c0606f22d6c8371292253469483e50b5a24443f987ed1927230c3cf8c9316d522ce0548451177a2edc6f38bc5015211445de8bb707a62f245e6899d040a07dc1fa824100361c5c3c68b19139a289c6d68bcf116618ac5e3875505020a0c0ac8349017a30460038c1114e922ce4598d3b18062f1c3aa82829c3b098406d80e1033218ac5e3875505020a0c0ae84ad1806386e1dd8bc09bdf1e9c15483828b5b15742ad85ad0a3a14644a4891318a134a65378a75134a26c45b589af000e14742ab84ef0b5a230c4a640a9836e34a40548bc91bde0fd40748e19049e093470d8a85882e0d2453789a5150a114a70dc01b133e37fa70cc19f0e79385e42e88a69c2b26145e74def9772110c6a48def1772110c0cf82250daa195a597c9b3162a2cba6f7cbb7177202ac5e187f9193202ec0368445133e0fd40cf80e91bde1cf2704c9f716f6277a6fbc6b70f1537be120801b049e09345f58dcd163a198433589c1157e15725f7c6e1118e1a124a8cbef178902a65e58d29176e06dc5e480a9178a03a431b85cf0b962ee41fa84430036067c45a88ad0796300c40c8def1bee2eec127824d1bfe265c4a88bce9bff33c45f54df784c2065410d80e300be180c0b84def9a9202740558513118a340432b4de99bb22a6a6a4c6e1118e2412054cbcb176e110c5e48241003603a44c1824f01e604245df83d1015235245de8325115e0c9c3f182a91c121e9a6a4cbb7179604245df83d101e6093c1fa8241003611146a48bc3115e37a445a40a987a22ee41fa80ab01522f0c5de88af116a11146f4c62b178e1d546018de91bde001c51389a3139a269458c89f3184619840dd4c03897e12ec6014ded945a2b865b28ae09bd318ac5e3875502b214741428a27145a27344e28b1915c2308c2f185771bbd254643a87a7118a25444ba88fc9a5306dc6948bc89ba719846ee4d29979a34a44c14dd19b8e0f92694c24d049e267400d8d2909ca26741fa8349097e12c45378a73134a26b44f98b8d0376193c330866d0f1a2c6c4de8b97128e356c4a64d9f963a35965c18abe9a530fd455189c716422fae3c4878d0d1219845edc1bb13e62694573874b0ca5260e0cf88e781d21cf61348bba8bab090400d87130e2e1c1c0868de90ca50d2620b84b107c906de2218bc901d21c0c4c181b708a208141008bbd0e7a267c3c68b1f164227144e389ed154605fc09e88e70baa03f407f824d177e2f142728735095a195c68088c909762f041e08b47070a0d241a283ad0d4e1a9422083ec968f0f041de83bb059e0d141f645d59792080439e899f040a1c0c3c68b1f138a27b40bf8b21138e2a8c5b18b1d13822afc58c89cd168e11445de844301d22eec39c873b178a195c0808bbf1a022324462894f0baa1b4448188ef0d5e23ac1f687a7069a0e141c38317054e14542b745d5840a08045e4899f178a1a1c080892f017a22540b983f500362f0c3258d6509ca175433585ad1ba234a22eac55d0aae1fcc3f6804d000e268c4d389b3134a26a44da8a9315662cbc2558d5d0f3e2fac236846917b6175440a4d29827a0fd422181bd1a5227cc47789a51206268c35186a1000e18540a48bc69acb08141008687017a111c1fa801b1b3e19ac2d68d651ba3212c4524d9f8aba155c3f987ed009a001c4d389af136626a44d889b5156629d45978d5d07ca1e7c5f58bdb0baa11cc23788149acb12b422383f5037a34a44f988ef134a) (ReplayFast.packedGroup 6 0x277653c865313722bc22eac3f5003602f40a28007134626bc4d289b113ba27cc53a834907ca36342ea81109b1b006c07e848b037a13943338d3499c311445de81f70482370c67084db157d33862288bbd1b8608146708bc70c3a33ec3ab8d8d179d370e0a5814d17822f1c1e48da390fe368a6dfca7507c936b61f68d63919225625cac3cf1bd51a461e48d62815f01b41fa801b177202bc5e5899f0d222ef404b80a3001e02ec543824f049a2a146ff4a8787ea090400d81b51b8e27cc54389a50836105c4d18007028a2afe0bf8cff04fd1a460578bcb133e01b41fa8241003611143488abf000a03ac05e81b502fe33ec4f989e70ea226944e689ff14de289c0f3834904fd2afe0368691088a02bc5e5899f17722f141fa801b01d22a1c6e3824f049a1e346ff8b1d163e27044e28abf13da37545ca8bc2950f0fd400d80fd036a27cc4d289a314de001c1a483e5028a122c68340af977201b45e283f5003603a45438bbf1b5a2ef404b80a3001e02ec6e3824f049a02ba6d6c3f50482006c2228dad000a03ac05e81b502fe27cc4f389a5139a27fc5378a2706920a1413f875103cd36b63488445178a2efc1fa82410036371c127824d1b5a265c26d8bcf1b6e2f1c0a687551b7d36b66d68dc3078a2f026e3c01b022238240da4be596f627da348c44507ea090400d8661037627cc4d289a313fe29bc573834907ca1a44003814517ca371a348c005017a1a445f2ccff02fd2a1e03683f50482006c07480fd01da06d44f989a5134629bc0038349007e05140bf89e7139a289c14287551b962f1a057cbb9012e028c00780bb015e2f0c03683cf150e2f926e5c61d17cd2f961e788af17ca2f046e1899d132e2f345e7887510de315c3d34be5879e0d1c43988791bdd2a1e17583f50cc206ec4f989f5134a26a445a88af13462b9c543861d1096001c5f28453178e106c20c81490a3a01542f489cf17062b7a5cac6e900da2c7c4e289ed02fe2c744e08abf088a0fd42218dcb178e052400389a3135e26944d88b6b14ea0f942328b9509660aae5e682ab179d372e30c8dca9bab1fe47004dcb80da173c5f384eb01322f0c6e2c7f90ab92f9e2e785cb005e2f9a6e1c78d163e2c844e289c713da2a8c0bf84e5029e12f45e38bcf1b6f21ec30e88ac9b6335944f54dad9b5a1e3458f8b21116a22bc4e289c70c5e18744f68aa31786384c5e34dad8cc206ec4f989a5134629bc573800707ca2f943c48b1f164227144e389ed154605fc27281491c1e2f1c6d1c61d11612f965f28bc70c3a22d2614c0e901fe1cf24efc98b179d18f605480ff177606dc0cf80e904d10dfe60883e48557240c48288e911920fb2086c5ad0b9502a61bf80a908a22ef410281f7088e2edc1fa8bc901d218f45e5899f05562f146708bc70c3e24445e0810d177e0f340ce410d8976267c08685d5849e09346cb410d8976090400d85d509160f9453789a513ba27cc08681bd017a36c2488c3c7185117c646482a5082516b6488858d0b161b4429742ab979206dc5db80a90b5a0dfc31e8bcb133e11445de8201040a07dc223824101d233845e385f1177e0f34155824d032637140b48bc085572edc5df83cd133e0fd4221801b033e03a45dd82671b5a2f040b481970c4a2f0c6db8b19139a289c4ef84bf179e0c94193888d05a20aaa4efc2411b46277a6dbc78d0f16199c38287511aff346c0de49df8482006c08589dd13be26944d689a313ee35fa6d6cbb7177e0f344cf83f50886090425d8dad017a030413f8a2d138a29a41cc82b9064936b6120801b021627744ef89a5135a268c4fb8dac9b63199c6db45f1933e0fd4120801b021203d42f883c7178212ec6d88dc309c936c654d8aa3139a271c5138b2104fe1e340ab86671a2f001c6ea81bc8be303d4084899f07ea110c120801b01d2345c5e08169032e18945e185f10916135c1f28a6f14ea26944d889f3135e35fe0de80070cce36c22f8c83b0482372c2f8888d1bca35fa6e5c109177620ec2cd8241033e03a4192832705a2099c1558d7f01c6165c11e882108fe0eea155c4ad097e0eec5e780e109060aac0074d17933e0fd422184bb1a2e370e24583e514de29d44d289b113e626bc6d6c1bd000e199c0ab8db69a2f12ec41d899f09ca2a6c54e8aa1064e27344de89c50516289c52d8b6306de09fc1c988a497db22145e04b979a2e06f231ec451177a080410281f707ea110c5e482410036379c1e98bc5064a0c9c45a863d0c562f0c5e3875519c2265c26d8bcf05062fb45138bbf139a042455d8b19172e308a670c755040a07dc1fa82410036370c3c580bd164a0a04518c9c914612fb615488af0fc633824dbc007137226da1bfcbb7015211445de8cd7017608140fb81b707ea2f24120801b01d22fb45e5899f06fe2f146e18bc70c3e16342e549838aae156c3d784fa86ff2f240db8bb701522fb45e5899f08a22ef466b80bb040a07dc1fa8241003603a46e18bc702c6260c127824d021236b45df8bcf079a37145e0888d068e0ee4186837e9b8b267c25d8dfa9aff267c2728a9b153e2a8455189cd138227144e38a27157e2d8c5908283114a1e343a2884b0b5635fc30b4dc38eaa1e2c58c89cd144e0a0c140834902b23042443c887179d362e4d48ab29aff145c2ab4d2987ca1e7c53a8d2596ae2cb25f6c451177a))) (q (q (ReplayFast.packedGroup 6 0x23941f687a7069a24a4411416f80ae05ba4d1c5190d1e156a2e7c5cf17890ef61de8bc092ff268c0034379980e0e7a134c4a11322139210fc00b001a02d20e6cdcb136207343138c3d1bf21e5a0e6cdcb13622cbc1bc8655039a070c33b80b70f220f3c3bb88fb12fe22ba0e6c1cd06f2087a0e6cbc7165e09a409980291b9626c40e686810ce614443e289f104c608f42418380944f116422f83ec93e32edc074806d078a2f040a7879104c605ec3a28227144e279a1c4c9c913e109a61c48bb9038609a21c4cdcb136237fc31c81f3016e388418c83cf071138861bc8e129c3f053c67a4e1d897629bc6be4e138db22412707c0a70136003a704c3e707d610b45a3835687730ee45e04dff987a37fa700c443120937fe6e589b1039a37e413481c303961a0405b800f1bf701742b443bf877e2f026fcc6d70db602da4d8c1271361372e0e6837900ae003c017802b043f1b6434241cd8236073410f863f04c219dc3cb421f8236073410f800d00162cbc0594dc3850e0a140ec8d3c870707641bf421f838609820e6c11b0472087c1f681cd04d1087e08d80e31b86036c4d8821f0706003400580b308aa02d210fc11b01c6087c6e1c6330b95087e08d80db1362087c1c1c6d707052cbe31c8bf2843f00340058379016602d436d81c3043e0f3c342843b0a220aa418f49b18c7e0f440cc4383801a002c1bc83830d0a070c3cb86390c7e02ca1c1c11b0f2e003400586390c7e144405a82a90016003407080b5079e0e0a4d4c9b113510de61bc868304d102e667f8284816f02e400480b69487194c5008b8b15d127363cf8b2f000d26d60a784bd1ac121ce0a687651bc90de633a867f0052046c093800f00b601746e189b510e60de41bd8df890e726d46e180290236003c02e805700b6049c5db80e90cea19fc03688731782290c1be8791115e1d14425818113ce27345d088c712062f3446a897f179e12f44c889709487290c6e54873878a0ee443c88730f4e1f0c6fcc31f1b9537be5e78bcd1246255a6f5c40f0569290e1e7831e936b370c014811b001e017409386750cfe372c18c83cf0d06098c1c0848317fd26ce4da8557136613c400349b99372290a6f3ca71171628026f2c17913ce273456d85e90bce146c6efc519172d26161948485073e212c4c24dd1868a0ed26e6ca6f0301372e05c86390ad1370e014811b001e049c5db80e90d0619d4036809719c21a0c13182270cea1e5c3c886270e8a2f1c6e183c503022f044f3814f144f27345138dc789760a126e1c68304c608f4205848311960ad41c04db78bce369e0bd8d739ae62b6a6b4c3c5179534b61668d2587ca28f45c58a7099c3087c1128059192700a40074c81812e028c0074beb843e2ee25cbc5770af22cb6329879f1a4a2bb2573c85d11452a563a28765150f26245e74a799afa12fc537c9ef1a5a139a4ffc0e9020227ee1c48bbe93ef195c6408da71ac127d63ee87d10ab5275642184a506e9132615d84c9074127063fb8306935b0cac261839e93532cb43cf49a596561e7a458c5730ad223ec02e87e50a7918f628c85e88bab15dc2bd8c5086932294454894d12921f2c40487ad1925099e39a8656849f1d5c25f8284815f0264052800e81532f2405483f50482006c31e8bc5015e111c0fb8205040233845e5899f0baa05fc4f389ed139a27145138b1f04fe1e341a48667049e2e5a10dc1bd036f26d44fd41b58a46001c5598b8b134d02be057863d179202a40db83f50886090400d819f177222c45e5899f036a093c12680eb1bfe089410d84170d4e373432c8656836b267c1fa82410036067c0748bbb036a27cc4fa89f7134a26a44d689ff14de2b9c4ea8a95069229e45438005017603b46e88a27145627344e089e715362c645ae8afd02fe13945f5866704ce37541f284ab0836107422287071282023c32988a91bbe152c3a8869e950f267c53c83f5003606d44f989a514de0d244fb89ad161a27d44d48aff134609046e38a87000e370c03980430cce09fc51389cd15362c64272849f0e4e19443a586c90f1529e605e8175150d043630c810c91632ee4057863d178a2f2405481b707ea110c120819f116226744cb84db179a2f3c6db8bc7029a1d541428a27139a279c58c817f1ad229e46e5824f0f0a1adc1124dcb833e03a45dd8dc70176099c4ab8d23890e08f253cc01b01fa03b469181b491632f240db80a90c7a2f141fa801b1b962efc30e8a79049e09340758beb163e2c844e289c713da2a8c4584a79978a372c5df861d07ea090400d819f01d206d46e389f3000a02ec06089a513fe29bc1a48dd1145a271453483491776110c1338dd507ca10642228399177a2f041e78a789bab119411e4dd184fe0a1420d8dc88c3b052c0a6861c9b972ee41fa82410036067c07e80ed036a27cc4d289a313fe29bc5738007028a370c3338dcb144e27344f38d6902fd372e1a4827f083637426e1c3f506922fac6ff8b19091627341f28a27083609fa6c6c08b02fd29e65ca88ae916305fc27284171162001c4d789b114ea0f9470784af17820f1445748b180e201cc5de8bc3079e18bc45a461d978e2f0430e887f078a22c2057c63d178a2f2405481b707ea090403680af088e07dc1028ce11796267c2ea817f19f6279c4f687510e9627344e28a27163e09fc3c683490cce) (ReplayFast.packedGroup 6 0x26c5de40ad97862edc0568bbc831b06345db4187830e2eda18cc319177902965e180a51771085e10b8bb881572f0c5db80ab177132866508bb6813b2edc04e8bb8814f2f0c0538bbc81472ef40518bb88317062c5db4317862e2ef2688cd111785027e5de809f176d024e5db8093177906460c88bb681630bac0f98173016102ce0b981f30a7e02ca1ebc2eb07160d6444a83d6856b0bac15a4bf597ea2f222ddc5bb178916f62de8bc48be717cc5e345918b222f1a2f6c5ed178d165e2cd85968b3317442cc45938ba2166c2c9458d978a16345e340b582e614fc17580b4826b08fc1ac8173026904e61ac859b02e604e20c9c193176d06560ca8bb68337066c5db46138c262f1a28ac59b0a29075611f81d483a707cc0e945138a7e144a368c6d117851b363668bc886fb0df45df412d977e04b45dd4127824e2eea095cbc5176e04ac5df43cd977e2ef41e68bb687832f045df83c1177904c65df81311789048e5db8123177d0f0e5df8bb707862f022cac5d10b3616523bbc5d112b61dda0b8c38b0ba205c21ecc38b112a05cc1ac83d887ab0e2c175817306b20f521edc38b05d605cc44a83da833306645db4197832e2eda0cec19d176d04be5e2812f1775187e5e28bb70c3e2f1a30dcbc51792186c5e3411f978a047c5df4119978a04645db4125978a04945db463197862edc3188bc48c6b2f145e48635176d18be5e58bc30c5e2f12319cbc5179618cc5e4463797962edc31b8bc48db31b645e4473b8e762eea2dfc5bf1789170e2e18bc48e572f243958bcc8e732f3439c8bba8e672eec5e68733179131c65e68c7117911cde5e2873717751cd65e2873517991ca65e28729179117062e08bc48e5f2f145e4872f17991cfe11f859b0ef21cfa3a0c779125e1d02398cbc517761cc45e4476f979e1dbc5e34769978e1da45e4476b979e1dac5e445ef8bde2f1a3b8c7790ba21dc23bac5d10ef2256c3ba47738ef2256c3b947978f2e2f223c7c78f17911e563ca8bc897e32f045db8bf1177d22b64568bca915f22bc5e54743925e08fc2cd8742910b221444587a6824f2edc0938bbe9cbb23244824e5b921a0f9272cc83910761cee5e6873b1789395e3ab878a9167248c45988c5118e1e9c32b86d1180122ce68088b318a93956399876d111a31d44928bff09a21b6447f897913111b963728bb8931326244928bff09a22412729c08903013946491888113111b5e31086d69c9f1e543cb876918e1262e4c5876f0cad262e30a898b0d5e195a726c3ff0375392e37186e7178602245dc4e49829a05f2723c14f1359369e6d385e89c8b116c0e0822493af04fc075822902ee03444f38ba313ad29b615f82bd1399183e2c6860e939327245364e438b86049408c800f012a14b42b54e41897e38fe0a68765050d38f6292860e9c7705dc12e80871c73067c10ec21d177138860be8e1396ce27be59189ee9927034c6494dfb8e52195a6e8c62d0daf1b5c3ca4dcb84b6095c25381a513bb27741f249f78e2e263c3c449c59b1e0e7a167c2cf07ce2d1c1db89bd80ae03740074639864a0c7c01682b6878b0dcc1ba832b065e0a341488d28839b38140c040b7870a120c12f40a1816e028431f81cd0e5a2eec5db8627178e19546388bcd00da0f145e084a1029e36941ddc443062712ec6b040b7839a1cb45dd865518e22f3425080a10c7218fc18980b7043e07343948bc50e5a2eec5db80ff0c4e26f42218bb700da06044f68a27138a2a8426f84ad02de12ec6018bc1068a0eea189c1cd0cf60c4c2308e128627073405086390c7e388c5db83cf0c4e2f1c32a867b00da05bc0a68e1317fe0c4c4fb84ad09762dd66e88bc0942727245094b2f845608a41bf4aed83ba388250fcb8716e926f66d281cc916b2bb432948b1880e0ad2050c8b501422f0c0e6872d17761ca45e2865518e22f34338865900da0f441e28bb71782128407f818113da2714550879511622f1c4de8bcf13222cba4dec14f0e8a03fc6e588ac91631db45e7887b897e09a2050c1cd0cf219c46fd81cd0e522f143968bbb01422edc07f865518e22f3433c86710cf61c0c4588bc7116a22b425083c5178221ec6ac8bcf0ad21f1c25e86090bf60ddc1be802d04d2003c54e80e7137a089c50f825a9163073432a86790ce219ec2e888b09a2334445dc40a1839a0254050800f1c72195433886790cf622c271cc11707a2058c0cc4cf399e6060271bcd0d030138d61c481809c671c3c116825a9c630fb43d38e2f88721faa711c00b1c4538b656a8b6517352b0e484890b1659271e4e38ac2965f12f40a78d0d02f11b6e3138c3c839b1b640e68bbb0db62cbc5e183cf0cb2195403687970c7e189c3198bb7178e2f1407f87910e8a1ddc0a68dcb115d38ae25e896e9c532f3c47287ea9b6b36d45e74e27907a389627785b89c47003405946db965e1b6c05b863f189138863298aed16ae07644d780069bff08b41148c509bf330ac55e4ddf8bce377c2f449b18a32304a36dc6db0f2e18fc0e68bbb0c662f1410f86270b2a26c43c8495592aa2f324d8cbb701fe19545e3874517861964036814d0eee05e44f689c51542372c5db814d00da26c26e5c84b1a821ea46f249b1915e0f145e084bb1362110c5138d6109422f34492895693e3277462349b19a92240c48288cb119a2f341348bcf11d2)) (q (ReplayFast.packedGroup 6 0x2f3a464c8c9179923464688bcc838b07145dc41bf977206fc5dd41c39772070c5dd41c1977607045dc41c7838e2ee20f5c1eb1771084e1098bb888ab2ef422a8bb88c1318245e346058c0a2f1a2fac5f5178d14ae2958bc28a4f2f0c2938bc68a6314c45e34c63979e2f346318bc0911b2f1c5e0888d179d13465e78bc1179213445e6497d92fa2f3a4c0c981179d24965e789251799115e22b8bbc88b311645dc445d88ba2ef222dcbb908b62ef222fc45f177111865de84611771085610a8bb898db2f0c5e68bbb176e31b45e4458f9786163c5e246e997861ba45dc42b385662efa154cbbf05522ef2157c2af17790ac61588bbe855b0ab45de4315862a2ef22b5c56b1785317662e8bcc863f0c7c5de432186422ef218ec31d17790a965de82a5177d0a9e5df82a717790c961928bbc97ff2ffc5de4c91977232445db4c3b979630ec5db45c98b922f122e6c5cd178914b62968bc283d307a45dc45358a6a2f1a04acbc3012a2eda04ccbc301322ee204bcbb9012e2ef2048cbb901222eda11cc239177517f62fe8bc68c0f181c5e3460b8c162f1a0b0cbc102c22eda5ebcbc717ae2f120b2cbc102ca2eda0b3cbc702ce2eda0b1cbc702c62eda0b6cbc702da2f020b5cbc102d62f1a396cbc90e5a2eea463c8c717991b7e5e186df17711b863708bb88edb2f245e7876d178d14965e385251785162e5e3858b178917ee2fd8bc68bf317e45e345ff8bfe2f1a300c601178d180e3018bc697c72f1c5f18bc297c32f1c5f08bc48a532f0c2948bc68a6714cc5e34169978e2f040b48bb690ef2f1c43b8bca998f331c5e7487f978e2f2c43f8bc090fb2f3c5e0887d179506260c48bb686370c6c5de4185830a2eda1e3cbc1177a0f1c5db43d1977e2edc1e88bca98ff2efc6b48bc087932f045e583c917790f4e5e58bbd07a62eda1e5cbc117960f2c5db43cf977e2f2c1e78bbc8b97172c5e245c58b8a2f122e3c5c717892f765e18bb717ba2f12619cbc5179230cc5e14c6197922f3c5db8c61178d2fce5e48bf3178531266248bc8989b31345e747918f222f223c9c79317911b965e186e51791086610c8bb88da72ee43698bc28dab1b545dc46cf97921b3c5dc46cb97921b2c5e145678ace2f0a2b2c56517851b9e5e486e717711b7636e8bc28dc72f0c3718bc88dd71de40f9853f0dd504ce5dd8bc502662efa094cbbb178a04a45db437b86f62efa08dcbbf02362eea08bcbbf022e2eda0c7c18f176d04865dd8121176d060e0c18bb6822b2eec08a8bb6823b2f1408e8bba8bef17dc5e348ab91562f2a312cbc3176e18945e3462197922f1c3108bc28ac7158c5e14619978a2f0c30c8bc698472f2c6118bb68c5b2f145e4862d178518ee5e48bc30c762eda622cbc91af62f2a60acc15176d188e5e58bc30c462f1a44acbcb19a22f12313cbcb1792189c5e3463f97962f2431f8bb68c532f245e38629176d191e5e58d2b176d18ae5e58bb70c562f1a15bc77902e6166c2e888950c8d08fe1ac82b6826f08fc2cd8173026d256e5e08c45176d0f761ac82eb02e622541ee413b847e0d642cd8173027523d663f8bb69123256c47a453b8a7e14ea29ec5d10a7914e62e8853f0a710e2e1c588950ba22242447c38b112a256c4474c37979e30dc5e048d3925e234a288c59b0a7e1442308c611178d0ede1db8bc08a5f2f0c2978bc497ab166c5ea8bc6925724bc4954bd98ba22f62449c38b0ba2256c449492d92b624b2637cbcf18de2f22634cbcf17822f1c6348bc8847708fc11d4c5b979a2f3c62d8bc098cf2f3c5e08c671799313e5e68c4f179d220e5e08bcd11062f3a131c2631775097e12f8bba84c309845dd426584ca2eea1a9c35317810d561ac8354869b0d345df4d439a862efa1bbc377177d0ebe1d78bc0869f0d3c5df4347977e0d1c5e0435186a22f021a5c34b177d0d5e1c5835692a7254c5e643b387662f021d5c3ab17810eb61d68bc087530ea45e0430b86162ef2186c30d17790e961d28bc085a32f041688bbc85cf0bac173430986122ef21d3c3a717810b7e16f8bc085b30b645de42e987160ba216ec2dd17810b5e16b8bbc85ab0b545de42db85b62f02188c31117790c3e1878bbc85cb0bac1c582e485c70e2c17582e283df07cc0f741ed83e607b20e8c1f3047e074262ccbcf18b22f02231c1f305d6118a1a2cbc1068a2efa632cbcf179a31945e044cf979e133c5e044d592b613521d8c3b11781134e1c584d298e72f3c6398bc88c1b18345e346158c2a2f1a30bc617178d31f65e48bcf176e2f0463e8bc68a1b14345e244ff978a13fc5e14be9978a2f1c5f48bc28a1314245e2455f8abe2f0a27ecbc509fa2f0a285c50b178914162828bc28a032f142808bc28a07140c5e145078a0e2f0a287c59b0a7e143a625cbb718962f02193c327177908961128bb8844308845dc422384462ee22b7c56f178530066008bcc8adb15b45e145738ae62f0a2b8c571178531ae5e18bb718d62f222b4c569178531565de8bcd18aa2f3a63acbcf178231d45e6438187022efa1c3c387177d25664ac8bcc92af255c5e64385870a2efa62bcc57179919162e888950a7e166c0b986448c831de42e8859b112a14fc32046498ef205cc2e888950a7e1922321c77902e6166c29f85d10c85192e3bc88950a7e166c0b9864a8ac315845e1409b9786) (ReplayFast.packedGroup 6 0x15cc3f087c50f4d3bde3628cfa9de33ba438b87031de23bd644a85cf18423be40f94ef19de23ba438d871700661c0c77a87a3104217344fd803b0a261a0439e4ef59dd21c5c01987031dea3bdc2e68ef98f8a27ea77bc0e50b313bd67788ee90e361c5c019870313f63bd477585990b993bd64fd8eeb00760d5c28984830d020982779c7c50a253bc638b8eef8c5e3612534cb6514d12c862f38adb8aea172a4f6c14f097a21ac3a984e515362a845518ba316ca2c8c56d89ed164217a40bf85490f1500ce3818381070a00cc7748eef05d62562777c38507020aa477789971ca93bbe1548ee901d21c0c0a58e55115e07cc3a9817d12ae27b44838b65174e38aa776c9ed16ca2e9a775c00b01ca03842e585cd04c218bc3e286810a253ba638b871b02653b9e09983849dcb16742ab4ee3881e1f0c11f4ee18b2e184276fcd5906413b7662b8d129db7302c4574ed990fe22ba76bc81f090a0d5a76acd4307093b4e76982a71d9e003a769c9fb1da3046c096800e9d9f046c7624ecd825a3b02765c3b7076a344c1548c790642324e02b8c929d930d643e1831e9c5f256445788c51a2518e61688d130f4e18e402b8063064a10cc3f54639877218e4717837b063d3b1e08f8ec5868e0e12761c1311d830a9c4fd42eb8f860baa521ca4303cd38be4fd8385054a0a9c15483451a860d1c1f6800f0f4e09cc19289bd00ba38ba75fc2d505ae003c1a787a69d7b03841324ebb864a0c7c01689bd876e26f41de4eb980b2110275bc14d0bcd3ad641b88a49d671ba42b84eb1802a19846fe4eaf8fc60b9a756c1811d57384c4534ea992b21cfc33c85729897216c6254ea7907a1ee44a64ea590fe3082751c5290c213a8666386149d3f2ffc1934e9d9216252274dc4bd09c93a6604687f9060e229c74bca4717062d8274ac58b1d2714d43d34e919732296a747c32d14d93a363568c709d171b9c4824e89920e2552743c2b907413a1611382849d0704bc0074e81854a0c7a73fc9c9175539f61f383e911922ffc68088fd1cfa22443ef88ae9cfb23241f48bff11fa22bc73dc97512a539e639e80d504c5143e017850e9cef053c0be4e7599ee05f2739c2a51cc139c61938e6f80b60ba2736c7390cad39ae3118d849cd3102c207831e9ccf12742744e658d422f52731c1150242003a730cd43070138ae4358e2a9cbf12ec2724e5d8ea612f4697cd2f0f1539664e483a09cab35044574e518f1a393e65f84e89c9725d44aa4e458642101c1924e438812103418f4e3d8246256a711c2d3063d383e31f8d849c13344c4574c478e062562595c79f169e2dec5954b6390fa22ba568cb1b163e2e645b28ad116c638222efc27f0bbe0a0a5e7c5b909da2f3a608cc11188d3826413889f101616da6fdc81516be2e645a44deb94422b565b28ad49bcf29d46234dd185a60b443d3800f006a1f1a6dec1231932003c16883209b5b24b44a94a71971629c41f24da38a3a36660f38de707c935ee168800e9aeb0ab41934bcf8b7216dc2778b96979b1b4436e8656978f07cc4564bc388221a0c0e94bc181d2040407e873b04c922165e3888517812ef672e8bcc977739645dd48b397862ef45e688b3179d2f265e78bcd17762f245de8bc11caa2f1a4c4cbcf17822ef45e6898917912f2e5e38bcd1ca22f3a36bcbc9178e1b5c5e14bc5978e2f347278bc893172f3c4c58bc6977f392c5e44bb997762ee47228bbc8c1f2f143078bc6976f2edc5e28e4317850bae1758dea91630bac45840a197962efc0508bc89a272f2c6898bc0944f289c5dc4d599786383c5de453f978e38f45e141f3978e35645e5417383e605cc29f8e229a832f3c6a08bca99c333845dc40b7977e02dc5dd4b7596ea2efa167cbbd17820b3c5df4c3d97962ef461e8bbe8db72f2c5df8bbd178e1b6c5e44639977e38245de40af978602bc5dc435986b218e45de4c81977232045de4985930a2f3a2e8cbc51bf62f2210fc2eb0a7e05cc10f416f82e617440b74d6b978a2f246e88bc299572efc6558bbc9ac736645dc4cad995a2f224c3cbb7177a2f2c5df898717812e565df8bc117962e545de4bef97722fbc5e64b47977e2f045a38bbc8be32ef45e685f1177d335e6b18bcc8c3b2f145df861d1795300e6018bca97cf2f1c5f38bc499332edc66b8bbc8ef32edc64c8bb8821b2f145e1810d178d02a63bc80a89ad336b45e64d4b97962f045e38da3178935265e68d49177116b65e28bc30b5a2f1a488cbc7177a2edc4888bc08d232f2c5e08bcf0d222ef269dcbcb1a962eda69ccdbd1799099e5e282671799330e6618bb89a3f347c5e14d2b979635d45db4d19979634e45db4c8b978a322c5e14cd1979e35ac5e54ccd9a322ee2653cbcb179e34ec5e34ca5994e2f22643cbb9194a2f22642cc87179d320e17581f3190924be6418bc88b371de42cd892f199930fe5e58c3f177d221e4438bc691172f1c4458bc091132f3c4448bc090eb2f2c43a8bce90f32f2c43c8bc097db2fb45e34881978e22045e74c0b98162f2a438cbc710e22f2a437cbcf10de2f2a494c929179d249e4938bcc92f725ec5e74923979a248c5e741c983922eea0e5c1cb177525d64ba8bce92ef25dc5e7497992f22f3a478c8f1179d23964728bce987330e45de48cf919e2f32462c8c51799253e4a78bcc876b0ed45e048e991d2)))) (q (q (q (ReplayFast.packedGroup 6 0x19842018348965316345914b278dba3c52591c5cb0c2618443548736962b09e43c54b0985a626f41924639879e18e254cc1171b792a2e54c8a8a93c72a644f149fd953227f251dca991475295e54c8a5694132a645044aef962a2bba581cb1516052b2e58a8aca956f2c5455b4aad962a2ab24f2cb1513c9281e58a8a06960f2d5c5a84afd96ae2d02564cb5715912ad65ab8ab4946f2d5c51b4a5396ae294a51fcb57147d26965bd89a494fb2dec53e43e596f60f924d5cb7b13552bee5bd8b7895f32dec5b64a3596f628d2574cb8b15d129ee5c58a7a800f2e2c0034ab197162e22548cb8715212a9e5c38ab0944b2a9c51240d19646034256bcb2315ad2b8e5918ae294472c8c5114af796ca2bda579cb6515e501565b28054937f2d944df4aeb97062baa34fcb830d3d29fe5c18a7e93a32e0c4e849c39706270a4d3cb83134d20565cc88148f7f2e643df470197321c02337cb990cdd11ee5cc847a880b2e6420249cb9732272a013cb99004d2a3e5d18a8e951b2e8c54649db9746276a4e7cba3139d26ee5d189ba902b2d2440a4af7969620523dfcb330f7d2bd659c87be95e72cdc3df4af196761efa575cb350f7d1e7e598879e95d32ca43cf4a91964e1e7a380cb090e012a3e58387008d3f2bf434f4a8d95f21a7a541cafb0d3d19be579866e95032bdc3374a7f95ea19ba329caf10ca529f6575865294f72ba4329447b951e11ea539ca9108f5276e546847a88572a0c21549d9950210aa4e8ca7f0855273e53e842a880b29ec20243e594e60f92068c9db01a1272e4ec80d080ab274402a49c3939e01524ddc9cb00a9009e4dd8026937f270c01349a7937e009a003c9a7000d310e2668c428c73003431c4e5d8f423c1a459cbff1165313e4cb8e5c930b11f44c247e58fca313a765c3c91d953dde0a68fa69c8f21ac7234c23984618fa6dec3c71b790b3e1e082ce97eb1adc5fa45678ace3dda793c0c91e4d3a061e08e809e271bd478945ad8c3216b2764c4a118ad39ce1e08e72976f17045db4d198c8e3462695c14d1a5539a67348ec89f8731fc7674e23878e388a6e3c14b1b8d31062608c409f83186c7d84f398c423ce27acc3cd1eb13ac61018eb098e71b346394fbf98fe36127dec3c91b0917c622e85f09a9b09146a64bf187862fc2726c0211c9924be4cf892e9f7702bc2974fb98da615a2741c11d1d053ede0e186568e6f1cdc32b4fb58b1a18427d9c6e717893ec678285d10d9e3ebe3b487949f5b3c347d5ccf91cad3ea615d83989f4f1d5467d4fa589fa195a7d1c92512a93ce63718f389f430a3c1b84f2d89223cb27cfc32b14ed3e7614683069f3707743a882869f333cc46ae4f9783c60a1a7cac23f06413e4e0eb8286881310b4132873d08fe10241f64f9180da05e27c7c6a30ad9293e5c58a4e9f1b1b8c2b54f8b84b60a146bb8a1c97432e8c5d04f89834209727c3c51d0ab537e66fc855c9f0b1e543968f838ed6195a7c0c67703a53dfe107821103b607640d181a106fd17562db85d50b713df65d188d517432e844b84f7b9ef2049408c895b0ef2066a7bcc19d033205843bc4f77812a32842b2800f0232171a507ca0f170628aa501cb7b14053dd63738f389ee705ac0074f71812e0b441924f6f8e2e3db63c48f6b99f205f273fc32f121221844b78e7f073d3da6280856c9b171e7c2908d8b16513d9e55b8b1514813d9615f82bb1a512aae28b856c94c72d5c5554a5b9e8e27a44f38b991746296c5318f6389920f12793c14d028a3c9c2c44f61810e06027afc123001d3d7608b816303312bbe57786529eb7241c4b74f598336066408b8c989eaf076c1074f5581d20e127a9c13d07793d4661f808918893bfe2db85b90af215ec27784f11399396e3de8efe94eb110c46a8902935f076c0ec81dd000e269c4d78b8b16ae2ddc53a8e5b192d3a061698e809e9f34044484f4d963e1e227a5cc0913d13d2617b83749433286458a8a549d4b189c7524f47810e05da7a2cad914c32a9c5304f4386e63d0674889e89e7f0afc1824f3d80ae05c2747ce8f073d3cee36c8f398f2e1e543968f378ed2195a79ac5770af634fa799c6e30ae53cc6335802303793cbe2498f2d86560dca795c28d13a929de53b83e49e5315a42b9805d0a793c9e4db8acc9e4b0e245cf4f2399f21e32702ce051e413c763ab8f1c9e4304040c04f1f829e33ea495cc0f13be12044954f1d829633ea78dc1a3034a230a78cc4490609349e5c38d2692ff2e1c4bf4f1791ca23ea78ac4fd0ad13c4e3aa87511e2316246a9c6531aa62b1a787ce3516493c360a5817c9d1f0e841978e8e9e172fac0ea8f09844600ac5f54f078dd23bc43f289029e0b1b9c3cb4f0391ca303a780c8fd1206231c3754ef18ad23bc42b84eff8f5e0c1a77dc1dd041d3bd6338873e9de300bc28a4eeb8eae13340a582849d7b084410787850cce07740ed87050ca62bbc58a8a7707ca0fec146837480671c0c0198ef11d7a3bec77a89fb1dfe3614457895703e63b5c3218eea9dfb2a7c523cb83148d3bd677d8ebd1de200cc19487030e323bd477e8e551dff27ec4ac82a905660baa77ec14f097a265c435839f13da298c1298ba313ce05f277dcef100661c0c77d4ebd9de200cc3818ebd1df7035c76b89569d7b3af438c8eee9d7b3bc4019870312ae3af476b4ef98ae2) (ReplayFast.packedGroup 6 0x39c63d089031ce22412870c51b0bc93c7e0a7817f19ee2a844f38ca91bb2265c25e875310d638ac78f84e71c0e17a44b886f10d721afc28d841d1ff1437e44a8d84a1bb26dc69090a70d721afc85488b50e921e22853c78b214e1e3286dc58d0b9139c63e188e91ce1354e6a98586a1b331e486bc3471901435650381e6a1a7007c6eb50bb89d22a7c5508aa3195e33dc65e821102fe1e2c3c6801b028642ea31cc38513f643446a18345054a0aa431c50d19d863b1c00750cf896a139a31cc63907d9375e6eb8110a19b0b2c83fd07f03cd432e84882cca19328ec55750c7801e3204862c2a7064d430e1548e54a1831ed42ae50bf896e139a85ec4b11b7d411624b848b1b7d260e3899045130542ee3a3874d0e26411485488b5136e298c0a48db1930636c40bf50b9844a317c35381f0a08b146428e9044a16f1d540a68f6b0f151df642588ae845f41e43be874d0e8e41ec12d8aef19ca194c53b8aa9045e260c28e89b6a16b0cbc4d450b38a1a003a858c5750b9142be48689091a5142b67488374a1571e8c3d08892a1531c4c3838652a14f1c4c38390a58e9e194a851cac10ab5428653188b4a13f1d3c3a489dc9e3f1d4c78f509d9566357284dc0ed182d42666ed85e2a12f36fc84aca3705413d0e0a080ed065a3d0c0be50938faa148a848c0071479423e28c8b2ca11b2e3448f508b9ee2003a844c7130ea22bba843ce57210b12fc67850838b1a184a840ca5d1541330666084e8968314a45a0507f947e281283ec7530f1541ee0818f8886ab120c1aa5079834a1c5412e50578e361d5c54e8a9b154630246548cbd1c6609744b887870cc21a3453d905720ef2bfc3644e9d8e0e3a7283ac58d03e641ce27f85c8a0e3322c4ad506f921a25ba836c19d033232844ad4b41968207ca835c32f123d41a6435815d099a1d5c8168a9b1aee3364654824f050e0e7c1d089ad1c5625c437f869d009e0cbc212891f03ce28245c95067846e148455a8a16a0cb054c831c229050917fe3b485d10bfd41863c985bf1b5d417e3878e9ca0bb02440cd505b8342020c1085059865a03c41b950578e3612a412d825d045a41561148c52a0a71c6c24e8997097e1d5c8168a9d15362a8c6048e91194632a465e825d04b61e1c116822b04521b1435c86bf19ca22d432989f316d6348472681ad06ea37cc3d9883f1586219c46c8970a0a3068c108504f8a361782826c8b71201412e23c8236a093118419350478012002c0b850459a421c4c38388b4a08718dc6c25041851e0dd281fc869073d40f61978863073d3e567228f94a0770a9c63c503989760a14143822d045208ac45a8a530682359c1cc82bb148540de01689faa06b127c24e873aa06713fc6a0503190122522817c19d0332058464c502d893a397a815c5d10d9f1dac3678794a0530cac1978d28a04f298c6df502581163ab2811c14d01d204cc72489e71aee33646ec8285073e3adc066822d0456204c1a0858720432b2c52a501f936e40765668586a03723a4481501989fa1b8c80bc657202b1dac3c7501380c2017c2204eb980b63ae2808c571001e14b432b500f811215c27e4c0571f913716036809501261b146e248219c36039470d88210b31403646388c50a253f8e397861b1fc5402e42b8851183940264928956a00f1c543848652a00b186427f85c4a00705b404c8b578c3214a45ab41358012003409a5001824a04640074fff82da0b441de4ffd94c22da27fdc88711021e9a7fccaef1fef2dfc4714ff5979a15c27f9c285050e08a41158ff183b60dfa7f7c3a1060a3fb65238a669fd7059c0b1800e9fd31e247f3cc9f114d3f9660b89b7183a24543294fe38db21e3c3b48fe18cae3f7e46389589fbb21b44d28b549fb7199c5774b8b93261d5c3c44b658c36172c2c68ba316da35645c58b7a9677186430686150b1a356459d47358c32195c39a8b649fb322d43298d21141204fc114817d13ce35dc14282810996079a7ebcde30ede303a7eac7f30fda26a27e9c8291fa321444524fcf830205fc07680f9028a34827e6c23907d939a673489049f971b645c1c79717061e527e4c02f001d3f1e0cc819d02ce058c7e2cca1001d01662e5805902193e9e3628db9113d3e360cc819d02c63262783c14b114e3bce709817e8bff1da42ff86570ce617126dec6e30f1d2d2e2fd8b4a97d316ec2b24ba38b9601643efc5cb12a21634371852e8acb2f342b440598bfe17ec40c85cf17ce13fc27e856500b21e9c32b87df0d692e6636c87948c03110c11240638c02018c5c5860d0a4a17442e585c501a600d40074b8b80c617f43718be90ad5018e0318b988c031da43008b8a97331b8c2b84b89971214a42928b8b01b2003c3718c8a971717447d285c4971318442de8f8c970f2bbc45a8c1d052e34825c1c7690ba12dee5b686150c2614a4292858d001e17445bcc5010b9d2db63b485d10cae2d9627e85ce96af18442de86e90ad52d4608f8131001d2d2e2de856c969300ec7794b3b8bfa180459d8be90ad91b7e59c85fd0dbe195c3698570967701842948b3b168313fc2b64b3b8b161e9c2b8856d0fd613f435286568dbf13f436f856a967317242e584fd0e812cde3368348966b16b43084b339932003c3fc8ca096631c6c4cc883901fa12a40c089e919ee27bc6048ca3163e2d9c12e894d0f1a)) (q (ReplayFast.packedGroup 6 0x1cdc2fd8d1ea087410c8948e82a27729f40d789aaa00b14942fd8267200944e61d0913794d228b2898c0fd2261205e0f984ff0c5e44cc74190750b9202bc40b5135865e0e6a899c62f01322d02898c71b1ed944a6317809b1681410e0f984ff0c5e41d42e48b4b9ab2205e2fd856c877713fc80285cf169616346ac401b80362d8c1dd801b115e212c40b8e552086361444a814d220217041c289fb06520aa404591278976362240bc01b16c622bc82183bb0066006c6c28895029a212c40b8d409a9712bc27248179a96022c4ce817f1c0e33f467b88170d6e2a8486f838513f60ca43e18d89120a12d425784431be6446624d84e8a1bf26740748133094243ca6a5c2a913f603a4099899d094243cc03680892091006e45790df0776006c6898c0b1a96361285dcd490cad352e4628c571b5a170431cc3450709006e45783bb21be344c8938d4b0ea6265c8218ec70c7244641c289fb068a0acc3e182b107da003c20a803f22521b1422890bb19f61e2c24d848f02862c9453b8a130712305c108801b030144a651389050d6e3dda31cc3bb21be449c31c8ee9225144be222912d8972139a892c4a1224944ae1a28bfea253410c86f8d4b0ea6265c3c48b25071203a40a68178a24f410c044808b224211845a88b94a1771b1422890bb19e544964cb871b0f122c945528389223a0604891c0f7182d4486044808b223f11847b8511981d23ba40e650dfa08644640458f1f21bd446625e9043132e0eec01988af1b0a212c44a814f0ea63c7c3c4806d01122c9423089c91c5f3a1c19249838e8a184a422c14b02fd0eee4228b63108a260c82183bb0116265c71786b72231323e3a98997011605fc70389e719ee37645509103223a194c60b86ef191d447627484e50896111488dc4b314ed446682188af1a2623144828443222a445e07e849d19e5445639d89589c5f21144c18d4b0ea6265c82183bb01161e2c5928389030203f47174983930621145b150ed99ee42a455084e509d212c425b90ec9307437c24f899d208621141dd808b0ea6260c889c6b90d7e44443c48b1b164a328c55284e92206112c5b9865312161eca888c49f133a1c1c85488b5221a440c07680f91542348467b8e10a207139488184e8a21b38dc6799103897212cc876c44b1be5392e1338958908b410c1dd808b21be053c881849d108a11441894845a21a440c24e904301fa0eec04590df029e05fc67b8b1f13ce37644f48e91181243b44cb899d1c961ae435f878104ba096c72a88af0f52334437e88449c971e143818e551c962314887cfa3144d44363aa90de908b29f46728b4f13e639341b68375065e2112885c8c51ca9440e876899d132e440a6d1c6fd046a368c2f151099402079a7cfca4315de3e7c6b35051889e4142883c237220b286c56650eda0860eec04590df029e3c7c876910301fa127471b8cf321e612d4257844b0e2a1c246f986530d721d3467d51038e76440662b8e549c97395472588aea1db022c0a7817f19ee2a8424f8e1f09ca112c22284af1be643ae40b8cfb1c0e3d3e35c90a8902f1d343a390a90ca61afc67e43bba0860eec036808908c20c9440b80fd093a43ac876827305a6352c34884610ea643bc38d88af1a2623147a78c5ca1df1e2458d8b2518122a9412e84e907ea440a875c99d132e395487588c51a02099a876c817093a410c07e90ed1b0a43bc44a814f02fa27a467b8c0915422c7c12d84e509d211c4873c4b521cd43b640b849d208627b486f4817a1da205c34890430776022487688171a9601b4230832505a63dc4193807f00e638bc3a9849f22021e9c3ff814d097e421c272854915362a8c6bb8dd9197a093c2f187890de6033480f510389ca13a420b84b31a2944063a982af001e02ec4db84bf210e139435c8aa321ff42a467450ed933a265c8764817902e0eec03690430112118419383251caa1f0c7388d0121c71b8432b4817877601b4821808908c20c94871873b1b0a22bc44a87e31126205c4ab50e3897a410c1dd808900da127c4f68e9b1536336487150fd8d7e194a871c89508c20c9415c90431842212c0a583a08777410c1dd90f721c603f424e8e37097e1a4287dc6b7120943e63c4878d04ba1a243a486bf07ea277287bc9970d21438e1dd90e30d2143d639d8edca1cb12cc8724983a086258c4c187a91a25438e1dd90e31c5f1cec71750e3a1be410c24f814d097e341a4c1c49f0ea61e2c67d896316362c9409e8149028620fc7488aa5071213942748181095a105c25980f91c36305c1948a7707e60dba4b1c49f0ea61e2c67d8b1b164a2c7c0a4814319462a941c48ae1158213942748181082e12cc07c897f182e26dc5548a7713060fdc4a68947105a258c485879f203e413a1ddd04321be053c78f90e301fa127487790f3133a395446290eb04ce0eec68050f3829e05fc67b8b1f154227a46048cf309ca43c625a84af21cd43be381871b21d5439e12e87890f1a19841fa86890e8e2772871d04321be3c7c87190e7133a43b639d90eaa1cf1b1482190df1e3e053c67d8cfd0e9a1d1c38190e721d7395445788c512aa24944ba90e997fe23f2873c14f02fe33dc550849f0e26139470f8aef096a12bc872c44d14ed438e82190df1e3e1184871899d115e1cec72a8e4b918a392c62e50e3a0863ddc35b8e551cd2) (ReplayFast.packedGroup 6 0x212c455887f1a261d4c3d4914f0b82022c0c0910d12c633dc35c8b1f21521e222e0c99d09fe376a170c12f05c2170c43e88ad0b8243ce4ab8925124625646a2c8c711922314466865707da1e9c62d82dd1a8943c64928a27235543be22184512355170e09782e110fa006c63f849d079203a42e18b5685c30b8400d812f18fe12741e480e9132e1d4c8a790ef102e022c8cb8181221a33cc8c284b9096627a467b86b918122c7c80390f8902f18bc37488ad10f2344c27f88c50ad23ca435788fa8b87022c0c08cf7163e27a4604899d0e36465c679878d0f12096c20b847108961ae435f86f913b90b8609782d990fe04d644a88ac825f006c1708133025e3a0c1ea8817026a1cec2e1895912ae2314771892512461e9c5ff82d8826b03a409a814f02fa33dc55082e10266267486ec49f1cbd23366f188e90cae23341f642d985b223941918b4180ba1faa40bc0e9026a053c0be8cf71542279c65482e1026621ac40b4135912a468444a82e1026604d4074899721ba469a170c0e9003643cc0a7817d19ee2a8417083cf093a45f41be85c3115a17045a090dfa0122ffa5a0c959118e23244628957124a248c1f687a70cae23a416b8c010d461faa2e1c01b1a8223144ac88c50b86099c3e383151a010df60a7817d19ee2c7c55089e91812267438d8d0d21e213a2170c13500360f5404590df1e3e2d4400d837d1682350445685c119ae255c4ac89251246231c17083ec968323145a08c56a1e722548d0889521e630f424e80e9132e12f48dbc14b1a1943ce44a91a1003603a409a808b030233dc55083d506fa265c25e919704d243ca8d8d00d12b143ce44a88ad03e63b244628b418b861f1a09ac0e9003618bc09a81331d060f5404d88ad10962d040a7817d13ce33dc6ec8ca91542205c6a084ff0ada145c29685e50e6e17162ba85c4902f265c25e875322fa25bc24f90350777241c4ab4135803646dc1e78135093a03a41dd8817236218bc8d788ad00da356418b8d4101b213fc2e287c70e0643cc4ce88c4a36f006c07483bb102e46c431783d5010e0df486f88ad1a8213fc8dac8c50f8d46ce1288210a1bf3ba486f51b1829e05f467b8b1f1542279c6548dd919b2265c25e886b0ea60e8427387890bd225c43c587dd088e1c54384868d1ff1205e1dd814f003603a40be8cf71542205c1ea849d026a34448d7917d932e3a6a40bc3bb01d218bc5a88817023e02bc456886f22f9205e0a7817d13ce376443587530bd2145c04c43bb8c5e38ec4cb84bd102e46c461e849d1d362a6c6bb8a9d181203a445681f307761c0c83d825d0346052c3ab8ff3850e07647f951b181d2006c1ea8451010e139c5508cf70c3a05da71dccc716af18bc45648178c5e2d5c61e849d1a2246b44cb8e9b097a205c4564b57897a006c1ea811f16a202bc5ab861d0eae017c8d6899701d23ba42508269153a2a845518c0919ee32f471d85378d6e1e1a170c7a70cae23a429b82e10fd540ce81988aca35f18bc4568d4110ea13fc2b685730d4614f28d6c895115a07cc27f90050ad946ae4ab8959124a248c46288c70f4e195c36a8c00a3531b546e751a78e7625648d2c8ad118a07ca8d1c5170c19468666388aca33f1bf45214f7d9efa240a8cec4ff0ac9026604c8eb2a2e32e844f34ccd843a33340f85133a2e2195a5abc09922662d5a8cdc90910be25ba8ccc02901611b4e04c86d30a5a15c28cbc08b1c6d465603f8026a2ff45fc53b519390ce30728c8caef1722247a8c7c2910f7d46366548968a31701fc6905189891634a286ec4bd093e3a6c71b8aa1154601cc03f8cf7197a05f40a090dc905b0cbc41683728ceb19d43e3516990c245a28c3c7a90f4d4616787878aa3073bbc180518185220dd28bfc32d182d45f6374852ea2f71b946888570a2f32cbc12a51778142195a19bc007066e29c28bac909100e25228b9c7450f1d45c628485c50b9e03642cc516f9d2229928b6c14d097e3436686817ca2d7003c64082af064d45a6197882d121220528b3c6b70ab945961908327085e0ba28b1c9091291458628b85e4a2bf26ac68e83e4a12324244b74b89a1220b2a031c06317122dea8aec6e50f2d006e00d86331b093b9e2508ee6a2b3456c8ac807100fa26da8adc0ed028605f28acc18102fe03b407c8149136d2c4e53e8b12a2af400c5a851558e0640d4727ce4f0f11018670d8061076d454e005800d016144c62808f7382da3dca892c45122232a94274501d82fe33dc55089e71bb21d4c70387070e2633ec24f91110d1617a42f1910310be4072877c753093e03f438d91310f1243bc0a48143164a4494552807d22a3305c88e514f88a2021c679514d96362c946048aa50712097427482010301376e3a986e90ad215cc28b805d00da02bc68880bb224a3a0c2e785c90e0615d43c48ddb0bc144963a99125029244c28a5c1d704454526435814f0ea6263c25e87891c0e2c9458f89c9154a0e2457083a1073e09a40be85e900a603040098dd6a28f13344b851459be642a28a1c9c9073145061838305052229b289fca2f175144f64d48c1d116a08cc60b51299a4e27cc0dd4eef851e0a341bf401b80363bba821c06d0d6e15c240bcaa119ee212c0a5913d102e410c89480e91e8d44f654d8cd907422a8467b80fd02ee011482b512983e613fc31780590b92))) (q (q (ReplayFast.packedGroup 6 0x478c4cb9068877717ac09789ed0c6e410c2e584bd132e17ec3a98b571032224c3f090ab1a320eec27350ab81563aca1ddca9b19520eec7155043803627b48ee4d098e06334e81a8cd29263056c15e83a08bd7006c4f683d107a618dc2fd812f0bd6265c3a9849f19a61c0c2e585cf0aea13ac49845eb9a1217ec4358753003627b44cb84bd07a2127c74d8a9b195225c446a8e2b12162a8c65e8dd919b20f4c31b812f16ae2f742e585cf1032224c2ba84fd0f9217ac35b890311f63c7e20588d28bd7265c43587530f0e1c4c0ae85eb09921a647fc4d098bf621ac3a9801b13da265c25e83d1093e3a6c54d8ca912e223545518cbd0e061e1c35b890311f6102c33d88d321562d5a4f6c5fb10d61d4c00d814f2292265c25e8d0913da3c7c04583cf1ed6255c4838e2b175627241c4839f06c205f2684c9970bf6053c4358753025e18bc5ab91d700da410c2e587030f122f346848b1ea087053c43587532085478e4ac873d037e40328ecc48b14ed3dae381873b0f1203f47b551498bf6006c4c7914913da3c7c24f808b079d45264c785fb025e18bc8a451d782fe381c4f391698e06376459050438aea20642f3889315ca37643f08389163205fc821878aa0eb234c4824d0995c215c428b85e88c3b16343bc45fb8036475c30e85fb07a2127c25e83d3131e225409790750b9e172c2ba88ad03e6180c3d487c10a12195c3438d0123b2110c389870709c22bbc54e8a9f22d2291c60e87f1057e0c1403681948c3b225409785cf12b21f045e345fb931e475c44a812f0036173c2e588ad0bf6180c2c681f300b21f042868509001e195c6808443097a139c54f8caf0c3a0c6c187846100d61b140448d088c3b110c00d84bd131e139c5508cf701160f5430e817ea3c301cc0a3817ea3bf0a4418351d7a3ae006c8eec3d1206a1c0c8ecc99723b941d644a88ad112a04bc0f9907509fe17242fd856d1f8b02547e251d78e06225400d91d90e76099c8eb88ad03e62314680844323be0f3c23089970112445a8efc997011647028ecd1d7131e1c0c00d91d9079e127c8eec75719a5476e44888faa3b3022c4c787032381475e44a812f16ae07cc27f85c921ff17ec5f450b3856a0e1a80ecacb18391b4e3a9849f09fa140480e800f007e195c34386d308a2453c27480ed01f22a8c4db90fea10b03e44e6501d8176037c07280e3179a163c036814d20393a4e3a9849f0e064212285d0b30cae142c2848e93001d47563ab9085a10a1e228e9c6c51bb544c62e49131164547460b6800e9263127c43587531d36334c54e8a9b15461c4c38391691bb232a465e85e70bc238ac3c5815502b6146428d8547126224d45618b870f7d473e8518b1e99a7334c74d452d8a5a02542b8514990d61d4c25e814f22921c0c2e585750bce2b945708aa5174e139449c8e2aa2931d4c8a48789093e2c945528e9aa39b26a48e5c7f1060d463e3fb918ea393075c10e4b2982c62ca28e3c22d0e01471633c8740a387110c27351c18eae2ce60a58e0696472ce4591410d821a173c4a88be700ba13f427f87a700b6195c8dfc8eb0fd51b4636885250ad215c42dd8fc90c213ed62c685c90cf2195a660c703206a3302479c16b1f690b5e16b88f30fd546f624e80fd1a1942ce298853321661e9a837c90d12162772261c4c320dd46ee1838305057a3bba8dcc8c70cad46b628c86bd0ab5469e11584c10509465e6f189de8c172fcc6b5876b0ba1060e28d8da6825f04bc31988ad025e18cc0c1872f1891060e0c1884b025e18cc074801b228a1d9430583d107960f4c09490011322127c25f887b02ba00fc73f8a9d15363a446bb8cd919520a1c14289ad09920e844b882291dde0afc34e837511c620fc4d48b7ca28b31242e890238ed61b343ca460b8306212c00d87650c1631fc25e90228c17060c0748991093e45b20c1c12f0c662e0c0c186cd0c1617443c9510d80fe305a830c76b0dc63ca25dbc6b70f1d17fe0a784bd1a190b960a382e1828234820c1cb830bfe2e0c3c990610d461742097cbb7025e400400d818b07a6060c31b83cb115a0b846638d4110de21d446285371bc6340447d86a30d4e01ac21782e48a6f099c89942e1976e04bc31b88ad00360f44094849d0796265c8be8aa3197a0b8429b87530f161b148344537893a45f45518cbd153632a425e8997109607cc462875712de25c448388d512aa23ec381853685c3006c09783cb02520f4424e917d154632f454d8ca9132e2edc0c591ad0ea638ac17083ba976f04bc094801b07a218dc1e58bb7115a3944663505789d22a8c65e90538eaa1e22728c71b133a1d543c48b25154a40b26edc4511ca12ede09781290036400401f83d1079603a4829801b025e0f44094849d01d20f2c8be84bd133a400401f8b571096415a2e0c22b1be50b8638182670a6e2eda097c12f05c217046ed887d21f31cec87950f5924a248c6a24ddb803604bc07485c105c21cec4b183c90116060467b8aa113ce32a44cb8ddb115a22543a991850d6e255c4838edd897e29d62738a7512d9376e09785c105c243d24b1cedd16ad170609785c110fa006c63f849f133a0f240748b57115a022c8cb889519e6105c225814d0eaa42dc2588e070b871ae48a245c181d204bc2e0801b18fe127c4ce83c916ae12fc8cb45c1803631fc24f899d0792) (ReplayFast.packedGroup 6 0x1fc1708dbe8e9f1d243a78aee9a3f39bc18f483f9946250a319c071182d13d653b8aad09f109a6294809b0ae104be2758572803704bc3198c49025e18cc8a2812f0e62006c13485d10d0e1cbc1e584bb07a60f444c88d1f21da21ec435815d0eca2a7454d8e7f1aee33646548285126213241d08971045a08a415f88e31ff22ddc5748007107e13d445c918e9a3f04bc68f8d6a936b1144183426984d204bc3198c4884d304bc3198269136a3c7e43e88ac936b006c134812f0e5e26443988c7f01fa12848b690ec84d304bc3199145025e1cc44da90ed0ba21b3439786330f2a133468f80891afa33dc55082689a3f04bc2e886ab0d521b34394872f0c66347c47d890309fe3c7a4dad0ed025e1744398872f0c6643c44da91158d9a1e543558ca4936b110c230808b094226d2889c41111fd43c60978d6b025e174436687290e5e18cc35486ab1a3e23ec48184ff08be234a876c12f0ba21b343198b829f1303dc7c450798dce1e52728c0f10452096a6cdc2cb046e36045204d5b80be003a44acc1710df12e488d4637909622b229bcca3181238cc12d825d045608a409a8c17129a251c5c88d5a877706540df8fea85b312ec24e844508960b6411682851f1628a40548c0904b10b665778b9114ee246c195822b1b36469a117c305060e0afc1488c1c826b19b42018ddc825f0b6409a812f0c6e22b46a088c5222a04bc16c81350c6e22b46a088c512b20eec00d812f07a618dc09a82d9112a22b44378d4107a20f2c46285371bc623ec36a808d0d6e340422186870f52212c3818c03093a137c54e8a9b153e2a8c6048cd9195e32f483d893104223944747815518a504be16c8135112a0eec00d812f079231fc43e90f90116127407e818113d227ac67b8c09195e35945508b1f20f21b142289051229e083c26f8421045e1e1438190f2a0f3410c22f8a2718b238664928771950e17ac3b8412f87760b6409a8895025e053c70c90790e7643b4044817f13ce35dc3aa8dc721df089c13250ed826a1cec16c8461235541e600d8e19079e0b6409a8895029e127407e817d13d2279c67b8c091aee2a8425d8755234e0a1c26f8dc70886106c116904320f23e6c22689dca08735248d48656a06723943d34e1985b204d444a814f077604bc045817f13d632bc819873b12ae43bc87886c51c320842819c3bb05b222540a7808b02fe27ac65789e71aee12ec3aa91a7050a08a481986c508a23dfa819c01b07760b6409a889507aa40cc8788956a0671d540a7808b02fe279c6bb84bb050a08b48d38cf7163e336438182670f0a1a1c8d486bf15de110c81c8d6110c612646da8a769ca31d1c38487849b6b12d415d83a0912b22548d0437d920e36d209ac37d026a18dc45641358776006c09a8e51079e31fc045814f02fe33dc550899d09761d547bb84e709ca381c35c86bf088a112c247870713b9394624f899d0776006c72883c9029e12ec3aa8e5f1a1a2a8455180f901da33dc65e91e10f121e2c6908f8f8e261c1c35c88b49ca3127c4ce83bb011605343aa8f7702fe381c35c90ec97bb178c455c4eb0aea173209ac13506fb0eec16c801b198e0df41e883d3133a127c45586c508a213a45518cbd0eaa1e2a455c01b06fa0f4424f899d05b2331c43e88ab025e2f7472885cb0aea1d540ae8e5f1bd23342728c99d0e6e1d548d4844322a92f7600d837d07a20b646638e5110f92f0e5528e5e86fb0eec16c8cc7133a0df45abc6c501123dda1bec99d05b221f4663814f077621bc6a0801b1156212c097837d079e022c3aa91d68c5f1afc577437d87aa0df423091a90e6e44ca2fdc8fb120622dc221840b09d2316454e8e151946241c4a243bb87760b6443e8b568b331aa43578c0e87770b642cc801b0bf60f4c1e883bb0c5e04bc456884b1a821ea45ee84ff0e061cec1339035178602ac68c84bb09be2a7454d8c0919b241ec787c15d1d1d38ee0558cc18dd215ca2ccc62f0b3222b2647c86913512f0e7c785728b33323c00d85fb07a226741e983bb0c5e0b640978d4110de2f7427f87370b921664005800d01c646bc055845119821adc6f188fb1786097a660c7551981323e31788ad0bf60eec31782d9025e350443a8bdd09fe1d0432a86711e5117ee16c85fb0c5e04bc4568d4109fe173c13388c51bc6224e5e688fa86fb127c07e837c8bf718bc16c812f0bf640cc2e748179a8222b22fdc99d0776053c31788ad0e0618bc16c812f1096350443784ff0b9215d42cc800d235e01b467e817f0d6e279c2b48dd922c117ae54386ab1c290eee71d82d980360eec1e48c7f0796265c2f582d90ea6205c04588930bf6122c24b8957120e323c35b84bf029a05fc4f38cf719522a8453a4c8f8ea6265c3c58cfb230a2c940a4814301f22a9469089eda25e36fa2fdc08b0bf61ae435f89ed01da03e40a68c8e9d2711142258c97096636fa4f6c99722d9258e477865691271c0c39d878901fa3c3a40bc01b07760b643a985eb132e31fc1e4881712c611448aa46d390fe22b22f5c01b07760f2c4cb8c7f0792127c2f5808b05b21d4c88985fb8ea6265c3c58cfb230a2c940a4814301f22a948a845eb80360eec1e58c7f079204bc31782d9132e3a4c2e586d30b9d0b6616c83bb8bd6006c4f683d30c6e0f442fd812f20860eec44986c52293114462748938b9e)) (q (ReplayFast.packedGroup 6 0x49964748de31cda4802931ca0503cd34fe06584751a7d4986148884106e1497e425886b246d497638187170e0a1e044ab8a7b120e2ddc64b525987123c32437c1bb036e21bc4fc91eb050e0a14114822b1bfa078c92c51eb828a47aa92dca7b20ed49660dd8ddd13e627e41168d2709960a0c14281e123d5495e32684ed1ab93b6e76d8daca4ab08b412188b506da494e5298342a4a313c42ae524f868e0e028cac22d045203fc6ff88b5232a3482206c40d03a901a63f480690a7949361a68488a49701b419352499bb217a28f6c0cf23d9491e29184ef0ab14916115827e892308ac2485243998e22ba920c01b0c86361291fd1f5115d48f6457832705523502905c0ff00fe01cc4bf89ab13e62b1c2c4920aa47708b45775239998e48de31188aca46b37cc5da523380ee3dfa918c1a50cdd356e112822301a600c46ad4af790561e7c484857910be2bda917c19b03320254731522d9f8e398c04a8167033548a6425886b245148ae4339146a45318ac6105227920e254a41ec655112120ae41e882b0f3d489647181db083a083a911c51903ba2a32248c49104b5478e12d91e304b948863158d8482ab21ac2618dbf1a4205542bd85e68927210c2495139a2720a1a815c83b2055487e2ba80e6a43b1d5c4b84493a2fe0dbc1b8849301ea0dfa902c3f707e225328f1c3f5165d363e1d08d8f114d40ae0848ae71ffa0dd2078c2fb011601e4042808d00da110c222844b01e21b9c112819f240a40ac33e920f1a92266c2508c490c6a1c8c41b921523c6323290dc0e9032940ae046806d0dce08940458223242e40ac2088e8aa43342041ba52178dce006c31f920f0e863a32815c08d00da1b9c11281d50062067c045822300f2021481592190c52485c59786e72436305c53b846507da07ac32b521b81e6054c90d86ad0cad486e0eb87910e0631c412b86b3143a23fc6bb894f04fe12ec25f8c6695af2b5c5b35219a0563a3490bc99b0e4620dc25088a91992288490acb2f04b13a363738f051d1a1e52815c1d70c6a065409e9213205612fc5979210a05740ac62452138e5e3c12908c27f1af23222902c08d00da110c225844500f20214902520f8c7e1e5a906c6b90e9a1e2a7afc1171ebd482e6048c2b04ba16cc27681baa413265c3a98cf10f1119de62f82230cee1b5432b5207856627ea078c44300da02340428079088a112c04582fb01e248160e386e10cad45fe195917ea40714642f146e183861b841125201a01235a28feca71000e0cc407a836ca3e711d4065837e9c07049c1324cef897605741424bdb94ba2e6a0e3c6d5044608940f481eb23e503c6036844301e21b546e0822281e303c4036844317b62af458d81c7033e438c11241c781e2006c38c8b2f038e1afc70184ed0f0a308c26e85550e8a1d548fa82590a2e3084510860d07a22b542ba81090b652f6e00d8719165e01b46048bdb038e096426e8e0297b730ac604801b0e322cbc054825b19de13746bb8b1917b533be597825b091a135c53b8a07036e305c0dd864d0cd6079c2d980c904fd276e2328a76838f1c64597844319de13744cb899d09b6096450e8a21181235dc56a8b1b212647ec5c88a7708ca071c3298a43136e47f413f80c9018e16dc4ed88031235071e3a586570506231c37081d711fe088447481c707d947ee5038aef03ce1d2c14150938ea21ae43c24cef965e424a078cb2f133e03c46778e032127424c25884d714ee09646048b1b23f5424e59791f9091a29dc60b9093164a47ee3c687890d121d2c5775093944a28c412b80bd050a09fc3a587511485380e597864d0c9e1afc8fd81e71ba61e3453b8b1b164a305c6048a3104ae380c12c4cef81e2267c5978bdb16362c9458f8c0914622a946648ac1114e33bc26b80a904b533be4cf8b2f09ca123453b8a07036e2adc0dd864d0d7e19ac0f385550506176c8494bdb8f1a1e2434486bf17b503c64cf87150e1203c41288ddd03761d4435c89f30f16349c59284b119dd03c638487150e361c644cf8b2f240212c426b8a771b7e305c5778b070ea21ae43c58b1b164a2c7c6048a3119922b0412a88a7115203c405e880110920a043da869b0aa9480638487150e361c644cf8b2f240212742468a771b7e2bbc58387510d721e2c5928b1f146233245608283114e22a434d880110921ed42aa52018e121c544cf84e5153a2a6c5518c091aee32f412a91fd148647fe3a886b90f1547f6141827f0ea202f460951fb940228245389007091a12c48fcc25909ca47de5118aa2980b30143c451f58eae1d546634dd3891a12c42728a9d1546302465e82591ba61e328f9c1c1037e0fb4007846501760dfa8f8c6ed0cc6194a8f7c635189147b6409858920420d0a8f5c13f1a4147a641d88a4a3cf12fc71b5087932e421a710ce21115141f64c9907ca3cb31c43c851e3944a2da20e7c1cf07d947763338210a3af20d48d7c7f511514686426916190522292696c20f13ea10940278d2ca2ab1c0c4ab46dd8dba231c482515191f61fac46287a6a267195c468c6dd118e23ea209c529001d073e46881cf08250d56037807b182d0b6e070835485630d1c1a282b105660fb416d800ea2370aa41c050f18e9a1e12876c06d064139fe25f84e69b33076c0ec8d2c9ad71d5c0a58eeb050e11ac6cc42e1a3c20404790848b02fa) (ReplayFast.packedGroup 6 0x3f9c3c54b79824a18c45bc46958d2a1f4c59651b780da156c7e251778eae1d5444644138c2618542c884128427084c12f4ee1801a14a47704faf8e2e210c2dc46738ae219cc2b648778c4601246c24871801e02bc0e8c5290ae101260249239246e07cc43b887103a21ba431185690f823a2c47d84591f5e2242438d23710ee07cc02486e9247212f41e88623132e45dc46288fb120a110c22c84e711222a842928cf710e145de91c899707a212f400d871702961d5c8e089f700fa2c9451891aa998303fc2508e3690e315c4036884483a3188c292917703a101261e8801b009248dc4258cc703e621c43d48cc11322231437189051a9b320c6d64cc1829612f4228808709ce2a6c5508cd9195233dc264839f074205dc15e82bf01f603bc6908a6d16fa20444b7896b0ec6238a0e8c6e317c615ca024d23707a2006c2288087198e07cc4cb84bd09ce37345508aa301f603bc67b8cbd02fe051c69080490e061c5c62b4049932e021c02487890d821aec3a488b4825b188c00d929b0a4e04b46a691b71982481c73583d101fe021c0e88451115a373425e8cc6a40f002c0048d59079e47661539164a36f21fc9534d4d825a188c0048ed1236e0f3c6a68c7ea36f308490381f283a3074495b4fad88a213a2791c49723b119d62c480cf06e10e3e7918f6082770e3c272412d82764adc94d800b0012188c91c89970eae12fc0968d591f5a398c1e98675032d3eb600592b7247212fc4cb8757025a356494d85250c463eb435b92949f5b006c08089971f5a21fc1e48c209df312ec8db413b82763be41e983cb1a9b4adc6a692389df3188c09d8ca11df24a6a856ca9d051642b277cc19b0ceb1824610413b8c4622b409d800b015e188c33a4cc1801602bc31188ad0ceb07cc2838cc082774adc09d81d1932e48e209dd2b90016006c09d92b702121c6431188ad03e621c42838ef91ab20abc2b9867503a13be62838f6119ee231458f87c70f1a00b435b8ef8a5734adc31184a9003604244ce914f25720f24653875710f632fc4fb52b98976052c8de52b7a46e21fc95c814b0c46002c0f98507256e331c26687a92536212c292801100364aec6ac917702023a3c6c38f46a57748dc31181f30a0e3cca95cd23703e6141c3118ca11e654ade05786e50ae5233e219889083a31f1c01e88cf03a14ad6638878ea20b44142c44c95992a2522953cc7f18414a5694a8572a5431c5c4c7878c9a9b12ec6a6529b8c462f346ea52958a0a195a024c78d164a2a94509838908a2084410784e709d233f40c083fb0842119c02480ef06fd37562b8802f0ad1205e2938614825b004440b8b25146227245528dd509ce1394221844508964a848d591eb02964a6c6df848b025a31fc94a52a180224a7424e929b07a2048c1429295070a2cbc1948d669bab205c5928aa52561205e6a68dd5154233dc00d92a10f161b1440b808724d23c846be92a38c463efa40bd2a11a9a1e2c36286b70c8e32842b98507102d4a866a68dd5153635dc004801b0f161e2438187110e0a1c640df92a300224a848d5c01b050a4a9c1434dd58036139c22184510f121c0c38b91aa9a9b265c6a68d7715363754958c45109cd4a96362878a9bab265c3ab8d4d1aee2a6c58c92b1145a33dc008800b003606fc95984e70f124a94222844b0e0605f494f80e91b7e375413052b3837e002473187890e061cf2958c01b0e321e22957c49d09c94ab6404891ea557112c24c84e29a9b006c00889970eae35341278287254e4aac95684e709ca110c222844b08a24a7438c849d165e1e241e88123009e2c9494a89c924520e82956c2270eae265c008801b153a2a6c5518c2b195232f44fb878b0f121adc34787030e221c1438c8aef17222dfc95681db03b21b1464b8d210c8e328423c80cd017e15cc48f84eb100616d2956c0091cc606fc13052aba5522a8c65e878b0f121a3c388870511694a9e9538b2507122a9494f92a989ce1394222844b08d636fa953c78b0f121a3c388870515de22d494f8cf71542139c2728445089611ac53b529f82fa05fc07780711a4135366a68757132e4a7c952c757132e002400d878b0f121c0c38887050e3206fc95092a39cc61cf2950c01123d6052c0a688b510fe1ae491b529f80222c9458c8aa51952139c2728443088a112c94d929d23d62df46df846b08da0a0c4b6869d192d4a760df800b00121de473190b904be0fac11e529b827a0044005849d091a29dc6df91eb0ef20f4409181970c5605640a98c16a50b398c0ca525d8a4a195a6a6c99708a2139c5518cbd153632a492e8451132e139c54f8caf154632f43ab801100360a0c062878b0f121b0435d87051a9a194c9428208a4bb07740ed8757132e006c3c587890d82497294cc6c51a5d4a5e55284e6a52b27ec1598e089ae3076c0ee8a711ae14a4e2509291824e0e12947c0791f0d4a362f085e7009a1482945c7a31a863b541c0812305690eee05585290a4a333473183baa5133fac0ca5287809e0e82942c075136d4a0e00f84f882bf03140af528184562bbc93fcb91124149f67958c19118549ee53b8eef182e041c1ba52799d9e1de293bd26f136d49d624d8a76a4e7126c1bf527181de305a937c07d01f60602936c273064949ae457864310fd49a604388449eaf11247ab5267860a0bf43d8828d1a51))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dfa6bcc13d0c321cd429286110aca16ec0864bfd84f203fc00d80f701d6212c5fe92c713264b4c6bc814d0296221430c9005233935e607f80fd01d603dc00d827910964b1c4c992d301d22ff496a80711356305c5288d790f123fa45928b1f05e62b8466488a51b6243fc5a5cb4b110935e600d89930492094c1278d7922394b5607f801b132609e40bf8e0713ce09246bb824ea5a71c6c3c48fe9163e1fbc3fa8cc9114a20943cf89b725a30514966c0711c0d4b1e42580ff003609e407b80eb258e4b3c966871b0f123fa47038b1f0fde1fd40388cc9136e2294412879ea59b4b3c07b80ff04f22ff4966868704ce44cc4ba8956a59f05340a5888ca59b4b1c07f80eb01ee09e45fe884b00364b340388007136e2acc80387891fd22c9458f87ef05f62a94570852109ce17a425d888ca59b212c13c80f701d605fc70389e70492401c6bb8dd91b8e0a044db888d259701442f452c9918a23ea963c0ff254d4b161338fe0a56f2da45ae8b671462376465e85e90a421a2c34d878504920a0294ac813068136c62f48db10bcd43fe51889c9234e0e7480fc807068136c6402901f0ca225fc0038b4d156621243cc852097fb212c00d87f90116267c3bfc8a71fce3fa45b486bf0d721c241c488b523d605fa13cc0ff003603dc07e80eb01d21d543a8875704f2212c8bb8ffb02961ea43bf8b4b0ff2022c94a817f036a279c4f58cd9148e0e841808305082e13041f982a3146e36fa5a5c61909fe2afe2e490ff0b9d1dfe3aa87571ff61dfc30c84ff0b9216345a5477f8eaa1d5c7fd82a9254e45dc0a5875109761dfc68392b700e62ff23bfc84b09420e1c46283291d92254c6c4826712ea022436a88fa84f303fc00d80eb01fa03dc07482b304f21dec3bf874b0ea21afc45a8d21007e28dc8f58073157e151c3aa81b51b62449c8f089e71aee014495b84bb2587091c13f4db182fe27ac4f78a4716ce0c0418288a907e61edc1514abf81d203fc07e82b301d603dc3a5875104f21afc45a8d2100e62bbc3bf877b003636c43fc8abe9b633484039803f23d6006c89391e11b6227ac4f7900b1aca2d9c3f992c18ab21ed44545127878243426d8c07323c227bc5b388a7114a3f54403912684f303a407f80fd05661d443a58755003603dc0758279011601cc0ba92a712fe001c4db8c17169a28f45598653200e1e345928b1f139233246d892c10fe61fb43cf912120162294403839d073e107c165512181160f0489090d0a583006c3c68b1f158233242aa88a9114e13cc400884909424ada6d8c54b0a461f54453427981d203fc07e82b3003603dc07582792582267c6d841b58fba014c0da52c18eae1d443a5874501ee03ac38187150e36092480388b5136e47ac66b805102fe279c6bb827f095a277c54392bf91d224941f64db18ea21d543c68cfd163e051466480071566148c3ea87ed114d09e607480ff01fa03dc15987510e96006c6d88715257e156c2ab87f90cd64a9c3c68cfd164a09e40a58a1304164aee1e0846125754afe6b28b1d133e1e326d8c8b514c647ac6d84abf8ea21d2c07f801b01ee03ac4cf92b7091a12641238abf0d7e473c3c652bd87824aee7b890d0957f22d457791eb1a4229dc03984b703c22afa95bc7510e964adc3c686bf116a2bbc8f58d2100e605fc68389e919ee12dc258827518122a8453b825925730fd427452b796362c946048389154a139427484b7096209f413a817f04b201cc1fa837ea54f267c00d529581161fe43a8874b108a27ac4f78d6516ce15642ad86bf0efe2bbc45488a70f6a402a159c7550e8a3ed42c5858d0c320acc30a8be18b5a3f242b242b38eaa14a429285270a16003c32b87a717c20acc33d87c69f6b186430685290a4a17242e585011f6a003a8f9c1e704fd44261d0839f05760af48f98337221209fa903c6d511fd3f6e12e825b045a08a411588b5036206bc6df8a6d098e0e827a4c8590eca17a27a3c66b00463772333c4510dcd17160a6849d01fa17142288d5f1e8d171607e849d029a199c8de817d133e27a467b89ef1d222a845b3918109be17144148f492529199e07e849d029a006c8de817d13d2279c67b8c091d2230ac6bb8aa109be199c9038285050e08b4114822b1be636fc53b8a53140e4a9c0f1869b1dde49ec6d3836d108220041a188691fb54a9e00d817d19ee2c7c4f58d6513d2302432981e70e3e014412e8da70cd6198442587850aae4a6e62288aca40f006c3aa87650eb61d848fe822b1be62ed432989a10e3e210c2dc866b04b947f612d827f04aa1c7c52180011bb9199e07e814d02fa279c6bb89e91d2201f403882f5165e47f4142827f14021d840f345c581fa12740a691bd02fa266c4f489e719ee27bc3738c091d2235dc5508b670cce3f6c26f87ef114620ec39785c501e201f4038862d165e1e3c3a282848b8b05348de899b01fa05f44f78b6713d2302424e8e910cce279c6bb8fdb0fde228c41d872f0dce2654903862d0f1e1d146db90190b894a56414884f1145460641a9180a40f05340bf89eb1aca279c6bb89e91d2230243fc849d01fa46f43338fdb0a36369c2ad85590eb61d8432e8aff94f62bfc3634fdb983a26a46df822b09220a1412a875b0ec23f6a333c855113230744d4837306ea06dc6df8475051e124412a86670375423e28d908e9fcf) (ReplayFast.packedGroup 6 0x9245df817500da03fc00d80e90c5a15c428b87df21fe12fc3b28f4915ca28c45528285048e1392047c97f13a6023a2c7cc59076d039615487a681bf173c2e58501001e038c07280df0b1d4bbe0ec8208a5db12c425b8dbea5d71d9475b50138dce404a972c4a1097e21ec5508cc9114e22a495b88531062307460b814500e6341a809c3c1054e0a941548c59186e23c4007834725ca0edc5a4827306160c3432a868103e20882478cc59186e2d1c1e080611a860d143d383ed11e2115480952e5854a31641548c37168e0a9c97280df03aa1ca42e652e98942052c25d8c891a0e2a840398cc9182e4b9e45388a91062402a972c2a5055231641e08c37068e0edc185830d04491c3e387872115dd4b8e0ec8286a5c32b04516433f8f3e295c19f52df9a9e179296ecd4f0ab1301642d84cd02961d947558e171b1e01145b48b5d135628c44e48dd914a2469c60252db873e0e841a08a51134a0b244d552d994ae194a89fc971227e0a1a96bc8a5104a26943cf8a51136e052c03781d902fe36244f383411aee491296ac1d917114b4e51e82caa59b209445252c583460822960c7030f1d171e28085c68fbf186c29285d10fbd4ade412884d11414aa65d2896e814b1404052856aa52b0a8c51d879e96f7186c0b58b7a9d5721647558d7ca30f006c4258853109a184c30a8c1d0b1614c48c34be98a4a2fa25b6c62d0eee2db2925c34518f148ae30d9144a3a32a445368a331af1458e41289cca1ff18b430550d1810e05fa579c65f0cba2bca7f6c17f1e0f384c4544ef780e63c1a75dc399074220341a04c058296217475b9295073d19265188b68894f3fb417f4279892a129c53b424981ee03f407580ff01d219241248279078218e48688cab07da00fc20a8c109647123424c8a7684f30924123825304f203fc00d899f0dbf30146e3424984f203fc00d86df0296267c25d84e515362a8c6bb8cbd050a09243c446df9dee212c36f827901fe006c07b80fd01d6267c591814d028a4b3c442897f097e1ea45a684e515362a846548cc912de22944018848964703fc00d899f164612fc2728aa3145e32f4127824917152c8e07f801b133e3bdc32480fd078203a431c8cab07da09cc13c8c37055231e41a38b2321da3aea77bc0e901fa192407f83c1195609e400d80f7133e3bdc2568c5909ca421c54d8aa31aee32f45c5871504921c24803c24f050647ac34788b49def03fc00d80e901fa19244cf83c10c7209e45a383ed027a09cc1db83471646115c1924ebb81fe006c4cf827902fe381c67d89e719ee092435b8d7715420a0427481d7088607fc1114b2380da320477b8d588dbf09e407f86df003620c44cc871b0f122c7c6648b1b194622a43d684a112991b7e07f801b04f2266438d8789163e33245928a3107122c6c65180f701d63aec0a591a702fe1b7c452885b2016214442b8c171352010c5c78281045a091c49089488dbf03a407f80eb01fa03dc00d82791d76052c4cc871b0f122c941c4817f22c601b4803885d2016305c8f0806f0c321b7c2d68b22a00f006c412916300da266438d8789163e2b845928fe921fe401c3cf85e90fda16b47da86191646181c7fa516380da006c4cc871b0f122c646548b1f19922b84592884b1fd2229441290070bd243fc3cf87ed0f9a16b430c922b0b9213fc7fd50ff94ae26dc02290fea00f1f3c02389cc9d7703fc00d827913321c6c3c48b25154a0e2432480fd07821284644887b09d212b42218ebb186e2234154924b1af93aee1e090071d7541de4129162a0630f0418f500787820b448685005900240c2705cb8f1b7e0fdc9028947100224821d5c3ab18f11dfe1e08caa8c9309e407f801b01ee03ac3bf86489af30c1418083f305452d563fa883111512c1e4748e148eff266438d8789164a2a942508c8909d212dc258844b14ee36fc60b91eb2599192607f801b133e03fc00d877f258a1a1c5aa808b0c922c1a5fec44b09d12d563bf814d1af22ff413c80f701d61a1c5aa80711afa3ddc70389e70e2a09243848d77050229ec0ec907696ab1a1c4db8d21200e1e247038b25010e28c45528b55124a2f8651391a896ab17ac25692a905092c1e0a6827901fe03dc07580e91afa381c4f387030492401c6bb8dd90b960a044db857500a2178a3bfcd7901fe2ff4074877f0c321cd4292876f0c1a18542c68be08eff03fc00d827901ee03f407587f901161dfc5aa814502fe381c67d89e713d627bc38a82490e121ae46bb8d6516ce0a0445a88a900a22c1c40091d110912d5600d808b0ff21dfc4bf89ab136e2d345aa8db1164a2c7c1c48cc9108a22a44008e0b109136c63c587890d72401a6bcc0ff17fa006c13c80f701d603a46d88859109a216c429900525aa05146bc8007136e1fe4559879f21834adc35c878b163e332456090c111514ade80385230f122c7c6648ac1258147463da8558a00b01b404585ad0c321cd42e485250a02184447991d09b6303fc00d827901ee03ac802814d25aa022c03889b71b62229c7f38fe916d209248038a310d1e0a026d8c0f701d6001c55989b7029a03fc00d827901fa1fbc3fa92b70f3e22944018db11bb22b8458c8ba71cae2e2c4b4868d200d401607f80e9200a4b54036808b010e186439a86e9258f14942b8500581fe2ff400d827901ee03a40ba8d790ff2)) (q (ReplayFast.packedGroup 6 0x2c9458c838914622724654817d1dd60a1c1d08971002602fc02182f30fa2109c5c446cd89e603a4809822718ae255c4ac848712c608f44638d69070a0e1c005865705d623bc5ff83c112061b345e6899f1dee249a803c757097e401a77bc85b1dd628b46bb8cc916323bda809c24901d2099275fc3c116920e141928ebf07d93bde45285af17151dd63ba89029daf120c4b14bdd83a6195c3738bdc9d732b8c2f44eab93922b925eec1eb0445258e070823c903f271c53544f3849203a4279848512c51f7e00580e30fbd121639d8cd718ae255c4ac88c7103e1e9c7558485090e2f741c382610cae0e1418a82a711d6240c0e986d496930f0431c481f903a207c2e68b49070d2f762428487070e2f741304eab8e7624b44ab496389e6092439d80e9240249941f583e718ae255c4ac8923118e195c4938963152b30dc6a2492792460f9c584899f124d258e1ed89fb070a0ad40058ed6924f1e9c22b890323521adc35180891eee3fec16b410d8eae12fc4ca8ae51bb22b845188aa516ba2c645d38285050e139c453878b0f1225c4379868f0836196c3e68ff880b3186402c810c89e709240748bcd0e762564463895718ae335c2798775a5e21e9c493896307d913ce27989950eea1cec4ac88c712ae335c54a892d185f121c1324a95924e20741f685cb0b9a195c2af86b50862240a3bac73b12b2231c4ab84f3097e1d145e686570d562a54617881d0b9618b43ba8618985f1cec4ac88c712ae195c35486ab179a315c66b84f3125a45444818485090e0e141c38261061e2f7601b82b4952b241c425890312de110c455d297175513ce39d920124ca315c4ab89591246231c3d38bcd0cae240c295842f086245441c1c97b0d69092607480ff003609241c1899513361cbc279862d2032173a279c0e901fe03f4124801b0706266c7f1814d132a1cbc66b80f701d630bc3fc808b1b1a279c4f58cf713de35dc66c8dd9148e35945508b671d5613cc25b84db060a2a544558b4d8a3a146c8654a9598b2006c4258855152a2d3428e90ca969b2f742ac44f399ae316400d87f9169a212c4278855152a0a14143822d048e08ac4d184df089611146f98b2f0ca61e7c28e84f30ab12a563a28a95257e277a5a6c01b0ff203a44518b4d0a3a22ae2f288ab0ab12d364bf800714662d3451e8eb91dee0b343cc879d10913bde22284252586137a75cc3010f6e35e2755c7f9097621746da839f07422b9c49882bf100e26ac60b91d114a22c8c3da834109be15641f084510a324422617c0ff0492006c1c1899b132a1cbc602ccd712ae2c2649286d917fe406c1f647dfa01a1732305cc6f0cad0e0e07f801b049203dc07e80eb01d20e0c30587df25ca3f8c60291211d551f7e00d922b029a2c2439787df185e12ec70b885d16d23bdc6c78aa5182e13942738419164530be3978cd718b20f0431c8bff07da09cc474831f064a0a9c8098eb901651f7e3ef8c10961348ac0a6801b25d24bcc5848d8d25d627bc4278c2e96132c2497ccc3705522222584c14d11121dfc62c83c10552404c3d3808916114bce00d87ff25d60f0476a52eb829a363467b89ef15422d9c839c8a710aa274a608c95716db2494268895893a712846448b5509d212c425b89a9089636fa3efc14d0976385c42e8b691b1e2a9415e82bb18221392305c2490dc603fc316838301ee03f407580e90fbe41cc368814b21fe182c4e98b6d0f1d274e31687690f1d182e00d885b09761b8c31687030e5e174430584a10a4a2a7454d8aa10ae230246518cd91952332483b83a1114220c496d8a6d0456130c688825924221d740d28aec870703fc12480e913a60e0c97986d120e735f44f38cf71bb22a843058ba38c5a006c2e785cb0aea40645bdc85925d5182e316872f10f6182a368c62d0da22e8c44285d117d241ca368c62d021a2dec36885d0a5e712ec0a5824907061b8c07f862d13a6211468389e7048e12846bb82850e5e45ca1c1c9d301fe006c3f687f307064bcc0a584bb25f14bce07f80fd0706006c3fc80e9078244ae44482a921b33b543d34b41889a13a2444c3c113f50e0e86c80ff00361fe407e8383027a05340a5888b07820b4c1dc834517fe3a04192831f07da0a9c4768b4101650e0e86c80ff00361fe44e980f701fa03ac1c184ad097e12ec44483c116130b4c584912b076d0e0e0bf8cf71542279c6bb80f701d6341c2738247091a1264223838304fd2c260bf8cf715420f041698325063e0a9c059803f182e2c2468384e7257b111c5914b09895a12fc4448b08a1b303fc00d87f913a6092407e846121b2435c97984bb25794bce00d817f19ee2a843738c8925e5435e09e814d0296222c1e082d30772435c19250d981fe006c3fc84610fe61fb44e9824901ee03f407580e921b24be40a2814b136e0f047b8879f0ffe1e9c154916b068e31e286cc4bf0976404c1e090d9064d4be607f801b02fe33dc55089e71aee09246838c8909ce091c24684990e5e09fc62b841b0f4e37cc3ff879e93a703fc00d824901ee03f4075806d02ea2efc3ef87ed0ff21fcc044807308c226dc60b879f0ffe274c3d382a906460c9c15c83c10976402c1d08cd9153632243978c5693a7118400d89d3064a0f0425d900b25e6209497bcc8925eb32dc45252f392063524978c8eb0cad274e3f389028fbf) (ReplayFast.packedGroup 6 0x16ca242cd25099a052c3b28b7b050a204c23a8c32862f0bcc473814b0d9a05f44f38dd90e5e227418b8133090a2e8c7f1431790b6052c26686cd062d249e0ee88e2913b408442d814b099a0bcc47381c70d9a05f44f38cd907421f441cf89eb195e32a46bb92d71a4a0cbc9748f671b963fcc142828707be128c49381d9113a296c5c44dcb8e5e1f443a287630eca372c30d80890fe63f543c78c1d116a1adc60b81a5009e082a974c4cd0296216c17988e7038e1b340be89e719b20e7c19789ad0e5e0e846bb92d7204234949748c338fa20a141438dc303b207740ed864f17121fd489e46cd85e6239c266814b01d209243998c3313ce35dc366810104ca089c14292e98e8a1d94972c61b0f251b3617982490e661b32619c2f311ce092439981c7108a01b40448c3302021b32619c73318654b5e473885b099a052c96b839f14d627bc0be80ef01da13ca96bc1c70296032c26682f311ce030473a8a2d050a1d9413f81db1fc6030419d80cf000a408447382f310b613340a580b902fa1d143b289e913ce30ac66c83a10fa236f43f987f9250f2ba49694dbd8dc618846de870318e216cc29284eb0ad1408642d8995114d40460d281a313b93a164fa855b15d22acc2914dcb8e5e18b437187698f1e1da479b84fd0aca1b744688527119d33863d887d1177f2ba459f87fc964f1b8c5a88529164e15c42b48f37192616f46d748e7931a071c69282f310b6052c45388a50f5620dc412883911ce1cc40998ce113ce05f4422806d01122efc037862d1bae15cc64580bb09fa4042670cd2510b613340a58d7719b20e7c1d087d115d21e7c51e8dcb01963384212827e9b970e841cf89b725b6013c23a827e99c31f44266814b000a02e416587650ff20162473c98d10b6229441c8825114e1eac69284cd029609240be89e913ce30246bb8cd91ece0e7c1d087d1183a4b5c05c8c4101961d8c13f870f084a372a0e3c14b099a216c0e38249062f05f44f38cd9073e0e840be89ef16ce33dc55089951a1a139c45388a5091a126420c87d10f56201c69441c79a4a0bcc42d84cd02963a144c688e7062e1cc441b8657114a2da41c489c9154a0e840bf84e509ce01b4022849b088610640e343179d0a263417986e7099a052c18b873d01d2338218bc4cd05e63a144c688e70dce349442d9021062e452e41c849f25ea397a810c1bf0382052c54d89e709ce05f4422844301d201b411182650cae2f740f483ed0472003a18bc14b1aee33641cf83a106520c5c4528b6907122a940be884509ce1394060804507e21064247837e862f052c41b813304ca0e141c3822707b60c5413f83172295239e39681c311ce070c39686e70296338639e8263044e0354670844309ce2a6c5508d7719ee09fc0bb81d700da0872742c2f30dce1ccc3c8874520421da432b81c311ce13340a5817d13ce35dc7428262a0430bcc39986e70f221d14266814b257e195c3568995204205f442280e900da088c22184e7153609946bb8e84a043265442d84cd0296279c8108d7719b24a1c71f52bf8caa1dda85dc76921752b5e4528ad70b71459e79b878e8ccb13341f1890d098625ac4a489450ec61d743328ff8a27f1d7411b502193ce33dc4f78cd915422d9c1cf83a109ce139420c83f108d236fc6938a3f152612ac1b188a10fa20bc41654f67845a1d741424ef7883210941044d2585e6216c266814b219627a44f389eb13de30246158d7719b232bc6b28b67073e0e8477b87450ec61d743b2913f04fe10948b388a5114626347b380f70fa2000c00090210e5e186c7e08dbd0f1e01ec62987f90d6e095410882cb08d20fc469250218006408496188131e213d9e3e880010e661b5c62487910ff201fc30d86b7059613c47b38d5ca2cf10946b28807257e263444e8fe301f620ec97287330dae1e4403f84f122cd4b960018001258629f45218a5118a60d042348254a58706bc38f8256a57f10946578001114e1f443d589a915d2281445a8a3d03ce0b2c0d482f10ff22fd43108794a27f3bdc3b2875d0ec6216c0a584cd2196279c66c83a1073e27bc5b389e9181227ac00182f308ea265445388a50fa21eac40389a51352285452888b5046e0d0407b81af10760d8c1af88390e5e186c12e8f050cc601ec4d350218b6a16dc27887030c4236f280dc813068240842c4501992b21e444638f369def133442d80032196279c65489ef16ce052c66c839f074235dc1428995124f11d44b788a7114a3bdc37f88110f5626a44d28b8f14a2247c41c834085e7216c266814b13261d5c493901b1dee404c80c82f32196279c67b8d7719522c7c775828712e2395c379868f0cb63fe2865c14b02fa004c42250198eae216c266814b01720e7c53589ef145e05f405f8eea8173030406580b902f90bce0a584cd10b6264c3ab901b20263bdc80c82bd000e26dc50090cb073e0bcc4538fe716d20e245189269050e448634781e685e70bcc3fa88450f3e27bc4038b671149432e5358cd913de2d7442282f3114d406e49387571326216c266814b1b1e0e845358a69145e32f45d38eeb050e395c4b886f30d1e196c3e684291ff140663ab899310b613340a58ef720262e24022804f108a33fe67f8286a027109c212913e9def1f443ed88a712e235a66548b5c924f1d5c4c9885b099a052c5c591c11fd2))) (q (q (ReplayFast.packedGroup 6 0x4b5e4d5913b04ba269c1b486daa5832b2c577871f09da16e42d991f3900a162283fc4cd1ece29dc6f98dbf1596281c51f8a5320fe1d8c577871f09da16e42d988050b12001411491f2a0ff13347b38285050e08a483f83a11d76218443385890f3e470627788410b6941fe02782cb03ce1a3c4fa429d8296133436681c70eee05fc4f38d771ece33643b2886b1c7e0a141d0829d084a41fa8d2c14b099a1b340e3877702fe279c6bb8f6707be46943b2886b1c7e41fc14e8284a34b13340e386cd187e052c0bf8cf715421b6c8ca81c70d9a30fc1ef907f0c4e052c0bf8cf7154221ec23091a51d1541fe3bb814b02fe279c6ec8cd91aee13343b2886b1c7e17a41d080510a360b2c28c907e9b37189c6c246cd838e006c3bb84cd029605fc4f489e713d633dc6158d7719b232bc6b28aa11b363bac3138c3d1eea04048ca91c10e8a1d8c3ae92c10d9a29dc22381db09ce083c4c886b70e661e3a366cd81156e2bbc27686c30aae357400280510d994b064d6848b12ba34328e0c4cd050a0a1c0ec81db03ba45ec5208a77065626b41cc886705954656226849709bd45ee55b8f1d227f2bbc36192569e3b08cc37986fd182e13c42d94eeb838e006c3bb814b02fe33dc55089e71aee13344cb87571e3a470477584e709ca0a1c35f86b90e0a11ac1f8841b13b9441613f84750d991f763e887dd0ab1419e23a86fd1026441411b4d9b838e006c3bb814b02fe279c6ec8cd91aee13343b2886b1c7e3adc2f482851b120e842bd85770a3a146c23a84251b350a7600d824902f2279c6ec85e90a3214741148c510a363adc2bc89eb1aca27a40ed8c5320ce15743618de5232a2bb4577829d14ed419e6158249003640843d887ab232a1c7c77f502195d22cfc3fd4f7d982e29527b6c723108625226b9c72304b91dde0a584cd0eee09240be89e71aee33dc5508dd919b230fc0e3801b1eda0a1414391a704523df469e886b1d6e17a41cf83a10af2014434d8d729efb1ddc0a5824902fa279c6bb84cd038e30fc4f48cd919ee2a847b682850452469c1438dd91d22006c7be886b1d6e17a41d0857900a21a6c3ee84251b1614844208ab3000e29c414d8fb789460dd27bec7770492052c0be8cf71542071c61f8c4510f61b8c5e24f6d988a006c26687450eca34f443d849d0dc6137c3c784430e5631c44828525118a3bc26e5c2bb071a3bbc1b64d738fba0d042908ab714a935ae5c9891e987f09240e3801b0296265c3ab87191ed91dde0e384cd02961ddc4cb8757187e36f46b9817d1a1a279c67b8d7715422c7c8d5828709ce395c000841b0d1e112c6b54d739ae630fc0e3801b020221da6b9cc3f038e1ddc00d8757132e13340a5886b1b9601f48d58a2d1aee33dc5708b1902fa3adc2d28788987f071c3bb801b0eae265c266814b187e188c4358cdd02fa45b485b89e719ee35dc6ec8b1f1dd60a1c75b87890d1e1c442358f3499bb006c0748101079e00cc1c287890652337261fc1c70eee006c61f8101187930fe0e3801b0eae265c266814b02fa34344f38cf71aee2a8458f8c3d050e139c72b8789092e122c20d868f0e221c144ee4777838e006c266814b188a3ce43b2886b0eee1b8c7be89910e6645743c792bf187e05fc4f38d7719b2376414383a11d6e17a4028869b0fba15e428b8d8b0f523bc261fc01b00da30fc2b881010a2e05f46b985e89efb071c4358765003613340a58f7d00da15c428b85e915ca2b841c48a3113922a945d3817d050a0a1c1cf83a109ce1394077810108ea109402183f118853df64358765099a052c0bf8a7913ce110c7be47779e7221ac3b281c7003613346e58c450eed372e0a588451b12279c05c8d7719b23764142828712620e8475b85e908ea0afc2bb869b20cd1dde371806d010e3acc3ca86a90eed239e3728d1122f614a429288e69b7b49a42288a6e9a7b21dc36d4d25844608940e181bf0cae07a40074ba390661e7a52dc6b70ab5239e7db8ccc8e4b070c11246cd84fe44fc1434485844e09fa18bc27f04820822179c66d0419071e692885b099a052c0e3831716d20e244e48aa5073e0e8424281d903b60bcc0be9269108a03bc0808b8903f61e643ce92db08d2137a179c1c7090a076c0ec885b0296133418b8b6913920e841cf8b5d1bb20e2469282f302fa03a412480c10e6249a44228b8901121f747a48058890b216c0a584cd062e2da44e4839f14620e240e38d2504fe0a1c23a80cb0eba052c0be8845049201bc69e4317838e349442d84cd0296239c81092d70d9a05f44f489e7185635dc66c839f07420c5c2428f6714b609fc14387630e49296e5768ba30e3e201c40985b68e4b13340a5885b05e6239c0e386cd02fa279c66c839f08ea0e8481092d7062e12146bb8f670fa227ac65789e91856349471f82870e8a1c9452d8807102636f42da85b701121534619c2450415296e4d28c1d25b62b1c577883b0b121c7c2db472590661fcc3d786e30c424b042dc448590b6052c266817d13ce33641d087d1073e37646bb89e918563494179848514b61d8c3ae8725174609fc23a8237142a285c4d28ac910661ebc2c485b497471f440ec81db182e2e24586c7f518391c9640388130b6a16dc3318a7d161a1c9252dc7d1050a0a1c23a81d903b6370c61989b71712193c37986fd0f362abc3fc889d89f2) (ReplayFast.packedGroup 6 0x396426485770a3208dc0f38a03142906d657887770d9a022c0e3801b029605fc67b8aa113d635944f38cd91aee27a46158c091dd613340da886f04923d9c14b8a55140226cc0028d67057a2edc75d83e108d211d48fe4a0190de189c2668763050e469c0f28eb89367133400d886f052e29547b3862713662edc500822b1d7329dc75c8f478896137a75cc2791f65280613f81e7148628049618006976f0f8c15d8eba9367133414b8f6704520a1413f87450a3e26cc53d8a43156613246ae886110ce13bc60e49b389da1c7c92b855d0b662acc3f887f70b022ba228fc6b70f290a5e7b38ab7052e147c9608aef04521c7c92b866104ad147e3b18285050e08a4347869b13650a5e7b3800525821d8c7cb41b595e21ddc366808b038e006c0a5817f13d6359465789e719b235dc26689c10ec61d7475c81b51b02147c5778d6703b21b0c88281a5041506d675c89c10eba1d8c3a281c70eee1b340458eeb15e2189c00d814b02fe27ac6b28a4713ce33646bb89e9185613345db8d8907420af415f8c51052e201c40985b10b6a1c0c07d878f036a1adc2ab429794aa30741a08c3f0fee0a5c23a855d060e07fc13f4eb993821d743b18af10eee1b3404581c70036052c0bf89eb1aca291c4f38cd9099a001428f8bb71b120e84620833b057e30743fb8295099229da14ac44f052a0c1a5dbc9c10d9a13344ae8dbc93832bc43bb86cd0116071c00d814b02fe27ac6b28a4713ce35dc4f48c2b099a0a1414381db03b207745db886110ce31dc61f80ef046245ec53b8c1d089e0a544e04c7783ba07646b2808b01f613c48bd8c1d0fee0a5c63b89a6987f305c4db8c1d15721fdc9234bb7899a052c3bb86cd0116071c00d817f13ce35dc14381dd03b2076c1428af113d635946548cd913d230ac6c48e59074211d415f8bb7187e1bcc37f89731d7245ec2db8a55203d3ae607d8c171fed30fe1428bb708ea0a1c0ee81d90a3e314452a8341100e16d412480fb1b852ede23a86fd20352bc63bb86cd0116071c00d814b02fe279c6ec8cd91aee27ac266876510d638fc4988eb70bd20a146c48e59099215dc2bc851908ea31441a08a51140629f41f289ab03ce06a414980fb134d24fe435808b020205ec6db8da713d2279c4f583890af615dc2bc851d0a32146c7488c2b19b237646288e4709923bbc0d987f710823d8c5e78af10e0622dc49f895883673a3c6ef879f134e06cc6f946cd8eee0784039807f038e006c266814b0d9a265c3ab8bb7187e2c941c48a31154a05f4142828709ce03bc23583f108360dfa61fc1e10d9a1d5c0e3801b0eee265c04489f70f121e2c38186b708c2352448288c9118a1dd44ab4bb7803613946868aa3020232f41e780330f111b36366877703c202240e38bb70eca21ba5dbc1c70eee07840448c3f0d9a21bc3bb807300fe071c00d84cd029621ac72c8c17176e29545168cf715c229a40be8eb7073e04042bc8469068139660a580b901de0e7c6c3817c987f1b343bb81e10112071c266814b10de1d944358c3f02fa279c6bb8cd9050a2edc065839e987f21ac3b286cd0eee0784039807f038e006c266814b01de2edc5168d7715c229a454d85e90742137c28d841917112ede3bb807300fe348450b8a0510d61d9404481c7003613340a58e3f050a2edc11b86510aee079c75b84251cb22b925dbc3e308ea079c1cf85191d7229aa437c6271ee91b363bb81e100e6022403f81c7099a052c1248c3f02fa27a44f38c09185635dc66c8dd91ece2edc14282870452305c5208f470d9a21ba7a3c86b0bd20e8428d8425059521be0e38777187e078404492e910dd275679b88c708c23a2a437c1c7187e189c3bb81e100e601fc0a5801b049205f44f38d77099a02244f48c0918563d9c5db8285045234844fc8e9104ba3d1c326886f1c9a1b6c4ea8fb29e8f09240e3801b0eee052c0be89e9181209744f38d77099a0a141148f67185601cc044807f1fb237fc0d885b90b6620149054bb780361d8c3b292e90d9a096c1148dff136e16e42d98acd23e51b3624e86da83c3071c00d8777099a052c366824902fe27a44f389eb181235dc66c8d651ece07841f183e10456469c13f87630eca2edc24691fc976f08ac00d81d90a3e09bc45a8ab5176e35740fc848d04a92ede2778c5118820a76430919284df1c7c0d2825683c3052c26686cd038e006c3bb817f13ce35dc7b389eb1aca33644f48c2b181230fc12491a5053a07847a3876304de09fc0ec81db14ee147e55b913e84df1d8c3a28627195e006c266822904de4b0453b8bb720fe13bc6ff82c513860e8428f8861183941fe00d92d70b712ede3818245176e082a7a3c285050e08a40ed81dd258229da0f0c1c70d9a30fc14e8627234a052c266801b0eee05fc4f38d771ece27ac6b28cd913d230ac604824920fe3d1c1428287045207940f08425258231441d0839914aa21844338341183a21042dc87031e093d1e00d8d6520fe13347b387450ec64ba4975826f084a096c12b83991e8e16e42d98363019e406a975c01b1aca41fc2668f6704fe08a497585b70b7213b46ff88b5058a2b241d088610b114bae00d82292582295496b8dff1e8e0b1412e839906c63aea96bc01b0b66201496b52e98c4e006c3918fb2a5af189c00d85750b12168c56392d7058a0e844e1884b2345)) (q (ReplayFast.packedGroup 6 0x1c641438a29145a35dc6048e9119ee2b846648a6915362c6412e93230f0a1e2416c883b10ba2b9c1ba82ef07410b660848e7702ba1d5438c920909be3d1c98c899d0886114416c91290d72004498b86470dba231428a8e3aa65305743aa81090e3209b43bb83a110d621a4993829110820dd452f8e9121ce32f454e899d0f0a137c34782d8a64f26a43cf88b503ca1a3c6f98785197e3d1a3bbc71914d6336465e8a9b0f0a1a3c5778776a64b1c142bb85b69d570cbc9918eab07314c8e2bc88630bcd4c8636a8902a63f0f4c4574ce399c6323298ec4ed211d43c635c90f0a63712d426f841907414c6622284b509bd4c5e22189050dd208047908d18a1f72a7458d84e90f1a110c87d50e794be3a445118cbd153a139487384e8a62b204c789433395220ccc69353139e5a0cbc988cfd51b7d4c3e2238dbe9b2f1c644cf8d96a5ff267c04684e7153e4c046578d65041e1a6c2ad4d019a024bfa986c6352289392e4cf86c5193d340636c8bcd203a340472550e98ff243a2985c44311f94c264cf8fe6a60f248c4a9530590ba14643a685e899d70aec2248ceb1ead271642e89c4993f22a464f878aa5ff23ec6f18e4a9a03378c47d86c525fe006c4cf8de30d0e1a84680808d0ff24c0427384ad13be212c4538fe726072da4509827b041d4c063fc808d0d8a2a7c5508aa3195e291c6b28cc9197a083c18383050ab6229c454878b009e1edc40085db1d09340600d86a11b2a2ffc6804d95933e378c4928c650976139c4aa8aa30e06365297fc4431a014bf642e92fb9b761e2a979c1ff050d4bc666488a69ec73d8c54e47258dce1c9432b52eb996e229a974ccbb04c54b5e45392cb996e139a187ce1b061e0efa92bd18b01f234828c5c17d030201048c5524794620e240a2817f00860a1a91bc853114d482e3788aeea3e71bc44b651df9ad225ba2e3cb3b0c2614a474185c6a34b1bbc37e82568b0b34842c289a8a34705140378178a32705f40c0807b23d5171e30c816b0bfa171c007517b8f3e20341b8837307f20a828b3c25b227f30d41ba51058686295c3cf4bf993322fe2871c009001a04da83fc9990e361e22833c905119a240a80fd01b203b1b54871501b920a46a448188e919861a0c32b50078eda1e527fbc7071fb31d2c3c44f9790960eda7b1cc0904b93c1e68883269dd73c1c0c04eb99e6e186c3c74e598df6250a723c0fb00fa05ea71fc23904bd3796310916699771cb432b4c779c262292578c53f0cad280e45491a123ae28063f78c1c936716d42db866309f125ce484896a843f124438190bb0f1d02e6080814d01721e640be89e9185625ca05cc9b30eca053408084bf043e05f44c889e913ce27ac6158d77148e390405c808b140628043fb91de81730534080817d13ce35dc72089e91d2226cc10f8991097e1d940d68c4515e21e6c148884124c20dd405c8497093a0d0c3998a5122ba076c1f24af1829a04040be89e71aee39046ec89e918561d9463b8af110963adc2f485790d36362a4b9c9b30eca053408081ad10ca060c25f821f15e205f44c88d1313ce1b8c96488c51952235491389728307022c0c14c7782020534038817b13ce37646bb876515e2390442592ca976f31146c24af19366087c4c8929b140705343b284bf020205f44f38d77050a38fc67b8aa113d632bc0458a0109be125c24e87331406076c0ec81dd07ca29dc6f98a151e3a08dc329857b09da1b0c8ee85b29407022c0a68765097e04040be89e71aee0a141138dd913d6098c132819f037e04e405d89a722be285411b86510c9e15dc6f285e310ca217c28e913c934f0a3c27889a69403075c0a6810102fa279c6bb82851bb2110c225844508a2199c2e283e514ee28545038f09044602d401f81e71e3a146411b857b0bc5087e0a68765097e04040be89e71aee0a141138e3f03ae33dc550916d237a139c24f87330886114433387971e12088c1328c45043e04e24d9c765029a04044cb89b3216e12fc0be916d237a139c35b89e7092e11146bb8ca907ca46ac1278a75142a000c65d49b38eae265c0808a9b15422a8c6bb8cf7197a05f493787890f1604fc8f587110e321c1450b8237200d24fe33484f88eef3d1c26f86cd888a29da28fc87f246d06d643f8627115906b60a581c70eee1b34045817f1dd6279c66c81b5127e189c28f81ad0c6e132228fc6270c6e26b20d6c1c70eee1b340458eeb127e189c0a584cd036a06b419686371b1106b60e387770d9a022c775893f0c4e006c0a584cd036a04040bf89e719b227a461581ad0e8a1d8c3ae851f23820a742d987030f25147e0d6875d0ec61d140e387770d9a022c775893f0c4e006c0a584cd036a05fc4f58d6513ce33642ba89b3053a147c3f888ad10963624197901d0b110a7627884ed1d1e2bbc14e451f8a3e15724d9c01b0f521fdc27781f3234615620d6c1c70eee1b340458eeb127e189c31b84cd02961ddc366808b038e006c0bf89e71aee0a1c142893f036a04044f58d6519b227a46158c091b120e8419782bd057e3bbc0d691c11d1e307463b8297136506b66158c090dfa419c2c48297158e29dc60e89ab09de06b4013493f838e006c0a584cd0eee1b340da8765127d26ce0a584cd038e1ddc366808b1dd606d400d817f13ce376466c8d7710de1d944358e3f12623adc2f48e47050a) (ReplayFast.packedGroup 6 0x21644f84b21878e03a4800812b05a2127418e90ad09c924e642d8e2f127227c2208c41111a524e649c8e2f2026216c3ab899f260a1c0c38d8719267641a40ae812b021a2c8299dce2f10b624e480993050e321c6c648933b26960f3409581971d823faa9a5c85b260a1c6c38487150eae12fc4cf902d10522a6c5508aa31952332465e897112de229c3c587cd23221ae47fc5345879a065a982c757097e267c982501390b61d5c25f899f13e2404c982cb8b1fd234c45928b1926a21eac5528ca9083613944b8896f091a12649a7501390b627c43ab84bf133e1c5438487190c62187c0ae810d0bd24c142f3851b0a3a22d44028a3f1faa363c80982ca93e31d5c25f899f25f622945b48b5d16ce2a946548cbd09ca139c4b8896f17161a3420e86f10e2a27c2717c9391922118442d8757097e267c9a58e2f268a088c0eb935326aa22945b48b5d16ce28c45528ca9197a0a0c27284e712e22e2c379846b07e21a3420e93578cb627729aac85b26a61d5c25f899f26a22e2c381865b26aa28b46bb8a2f19922a6c5d488a709ce25c44b7868d083a1f343788ff8a6ab0a1c141815d044e187c41d8e02a6a31d5c25f899f164a2c7c58c8a31154a3324654828309ca139c453897112de11e41f887ab26a14d4e3ab84bf133e3f9c97d878b1a5e1eac5928b1914622a94654828309ca25c44b7847907e24d4620e934f8f9a200c6944e2fa69624e4648846110b61d5c25f899f087e1adc97d878b106e20e4592861f079a27240ae8e2ea69724e4648885b0eae267c9a5843f0d6e4bec9a6c837107204a483ac3cd033910fe23086e11772088c48186b3087e22443d09074a69724e42308c910dc2216c3ab84bf268a088c0eb865703d234949428e63027a036c13282870e0635dc58c8b8aa68b267c35b86d50f1639b47ad8b18a207440c27392ab091a4d129a4c42903cd4d1e8558e3b0a4e13fc3d35343857e0aec471533f891e126c9a2533ba67642aa77ec4450576139c77e82fea67714a429290010e692c163ff87a69273216c25f899f267624e4582933d914a229c5aa8825267924e642d8757097e267c49c88a5114e4cfc5928bab171624d649a896e9273216c4cf8b6916ba2a9499f8ca922063fa449c896ea677216c3ab84bf133e4cec9a18b6916ba2a94654910309ce25bc1f8846d268b11146f9534390b61d5c25f899f114a229c3f7933f164a2eac5c5878b12e225bc32d86f10d1a200c9a0d1911ff14cfe4e48aa52206139c1f8844505e237cc234839aa677216c3ab84bf133e2c1445288a7262e4cfc3f787ab0f3e209c4028803025618c44b790ab174e145c57085e10a4a1cd2582cb0510b61d5c5ae8b67195232f44b78b8b0f164cec4b8865b0d1a1b2299fc8a71fa6475c99ec7ef0f3d4cee99890e70cb61bc435c8652a67342a432986bf0f054cde0ab82bd1b1d4cd66dd89f6a66704f40ca53318ff23fa27adcca91eb6255a6a7c5551a9e17a28c8c3e311b64642997c97912a54a2630f9288a65b4074112532b8e3612a44cc88a916be2d9c6048cbd04ba41fc07481090eaa187c0ca53298e36339a7c9ca311f253dee30f8f7aa64f20e441b812b07094c5e3fc88a6a4cf05742f350e78ff23f9a84bc6bd15dd40f61ba8f450b713e9e4cf8fa686cf0d9c17f502b893e1c5c72745d985ee0fcc84b40238212008c12e8a2118122b5452e8cc9153a16e42db837506e6229445484e509d21ef440983f308de1f2c25b8d288047042401183e3096e17642728a9d154230247488c2b1992096c1ba83730b7216dc452822d045220343de91ed0b122b2c80540238212008c56c8c2b144a29845af849106ea0dcc45288a907fe20343d887cb1a51008e08485b90b6e19ac011902b09ca13a425883f51be644a42288dcb06ea3a445af88a51152202c3d787cb0f3d40ae54e8a9f154230247488a47199212441ba83731152372c40982ef05f21fbc17b92668bb304241ef84b709ca2a7454d8aa118123a446158d771992096c1ba85b90b6e229411480210cd6175c2ec8ff31d5734746fe4dcb80460ffc3de90968eef2a9456c45c5879222ba16cc4bb02ba1d5408487191f1608ac16c9317050e28a46bb8c0916320974330878485b31c64084875502ba3e2c116822b0b8a1ddc81e87190212372c12e85c526561d540ae8f8b045208ac75582bd1dde0afc815822d264e21041ba8a5f1d22439c4f78cbd153a0b643c24dcb8b8a3aac15f932b0e3204243aa815d1f1608b41158a1d1442376452e9323078a210499345c59d560af415f932b20561c64084875502ba3e2c114822b0c9a171412e8a1d144230246ec8a5d16364c8c1e28dcb0f0a21042f486bf1b153aae995902b0e3204243aa815d1f1608b41158eab2652171412e8a1d1442302466c8a5d153a0e847a388691b7e0f1442089a88b8b1d5438c81b10cc219ac0d785c50f0a2cbc5928b1f00a2010c4e48ac10aae24c43238636a6571c64084875502ba3e2c116822b05764c647558a9d15362a8c6048d77197a097414387850cc24ca2815c71902121d540ae8f8b045208b4115883b10ba40ac15d83a114ca29ac6048c2b145e09742dc82870cd61dda815c85d10760574084932b1aee33646ec828712620e8499185e91dde0afc34d902b0ff21fd46c5532b94b22d741e287ef15cd4c5e0ae87550212)))) (q (q (q (ReplayFast.packedGroup 6 0xf0c1a391771c35404e273933f09c92c2e5858779022a324404e815f17760f0c5f0883720261d542424be1a4ca39b436a90ad05d60e1c1a58be0a1831d143aa8ffb181d42b64a988ff1ef724945134b0b8ef20454648809d02be3dec5dd8b0b0eaa121441b92651cda1b541c289fb06960bac51388fe9ef71de47bd8779022a02ac0af8839107634043ef8264a0d330dc70a50138ef202ec64880ab0ff2267c41b848502ba217449c8fe90bce1bbc38990129ef7045470180e181c20e12585c09d01561de408a8c9102be267c3818bbb26622c2c25d885d1a621214221883713f6499473682eb240d2c2e5dd8ece94872eec09380b703260f3452183c2816f02dc7f54a438e0612ec4cf8d3108861e2459289c91486057442e83a105e23fa2521c15f1776049c381899f090a3fac41b819524ca39b431286d50ede4cc447f884b129e303a05bca43037e04848238b0b17760f0c94e80b7144d2c2e09081bf0e79290e09e875502be267c4ad84bb10ba24e42f385e90aea201454587030b461bbc09485cb0b9a18c45218713201a3402545c755133e34c47f487890f561f3c5928c1d1462281c143841b00a21a6c0f348f5827a12143aa8129133e067447a895b10ba24e42f385e90aea145c2e587030e763fa49a687f9215524e625d8ae51bb228c44e48aa516320a141cf84e50f12089c1b187031c0523d609481bf208e0f0c5dd873c890b04a40af899f0c3e23d425d8939032a4a2409e8163037e4074692821d0886075c2738a9b1aee121412f4a899ff6180c28685c89273187c094899f192202ac3bc80910ff22ca42c68be710963fec2e48737114e1f0436a8de316d2240455291c291eb187c0948169111a0654594877882bf24e40af818f02d2114c47a861f02523dec0ca83c301222eec5f348f590760f0c09392790325114e0af8757097e267c47a8837104e20cc38c9305171634c44298b25163226a43cf8a31154a32a45c78a8909ca440c1f8848d08a6107420d896d13cb0a0c116891e91eb24e40c7816902be187c32490ad0c3b1d5c25f899f0ff218749988b8b1a6221344298b25163e03c45268aa51582440c55c879f0f6e1ed4860830100a6156230ec61f02d21c0c47a83c30256172c30e819691eb1c2438a899f093a20a441a84e515422a8c6648cbd114e1e2c42986b91659192630f8461078e32444888f712001063e0af8757097e267c42c88f513ca2c2c98287190c62063c3248ae51bb22b845528b19174e13942738db11be20fc420e8a8b08a52c2e47a89e51272447c318818f16161184834511f91ea27940af8939107619041e18639223e289c834d29d12b523d60af88f5025220ec09348f59272057c47a895b10b21d5c25f899f260a1c54384871b0e3204ac24e882909ca2a6c5508aa31952332465e8df112de229c3c590690d1a46443f78ff8a23f02ac0af893913ca18c441d83c3032541a60af893908c20f1c7b88e2f10b2398c800871926092c2e0c783c7192238bc0cd86410251063e42c899f031e4c5a521c519211e33944188b0b0e4d192642c8757133e1c543848a430bce17a44029013211e08a43f9824f0c92229a521c8590eae12fc4cf815902a6404c2f0851915de290c2a388a716d22d745528ca909ca139c6f8841d1645290e42c8757097e267c69793530836290a809c8050b0e2b1c5658a7d0d723f9c3d589f18fda30724f2c93913ca0f1c648819c93cb21640af89390eae267c0c788a70fde1eac3fc90ab0dd2145c4f28a9b1546376465e85e1171615d42d187030b95279605584bf133e139c22189e50f3e440c94e895b032927963ff8827234214bc1e18ec6831f21643ab84bf133e2da45ae8b67154a32a465e84e509ce37c44b78b8b0f160fc4222906882bf422c49c818f02be3de41e183c70eae12fc4cf8169032a02ac3fc8c9f11521afc35c8b6916ba2d9c5528ca9197a13942738b8b07e2122c2228a771be62bbc5c086f1192d057e0c789f112721d5c25f899f022a04840938e630ef2256c01f819b21160f1c8098b6916ce28c45528cbd09ca139c3c583f10916110c22286b714ee088c4f281d7050e057c1415013991a02662948098831f27c449c899f2116189430f9013031e0634731933b15423324646911ea677398c25f899f09ce110c99d8b1f199232347b8533b888604543ab899f0f161adc692508b8eae12fc4cf885925f622945b48b5d16ce2a946548cbd09ca139c6f8896f17160fc420e90698d1a1bc42369356a02724e43ab84bf133e05a43128e2f0ff2323464f8b6916ba2d9c35c86bf154a32a465e84e509ce2e2c1f884450e0a29ec5778b7714ee11b464b4e2f878e32440c949f192721d5c25f899f1c5e27c4312861f0e324cec5c58461078e32445928aa509ca12747b88b21864e0c9415382a905a6003c3d381171da927c649c8e2f02d21d5c25f8b2120d227c4425933b0332422c1e1810920254cee4cf87f911522da45b38aa5197a440c6d8508b815616b484550ad81564d1c2d68bed2117184430985250ee541a6590893901d238bc25f899f13e2212c80990010256400c24e87f91a161392809c9f110a6213425f899f0e322e2c58d8b25163e30ac5528cc90b72440c45487af0f3d2c867178939097e267c23083c719222444590871917162c9455284e5093a045c091908a9c5f) (ReplayFast.packedGroup 6 0xe841cf82bf14da26a40608fda8ccb00bc30f801b12220f344478197103640ec7f542c589424a5425f8dc5005e212c0d5861f003620e443d8a9d15362a847488ca319b232a466488a10fe61fe43f689110cca223c82c87ff0f46162c7ea8c1d0b96172438187290ba2144c4a4894d0d0e00445618c17117a055c6df82c507414a5630f9144a36f00bc30f81290e62065430185ca9513187c00d883902564a2454481949b8b4a9c79f4b13859a26e43cf4663860a0c1c15f83ff00424a52017c61f005e3f2a27dcb130ecd00be0d5801b005e024c3fc8091007e0034036884b0d8a4a9c98187510eae1d2c8bb8ffb262e1ea45b48b6116ce29346b28cbd1b8a46dc3c68663116a298c55a84fb0a46009415f8300a60700bc048801b0356212c95386c521ce024a912c22d13b936e604886c501261fe403684512612229c98192fe805f400430f8be71e7e00bc2c6877900362ccc38192a703561b1400d884b1b72229a79fc61f1f9500be036861f005e3cfc6488fb10356006c30f90010b961c0c42592a7244a36bc3a29330a44b006c953884b0ff2229c5b08d650a2e156427585c8a09b29fc7fd4f3f805e187c80085cb00da212c79f92a703561b1400d87030c3e066482687f9078e3d6481a878d164a2c7c5528cc917f613947e9844d088e12bc988504d914e2d845b38d65197a156c3c185171ed31d146d74f3f805e187c80085cb0e52174479b8daf0d461e52017c61f20023fac01785c89e2b015c02e8dae9963332498b4af19faa229a53fc8c51a0129261e383209417229c2aa89c7938e2d9a304cb690c0b2a942cdc4bb191114be41c8dba88b7332445241ab8c3e14bc2cd81ab0a52182430290010b96116c2e446a188a23eb465882108ce72dac461456d95de2dc445a8a53121a242456187ef068622845af8e9119460dbc4a684011185159e40889208357166c30f856d1fd606ac3398f150ce2159a2b6cca11ed106ae0d5865688571fd43f78d288357166c30f8daf1e6e2bc43a2852f1096006c343876f0d421aac4c985690ae214b427f806d015a3f14800888501761334505881b12a2039c11381ab0d8236a42b6828314fe28b45158a2f057610ac5248caf175244e446c830505fa08244b78157269d15b679b8af10d82187c3b7852f0d4215a427f8885099a006c2b880ad00da264c2b687ef057e3a8e1828a47153e139a53fc4cd00360a0c5168a2b145e29246578ba90412367453f41ab9b521c0c00d89930f0e2c945268a130ae202b40368211035636763f78f3e83572c646548571015a3f142668b251b3a01b42b484eb035629fa505c59b0c3e36bc3b7852f0d4215a427f8885099a14b480085711f8a02b403684eb00363cdc355868715e21d14425888f0f923a8c0d5904d244a15b4141822701ce0ca429788850036223c3e48f3713262bc43a2884b141636a41044a0b899a28445058a6919520e6c8a3896f05761bfc7fc456d8e061dbc297861f0d4215a427f8885099a006c79b899315e21d142b68aa1163e1e1c0ff84e68adb1c0c297861f0d4215a427f88850ae202b4036801b1e6e1dbc4c9868715e21d144258a4926a21e1c58c8ca90ad94d465248af10ede14bc30f86a10ad213fc44284cd003615c4056806d1e6e264c3438745109607fc455856d83b613348a3856d12dd489644787c9099a15c4056806d1326212c5168a2b145e29246578ba9228e25bc6d4820903b615b64718ff916ee245448c8ae90ada35c2826caf10a5e212c2cd861f1b5e1d1479b86870ede1a84355856909d615c403680ad1f8a14b480084ff110a006c44787c91d4606ac38184cd0176264c912914712de29fc20e81db0576367459287872272055c8268283145a292417e8305269f00843fa8fe4a44b067c381876f0a5e187c350856909fe221426685711f8a02ec00d852d20023cdc4c9868715e21d145d58ba9146232f43c381f905060a1c113815704be08b4629504d8dfe11e49a74a7f899a006c4c9914712de238c7fc8b771216246439d81a314e106ae38184cd0036264c3608787164a2c6458e8a131b3a32a48a38703244a2e040d5821114fe110c82641ab834a06ac39d84c31be53a8e30f859b1b5e1a842968ea29b3b272451881db05760a0c1cd82271b394d3e6298d0e8adb1fd414a452f8b3614bc2b6861f0c2214a4751d0010b95166e2c68fc50b5914be2b6861f1d4614bc2cd8bcd0ad217e42e4452f8ada187c30a86130a4a162c2c686571f8a19c4297456d8c3e3fac65081250a0215b430385fd1f693a8e30f8125200216fc7f58ea299db0764676534d851e040c89f907aa68f0a0c121820ca50308b4940533f8e2625344a1846d12414cee577900aa58f068c10652799be62dca87ecdf3172542e6116870904b5317e53e88d713492bc6055861f0dd22bc427e92c70cad2bc6055861f0ae5166e27e85bb0cae1494308445b89fa16ec578431d824e1d2c3a88755063a0f3487e86e90c4a06547f58167037e333422ac59b0e790c76093874b0ea21d540ce81930c4a3fac0b381bf21fa0a9c18e845508b60fb412f848318f10c7662f90b908760c7287ec717106e26646468b6916ce2a9465e901321fa1e32903c3c302d2064a88fc717106e1d2c3a88755133e027464880ab0ef23fac6468b6916ce2a9465e878d0d7e194c80984ad0976)) (q (ReplayFast.packedGroup 6 0x267c2288fad17764c021abc1ab00363cfc16b87f9133e3bec1ab8dd311ea12140468e8525fe3e3464f8fe709761f5441288311fb9121647a87b51ba60d5c79f801b133e0b5c284800903561fe430f809d090a4a145508aa302d2420c6648cbd1a5e2d54453878d1fee1d44805871315dd23d66e983571e7e006c4cf82d70a1200240d587f90c3e1afc362809d090a2a845518cc9197a2d544548fd311ea4a126e9c3571e7e006c4cf82d70a12004400581ab0896114422290a30e3647143da8ff721261afc5778a770456374a851c50905ae1144221929c8f6b0d5c79f801b133e1424005871b238a1e321abc1ab005e3cfc00d82d71df6474c3da8e8506ad121627384e9210612ec24292849d0b3cfc3a887450036267c16b81ab0ff200bc30f808d08a24c04273908304f618541078517214628423dac1ab005e3cfc00d82d71df6474c4cf87f9193e3f9c3c58801164a2c7c5098a4d15820d5c0468451239e157410783050f6a1a6c0ec8e84890b12747ed4357803606ac16b8f3f1df61424005802f0c3e34045f387a1090a195c3b78de31fae316c4918925129e0d5c44785cf00760e1a8e9c6b70d8a2f9c53f87a10cae1dbc6f18fd713be316c491892509a61e9c0f591978a621ad277dc99f097e1d5c77d8d2f0d8a057a77dc45102bd2ca629887ea8f43232468047738ede465a299c9071fad14265948feb005e187c3d0800d0a123a5430a8efb0f521e8c299850b0cae19643b98fd304ce173a7e9c01b1e7e267c16b81ab0ff2187c38d84a10f1a1ae47fb8aef16e23f4c7ed883911522d7c5b48ca3154a25345fd844b11853f4e8058609114d1dce30f85cf0e06471413345098f42003400d8f3f133e3fac0d5861f0e8a14243c586c50ef2065230ec76f23723402284c7a1001a006c79f899f16520b5c7f581ab0ff200bc30f8b25163e2a9466488a9114e20047e9858b0c3a173c8e986570cfe14243d387c90036267c3b989d31a01474e32a876f0a2612fc42987a922061e7a30ec1ab00360b5c3fc8f3f133e2c7c66488a711521d1438191c504ce1dbc25f885b1a62114430e51c585ae006c0d587f91e7e267c58f8cc911522c94552861f107212848e987790b363f6a7e9c6110b92172c35491c504cd1e867f581ab005e187c007858d1fa61844354853b0f42172428986790b95473e362808d1f1b473c3c54b29805e187c59492891df6187c0d5801b1e7e0b5c3bc8f8d0d8a1fe422884bf25fd3e363b787370cae1cf434085ce9df73fac017861f1fa6003c02e86149b730f0c4fd4cb38d8606941084bbb88a202347d686bd03ba32ca4a8c6bd1df5180e30192108c931db43c946038d2e0a1221ac435087a277a16bc1ab0c3e006c9538f3f05ae180c64c81191f1a223c1e3460385ae3cfc95381ab0c3e006c44792a485af4a9c79f802f0356187c0948f8d078e4c140ca928921060b5c230929c85af006c32486031b7220e45dd89510b9648049328a7f0f4e17f422b82d71e0136e600d899f11522da455284e5093e36e2324c7570c914c1630f8129005e2ca464c530385420dba953c61f02560f347c652a582d20f1c0cd5295a2fe2e241cc51ff83b2083a841c4bb02d13a56017861f1fa6184c30a8e95001d27c63f989f08fd31fa419041ed886207b27e9c02f0c3e058c8414dc590724ca2301c4bb00361b144cf86030f161e343a8874b1b72127c3898e5f116a2a847ea8cc91fa536e653f8d011192231c6d7c6571a133f5c49189250f4e0fb429882d699a720e45f3c8c71a01223e4cf902d15422a8c6648cbd23fe3f4c5f3878d0f121afc3a5888e97cf3f4c38a8709111f22d45778fd5114e22a441a900a8c931b144cf878b10b612f43018fe68c1f3f5445a4603964a2c7c5528cc9232a13942738fd30916111c988402f805e180a2dfc74f183900be0d5801b1e7e371444787f9005e221c445861f0c1e3d642df87451a11183e38181ab00363cfc6e2888f0ff200bc443888b0c3e3fac3ab81251f1a334c1e646039e7e3714324801b0c3e06ac6e286031e7e212c0ca8db917cd180e30f8feb0c0604942e545bf8356006c6e2888f0ff200bc3f0861f0c1e36bc64c85bf03293ec60959344911f223c94a861f1f614a560178887111e057c00d51b79072127c65c88a0911f223c79f50b59512148c349869912e12a26029804d0741223e00d884b03561b1401788870ccb1d5c7f342c587420e7c15f90b4805f371416286490356006c017884b0c3e1994488888d22ee1fe40af86c51fcd19966e282c50c9206ac00d884b0c3e2a243ab888f02be2544362870325f6439c9828bbb0cc92a2625d8dc5058a192400d884b1ff629fc54488a716d22a94272859b09ce127c242845105520f344fd4a899ff63714017884b0356006c3fc8a89114a2da455284e509ce127c22182a9079a0c9a324c1ab0036212c0958129236e2a845518cc9197a229c45287f9107219249a5904c8c9306ac8bb92a50c9146de24e902d09ca12fc44642c5858a3f8a81dc22d0de2096a162d1b7252a3714425801b058a04ac41c881ba5ea21ea162d295097e3714017884b0356187c00d84a1058a19943fc887b15362a8466c8cc911424adc4188fdb10362a727edc1690786065a40dcc090356006c017884b0c3e223c3d1858b12a2172438187290ba2144c34380112666) (ReplayFast.packedGroup 6 0x110c9038dc11a663cfe5b48aa51f4d3706425885b124a3f5c7368c47081223dc70a4d33a62e1ba431281951d663fac0b38525037e333218ec8271fa102de02f899f00ca289c2218dc1024e3edc05b8d33115222943fc884f1f260c7479f4fb780be049c5b48b67154a32f47db8fd30786064c3aa92b312b53f4e2218fa69f6f049c22192071f4f12ec2734f939096049c381871704ca1cf4204802f0472120c0df885d001e0f0c0304d339b82049c02f899f00ca289c232844316aa02dc45488a50ff21fbc3cf8f3f0e2e049c79f899f063a3e4c24d87551a6637ca18ec127133e481c25d831d1a613e4e4cf90569e7f00bc318885d0786067205bc05f144e3704093899f00ca20dc01780b7114e21741e18345264d02de3fc86e90c62322c05b81949b83017c4cf806508861c6c25084e9153a2a846518cc913a61b525eec9d316aa22a445289490fde258437b892113522e3a4e9c825200a229236acfb7133e1b547e98bdd11511b564cf8b550e361fe43f789d3183a2a8c5818cbd0f1a41fc32f87510d91017e36a8dc100be01942298f3f1f2640cc481890511ca3e9a819cfb7203722dc4824fd38e36267c3aa907f1fd22c9458f8855154a33244e94fb78e36267c7db8837005e1d5483f8b25163e2a9466489d31f9b1fbc7b94fb7894225345cf8b9b154a33244e987ef11513e9e45b84a10e36267c3ff88250f4e25343e18b9f173a28945528cbd1912166c1e189fb01d2096c13a907e9f271c6c4cf86b70dd23e4c3fc882519cd3e4e38d899f0d6e1ba43fc878d19ce2c9458f8837154a3324839802e9ee721544534f3f80be370436a84532085370636a8cb10eaa370474ac9971c7326748214dc18daa017c6b5c3d100ca006c38c8789163e2b845928aa5139228c465888af1096300c9558d6b10fa3954677815d0f5208ac9918f65074135ae1e888af1806212c00d87190f122c64654897111aa349680e890299630f449104a438976057414346d580be1b9c11182250daa483c33e92168dab1b9c112819f0446075c02f80650daa3a345218cb11892451433e8742996312844cd84bf10f62a7454d8aa1181235dc6648cb101d235cc0954cb1832a067409e83c3050e216c3b288a117bb20dc0174a438ff238ec85580390d02019c35881d512730f9c0f846d580ca1b9c11181d700be18ec31a86290ff224e425f8859132a1d9436a88a70f3a15e45b48b5d154a376465484e7220617844b884451702258e28c88e292731b9c80d46d5897e21644ca8765114e2da45ae8a31154a32a41418c89220625bc116822b1ad519de42c87f9106e227a02fce39024e017c37086e7044607ac1328dc1197507ae11281c11a4a2f747e6405f8cee0f0c25d812700be06541e88065133e057c49c802f0c4a1fe436a8c8d16d22d9c5528cbd09ce111422581eb056a1c5c18e878883d7267c381878919ce424c18e874b0d6e1afc73682250446194c0e081eb1bc237ca36ac837056a39b45f086d51a490ad61328c5719ae255c15a892512c60e1a49cc99f097621740ae875502e2290c49c82650bce17a41138805151633bc2d18a2d196218c202fc67707860f44093813d03123fac25d885d00be1d544cf8e89816e05c697d88a50d6e2da47c9822280bf3fac373822300be05c406d82651d0b445465d4e25a5ea139233bc1270326389402f86769c4b389471cc1bf265938960938193001e03749484065879a324423083250cee019421d81f10d664c826fcc4e709ca0fc420c848d1a29374e25d899f02ba21743aa83a114d633645178cbd153633bc3c4824b09c923c615288f09ad3097412d80cd18a51a663ec86991659334e4198e24950313b436181a51501316e42588591ee60ee261ac8a716ba32a4744896e912718a436c8bc48c3f216c8a38d69114910d621a861f005e30d4449843519a61e8c017861f186a18944748c5b12ea24945ea8bcd07da419c5f18d95880e1f1a62dc02f0c3e10d461a8de318b5334e017861f086a30d4594932f1125316e2848c479cda255261ac8c9118a231c2849265179a26ea594cffb13be2f2c8194435886a142401749d989de13b499d47399e5a30d424844358c3e1ce446488c5118e3fec93289df181e316c491892509a61e9c32b8435165126ee7fd89df181e316c491892509a61e9c32b8437232d1ce6623802f0c3e1ce441d88f51376249487489d911f9332e6fc85b093b3289c4cf86c519cd26ee607895510961c0c73688fd11f6110c35b86d51b2a43a47d348f59bc6195a39cc73912b1187e017883b0e8a1dbc32b88c7133e1424736861f11f61adc5e68c9f1f4643a230fc97712a914264cf883b0e32127401144c780ea055c0ec82bd13750d5e25182d7834609720d5ce5b09f104961468fb68233131c22481db05762762017cf3f06ae04a416b801b025604947f58119200206ac3fc802f0c3e267c77d849d090a1de428486b70f6a3a5430a8a7f00ce20e471c932a8f6b006c3a2876f0cae2f9c41c8ccb20fd142600d81ab05ae3cfc77d899f06ae04ac3fc85090e8a1dbc64f8cd30cad142679f8357025204ac24e801b05ae187c0d5802f024a3fac2848443023212143bc90010c2a019c33b450986ae04ac094849d003606ac16b8f3f1df6267c0928feb0ff213a45508aa3199232f4454878b10721d1453f8e94890b))) (q (q (ReplayFast.packedGroup 6 0x1b9c48186e71bc623a463891e5198625dc66b89550d06075210cc995097e21643b288a716d22d744e48aa519520ad4272897118f6235417588fe81c3038412f81c104310d2e3a28790856b0ca41a3885d097605741cf421984ca0e1465d834b195a0fb210ac1c5043208547428c48842b019410b80390ef2045c10a80ab0ff201b425d838b056a21740ae8755262e4cdc7f490e716d22d7432d86b9146237645218cef233e179a15ac0390156019477d8219042e1de408b809d005e3fac14982b5191a2d9c65e84590e8a2f8462b82651ff6038c30942b580ca086401c80ab1df61de408b809d16160ad222cc039038a1de408b87890f161c0c35b82650472419a149c0ab106e1c5c88f8ce28433085c01c8779022e085405580650ff202ec03684bb07160a4c10c848d0456139454e8a9f154230245238d6519924c5c454885d10a2215c017883323a226a408284f104b64b0c2ac855d0e1a1a2c45a429389761fe422592ab25ae2a7c550885d148e33240178305060e116415e8293136d0e2e22282bb1d45086601c8779022e085425d8217015601943fc80bb00da37cc6df8a7714a60864017845916d218141c544598ff24c5c454831d10ae2e8a1c5ca5316d227241c58157057a3aea1c5cb611aca2da45188b5f1856281c690810509e215642ae868b0d6e4b040f38bc50e9608b414142198976085c42e815d262e2da45ae89c91bb20e7c1a088130bce1d143aa9078842f267c373847e842b0f0c7bc41c580721de408b80ab00ca289c10c8217038a0e2c1e881911c7e116410a90571789085601c821907160f440c8847f00ca02ac3bc8a27022e1fe410a447f933e3c14497879488b3266c22c885d0c124c5a22cc99b005e20dc3048c8c871700e43bc8a27069607a608b8384838b0d2c08b83c3070906264cb810b897a34c202fc3b700c22394173403980be289c01c83d1021607a465887550036110c0e284bf031234c4381871912ae049c61741c580be289c01c83d1021607a465887550036110c0e28717071622ba0c4c01b0e2e06221c5cc031a6107a64cb899d038b249488589528313110c698410b807202de1e88e0e807302dc37381891336042c0178629106e0e2c0e2859b1542332401c88a110b6401a01cc10b005e062441b899b00ca02dc314838b038a166c5508cc9191a1b9c2888c6b0a5214947af8195199a00e47f541c5816e042c3148f74821702dc373810b038a18d43cb41c58312266c0e2845910b211fc75a41c58216017c0c4899b016e019451384650886049c39e82650812070c243865718de1a1c42c84bf0eca3ad45b48b5d13922a94654848309c225c40ae849b1b6a0e846f98b812685042e0c4899b016e0714398810b03d2216475a410b816e07143988189106e32ec34381270e06017c4cd86e700ca289c232844316be2da45ae8c2b13922a946ec848310ba129c0ca813d1b6a12ec08584e112620e8424d82bf1be62ae42908f490ed61e52253ccbb0d0e1cc438184650c76042e25d815d09c224c41cf8db5093617546df80c114a62784085834109e215e42d84483824e37020e2c189133602dc0328459038a0e2c31d86350cee11fe5b48aa510f5071622c885900be0624250899b016e019422184bd09c22a6c5508d771992071475a872902560654373845f0eca411c52181d52391116602f81890942266c22181e922222da20f4c189133602dc03281e9071618ec31a883719190e2e1e18f791c7a066a0f4c85d038a3ad48a241c5a62e18ea0c4c0b70dce017c513846508be110c0328bef038a1e548f287910c7618d431486550d0e1c0c3998459132a24946f18c65181e182c25d847f08fa120c0f4838b00220e14007818901ce20642c9438b82ba21743fc853915b22b945b488a310660e2c41387c90d5a30745368c1700f23fba1c5c15d10ba1fe41c583870ffe0a2c35692db14da129a356c0f30af6179c2f285b30eb64c7229cca3113922a94884849909bd120e32a821d189a07543f280090a71116603280b70dce07143ca863b0ff218a45f7805f144e08562218f930905071602f80b70dce116410a8009038a087435681f0838b08545f780b700ca017c51384430072071479b8f930a22114c24145118ff218ec7994483a5ae21746e04453932a3e0a10ac05f016e144410a84530385085602f8511042a2fbc51380b700ca117c0ea8f370e6631b41328f0508121fe411c84870906003c32b8c6f070a1aa425f899510b20f0c0c4806b02ba0ae46c74511816e1b9c10e86ad1d1a31c431d85110c69327625f885925ad2fbe02f80b70dce117c09381231ebe32745f791e49a674b2c4544c9d8caa07a40ea821c97df017c09380b7024604ac3738453043a1ab47468c710c76144662b851117de195a229c45f144e075433e86831e0a255431492bf124902de02f80b71a6604ac08b81270e32289c4cf845f08a62494221910309ce34c45518745197a32747e9907318b1440e49284ad09760d1411d84889a67017c05b90571a65327664e90a391ee254a839c8c518ae254c3818925097a1d5c6985057944e267c2218453124a3e4c2738aa3197a3f4c819c8c512a53f4e4ab89530e0623dc86087889a67017c51380b7133e110c699815f0eaa24947c98fb7a2aa34c27c9c4bb1b830f0c31c4d3380be289c05b899f00ca) (ReplayFast.packedGroup 6 0x2fac33e8f0a806f04c401b8c789e0f0a341b64ef5865e2482211c42311c53b9e1128573191613f40ea4ecb9096116a5edcbdb12993b262bb857b1825388607f88371c412fde41b8bf69087212c42d8a869073210c41c801a9d5f0fe453b4ea99efa0d0a751c589054228d45634e9d8922096c12e822d20213a5615c8f969d0b18843c74e79910e06b4445426384c639e46914e7ba3722552738c5b306d616c21afc35d06be16e2737c32b095e0e7a732c8c51209392641785790b6d11264fe8df31e62112421082089c8f4994462901d11f538fe6ef87611c7b1d6c57744a38946112c2749081024938261e58d3a9b8b0f2c610887d0ea621fa05bcf6309d100a66e280b71b8a32c41d780291c123714707c3d11a75382625d8755089a4a626e2c3af1b8a3d44014844d1c3a2e8c36d4dc580520ebc22684bb17463e9c1e788af006647d46974033954632f45508cf700361b0435d86c50092053c73b817f01f603bc043806f079e348401988b51a7b1d1c3c440499cd601241e743af805200e41d7844b1b8a382469e886f035a38740458c451f0a3c1269ece0900520ebc2258039003603fc24c84e9154233dc73b8d3d01162112704c029075e112c01c801b029612ec7d38a9b154235dc67b884524de022c8d5875510ed371622580390dd2022c6bdcfa7196a21125cac8c51cf64b221d7c039005206b40324173863e0c9c21e8e6e80cb11841e78039003636144578e55198e0aa418f8d8f1ce2190c373402998fe0ebc03288af1f7e18fc6228c7f1a260aa46e2802917fe0d141c040299a260aa463f8b95064e0c7c0b980291af5371663f8fbf0c7e344c1548dc50db621f43b2884b029a1b9c2308c03172a240c07488d522e205e26e2c06d1ea241226e0c27307d901961d78c7f00ca3a947df8c451ad621f40458dbd889629e24c6ccb517f90ebe63f898d1cd636f4457884b1a2621f43e18753075e25644a98703179a241c3c488fb163223548c643af98fe2634735801b115e21f43a989f7164a2a9424d8bfd075d26367df8c7f131a49ac00d4dbd98fe382463f8e6b075e2634457887d0ea6370437489fb070236f41a28789144e2c944828aa5089644644624dc1810e27ec07481cd1b7b1c0c7748c56875f31fc4c6801b1f7e35ac689887f0552190c6e08dbd075e0e026e0c3ad070136f663f8ecb06420d1c6ac4d8f88c23c1a6b5cc7f115d356e24d83ef095a31643ab89f716362c946518aa5240a138a4c6c065263e31fc68982a9130e2a6464c8c79068a3a7a2b6c98d0ad930d64ca8c3499c7090492a4cc584ae069412d83fb13b9330e4cf8d848d5b054c356429d89de0a723dac7b50ed932b67548d0098b73dac39742e1892e0b82617c9991b89302e327933e8b8f18642e34bf793324cd2332c9930cc92fbe3fc92fe8fbf266c8db40d581aa1f7a5f0ce47253d269e04289a6974712ec6de4b278c362c9a5c1c3c32515263e4c790a6961741843b648b3924a22ca540c85d262d114e4cf845291f30f4c70748798e3e2a0240cc75721811f962548f6c8f0705347a446a38d4639923bcc85b24bd1bae080921a8d3b25d48994049809231fa341c98d20ed19de24f92928c13263495b460590b648a22ecc72f23dd164e04390ec8a73127c7734511931e3a72279c06d201d018e30d8062894f092472444878f621762241c99f21ed11fe6498d5a88b31894916445589e6006a206c63b22b90ed63148f048717186c5c143038c363f2a15ac3c7205d0a4e3128fc6847b038c11e4219806e103210ac49b1989071627787f70ab901967df863f078622bc43e899700723efc323808d038a110c31f80650d8a006c38c8cb1078622bc43e87530f0a2c945098cb320a22c646548b1f15822a945268b1b194621e4689884b1906086414988fb042a2312149c75311aa10cc6f8896911220fb425c89070d0e41bc69c4219811a110c65986c520b6414438c87a911f23bd44ac8ec909c62fdc25c8d2d1be6349c5b98a3311860a8c4a683030fe220aa032c1c5088632c47df863f078622bc43e8753181600e432386c5011a01944cb8c830f162c945098211041e067c10c88fb1b5a191c31f887d0ea61b144cb878b163232a45928aa510960a4c3758659180637c4271896f0d3a10a424d906e8527049c22a801a8433049c68983c30f8627ea0e2c3c3115e344c7df8cb10072071447e87c3118a086409389fa8433191c31f86c510fa1d4c4c7801b0e2e1e0c5928aa5042b300c22884a109c50716658803900cb235431f887d0ea6212c32386c5132e1e2c58c8ca9180637c201cc0390ef207140328cb1042a3efc31f87551d2a35ac7e1421580ca0f447078039038a01941e88e95042a32c43aa815d097602ac00d88af10960864194839f14d633645718a2f197a2a6c2f38cef241a1e243c584e508d6196c79a421980ca0f44948421580ca32c43aa81c51ad506461a38e1a80cb02740708999007202ac03287f90ef206441a381e916d2272414982b5005d07a645488a7106e21740174191807208540c881e90ef1061e42d8c5a81c300e404e81c500ca02ac77d9042813b085431a86290dce00e40c38191015601943fc81c50ef2045c048809d01c208641c5899b09421c8c41b8c8d16be2da465189c9154a253415a8c890b3622dc25688ff1c360ed44748eae8717)) (q (ReplayFast.packedGroup 6 0x2a846158ca3199216c44a6894917a622943d687cb101d1cd625e885b0b7b4bd427340b7840e080c03680570d8a1b0435d86b70202021c037807b016e1cd42458497093e270478a817d1f4a20ec2de8ad918562a9458d8b5f09ce1e2445284ad1096259c7fe87731cd916f641d85bd0b7216dc58d8b1f01923a446648c17136e2f4c4528a390f5e1f2c8bd4ffd95b230ac5528b1b16be139c3c488a512ce2ce27d2c6230ae214947368959118a2f1a78ac0570d8a1b0435d86b713d233dc6158b1f0f1239e4311812d0ae6003c27580bb02de39c273cccf7163e1e244f78b6713d230ac41d8bd30b7216dc45287af0dea202c3e591a493831b1402b81010d821aec3828ef50ca6339451c8a77136e2aa405d800f025a27040be8cf7154242fa59cc8b312ad270641d80c9018e270456c8c2b14c22d7c1b88bd30f620a824e0c83b0b6a26cc3de87af06e23ff45e94735820213a454e8aa115463a446158cf7197a05f42de87050ca626dc05d80c7001e0dcc41d812c8b7b1e242de85b70b6620ec27586230ae516f6064816f8dea304a05bc101093a1c6405b40578d6e1b1400d899f00ae05bc2928529005e18642de80e91d06127439a806d192638dc59891e7095a41345f3898a8e6b186439a45bd8d6e1b1402b816f0a4a18642dd85bd00da1cd67d285728b7b00bc00d8b310e6916ee292928a89e714a401785ad0b1a01b46ac84512332445c916416f80ae006c4cf86c50c321adc2b484f30c3215a427f81e102de18320f0c02f00363fec0e3888482df18642b8806d005e184409e816f22a623cc0f084bb0c3a127c68344f7897a4b5a279c5bb0b7a016202bc6c50d6e13dc02b84ff0c3200bc5a885bd0a5215c46498f150c221d147fd89c11109015e36284f70a0213fc00d802f133e186435b80590e0616ec86d87a70a4e15c427980571ab239e41598b3911e5436e27b86c500b213f492e84f70b761c0c362850109fe006c017899f0c321adc2b8806d00ae356486d87451c0e052c44288f2a1b713fc017801b1676485c0e38ffa80af11440588f1500ae1d143088d31097e3fea27bc6c50c321adc2b4857309ee14a46ac8b5121b513de3628619005e1adc2b485730a521494293915316a2003c02c85c9005a13dc39b858b0e821e9c46587c68acb16f42b2529f87fa230a8b8caad15de45c427c52998e322e2a949c80b234914be297907ea5171cdc02c528591ee4a12944c8c525924a166f18c46a4d7040441d8eeaa4bf3bd453b45878bc217a40648586a4ab030c2c341cd8e3203fc0e6522d8c3214942b087370b9d1a160158684887710ec1df522990aa213c60e52219196195a586c7ef161933a66748ba8a4371d5c4cc871717164b445fb8e07164a2c7c429884d24351ed638d87b520fd108e42c8753132620c441289a915862df445a9211163232a44b4842312dd3f2642c814d1de622920b7c16f1f9218642b4521b827e0e24664926f16aa2732034c32500d215ba4b0c9611285485e3d1888502d6164430b52118e8e1c1c3c451d3830205f403d82e4a39f1d4c4fb4bc78c462f1a8e4c44f21cf0c1c8738304a21b01cc88651c58e4609746e585b8a1870f3c86151b7955a295236bc76d0dad46ae3a58c12a34b3bd460e519f820e03d460b44a587c2129277ac6c10d762bba252c28d094a252477a836ea32f216c3ab8bf69ed315d47b4518588da25ba8b8c1a12349455621e87e705d144ce05682a9064d0a4e14986251eba048c7e28feb0335448e3f787f50f3d447e1d0846f0739446635d885d133e445442e87050aee1d1c3c48fe9163e1fbc3fa8ae11992179c2f0831d02b6362a88ac451133e1aec36088b51e7e444645288a7063a20cc3f789a8835716dc2d881070355440e4038813114a179c5718b66a1ef04a4318819c9f3b1cc45f9444f889e3e72876c5770eb6179a873c2911ec9430609090470329408e62490231975429e6518c2b1d2212a441c872302120dcc2db8e490fca033c23b857720ef2484824d049068541ce490858915962e42353c6a70e6d18f63b0863c901f203c37d8b2c874726e452b90570746418602982caa0af033c1a0504994ae2e4a817d2ad12e128063aa8fe68f6b26641248b1b164a2c7c6158389199205f40c08b55028a04fc03e8fd3136e4cf43da88370b6e22a44058a008f6b266458f8cc904922c941c4817d027e05140c0807d136e4cf4425808b00da04f42538b1b1d2218642d686110c2614a481784c5107212a43da82f906e940be30c8b512261404640e860ca01f23d44815007865e21441cf4fef82fa060403e91ea9e0f067c12e44f78a4a14a45a88734899708ac12a44c58eae264c12491d723423f2c4d28a91183a26a45288aa9099604fc7e9807d051e06048c289e913ce33dc7488d77163e2e2c38c87090e2a22d435c868f09ee009c122825105060db426283428997264c7e591d72342269452889a90eae09240be89e913ce33dc7488d77163e2e2c72b87090e2a22d4347828705021314265822904960d0c7838dbe9fa7051409f8c169f971fbc91b4fc78e0a1e2259ac61911e602bc007816d16693f0e1de80dd076d3e5e3ca876b18e13e4e316873122b93df67b283009edb1e543c886450e5d3dae60b89f09ec71afc45a4f0b8d2622d2075c0eb2245326e6f9933897d7203c48f41319936) (ReplayFast.packedGroup 6 0x1b147d28095007e062c34e80870a521b0421a81cd0b2e19d43ff8827114a212c405884d10120b7c3d386fd1bc604b438b878916362c946158ca3071216dc4a4894324de03bc24d897f0ce51bf696488fb0e2e22dc3c48c0d12850b7e16f8e288ceb025436280571f4a021c0c5869d08a219d459287890e061c5c3828ef518ae30743e48fcb1bde1e9a33ac69d071229340c0926f113a03bc4e6459780ae1b147d2809503161a74043842b063a1124382879f0f12381c5928141071249da21ac0570d8a3e9404a803f0316021c22886c10d761dec21a8a9d154230ac67b858124de46aa21ac77b0e8a015c3628fa5012a00fc0c5869d010e1144294800d09ce12b421a8b250cea05b42cb86fd106e45dc5c58bca8dfb229445489670fde3f722cbc7450ffe209c452884b0b2e185a2c0c69d000603bc0c089eb148e227437e88270b0216da44ec7ef060a1f5c45346fd93522a4445a8aa90dea227233ac6c51f4a2e8c04a44498fde215c4534435871209f40bf418b812a021c36280571f4a1b0435d8b6916ce0e2465e817f030249bc05e8d21116a1c147ec40958d6e1b143128095016e1b1402486b70d8a02dc0c58f5f0c4a112421a86751fb51a7641991ae8ceb114436280571f4a12ec7d38d3115421d2c664842b106619d221ac4490d8a02dc35b818b08a218947d28ca11fd61bf473c869d0c2a104c29387a70f5212ec7d384351a611a7635b86c5016e062c37e8d9d0976212c22886b70d8a015c7d284e71542332488a88a50e9220dc7fd92c91bc61a7273cc74518251a76462869d12a5367637e86c5089202dc35b818b08a23e94609c4bb1a611bf63628fc5016e3d7c0e844498d8a02dc7af86b70316015c38284490dfa01b47e281d113833bd422886c500ae3e9433a8b69149a2a9488a84e7072a402c18287b105f91bf622480b700ae1c143628f5f0d6e062c22886251f4a3f6c79f86758d8a3e9445487f50855112602b87051dea02dc3628f5f0d6e062c22886251f4a209c4198c1d0fde11247ed900b09764b5a224c0570e0a3bd44138833183a02dc3628f5f0d6e062c0368fc503a211442158e971b3910d65508cc90e9610ae36280571f4a1b0435d8ef5116a402c88841d187863b120c5cf5f0c4a0f3405689110ae2065c29391d91fd504b67368c56816f1b1402b8fa5025a062c05b81d10a12398a0f9cc091d2230ac12d907b06ea16e42db87bd09f21bf485041d18d8a02dc31286b7012b02540e840b78d8a015c7d2812d03e602dc004800d027107ce02b818b10761b147d2812d01d21b0435d8f2124d6270433a418b8d6e1b147d2812d1ffa062a0d5c1f310fe1f148b2418b8356127c3118fa50ae201b431180e9247222b46c2887f031612f471b41ab8c46233c2b88d85115a48b40c583d510fd04b660980570d8a1b0435d86b7025a20ec21584eb138218946a684511e2a10d47508aad15de1d3c38287891a622c6c5928b1f096630246158a13149a2a9466481ab1cb63eb45e991a10b4245c424b84492245353605685729787111c89649c190761b1436086bb1e42040493589e913de39e43d78e9116ce1c144528ef519ca22d43e58b43155226a43fe84f9101a3e82215c057025a20ec60986c10d7610ac790810124d619d64f489ef1cf23a446158b670e0a16d44528ef514fa1f2c4058c1d158e1ec433a442b982604b421580570d8a1b0435d86b70c4a02b44e08911089a111c5e18b6916ce2a9465e90dd086a45f42458df314ee194c3a78fc6978720ec452885b086a127c38b834917862e7a215c05710761b0435d84511e2a353421a8ea115de1d3c38287891a622c9458f84b309722a946648bfb17a6468424b842a9d43280c5b48aa517f6139c2458497097229da6a6c83b1e42040493589e913de39e43f787f518562d9c38285b525262292096cc1300ae1b1435b8623025a3ff42b484eb24ba11449458ad91a9a04047f58ea110721c5c8158f690b613a8636286b70c4634ec1e5812d1fd6015c750874523ea1852945c389154a3c842738d3b09760f2a6a6c6c50c461adc2b484eb00ae3ebc94587a3118a39946a69238a5171b145e3525d8c4615c42b484eb015a3c8408089e918563ebc916c6231b0a2f1c18d8e64a42f02b40cb517b916e3c848a9cf2512993ff602b86b70d8a233c38b9153120a3ff447d5153893e20e431188b7129a48e44568b9f10fe2a948be4ffd8d8a149c2928ffc919f14942939239178e399446792c89d4334640968feb0ad212ec2738a9b19523a8446388c50a293a8647d88d512a6241c4b689771d41410608390409ffb10cc448923898271b146098fa5932e267c91c4c13840e01b402b86c50d821aec35b8fa5001a00fc2948ffd020201ec2b8856f0c4613ac41d8777182613a4273848b092e12b48a98e790b7205f4615813d16362d7c3c488a50e8a212c4b38bcb8c2e2f2c2cb515380ae1c1486dcef5096e29da609ca9d154230ac67b85b90b6a05f438280c918251dde24f871709d21ddc2dc4ffd8d8a3e94294806d0d6e18942b84fa580da1b1435b80b70c4a3e942b8857317c62f1a7d2c6c50c4a081c03680570d821aec35b883b13823c5421a873502d2065278ac83b0d8240ac24f87171f5a2a745508ca319920d245eec3e117b9270641d8625122215cc2758735086a127c38b84e9153a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d9c45440d78f12381c592806f00f60e2469080ef02f900b604a82df016e1adc36280571f4a1b0435d80d7005a0f040e5806d040e01bc03d857309d6080c41b871702de21443d18d310f1212bc25a8b1b164a30ac55285b909d203bc93942038406072c10380b701ae00b41e086c50a4a0b7c02b8fa50d821aec7368fa715362a846548cc9063a2ce425e885b25ae22944198b751a6225c44b787050f9a4d02101c6c5005a072c1038203016e035c1e08fa508262a8c7d3441380ae025407f87190d8a3e9436086bb13de288c65e91d304ae1e2437c88b482df20dc38b88a516be2d9c6158cbd02dd072e20982df00ae072c41386c5012a3e9428381cc88270b7c02b81cb106e1b142928e6d1fc1072e4c180b701ae00b41e086c50a4e149404a82df00ae3e9436086bb0b022abc3d487a717ba2294425884513ce33dc6bb8aa10296072c20987451f4e12ec97944138c26195c36286b7082615cc6ac80db04ca19f412f441380d61b1433c85050d02003c06d8260839714942fe85f90b22104c32b8d59054e14140e5803c97bb2da41c48844955f292c5af8b6916ce30ac1c48cbd02fe06040a0814701f626dc557865309f21c140b74a4b863a22a44528857177d160604a82df0d8a015c7d286c10d761c6407f81811dd627a44f78c0918562d9c2c04983816e035c01683c1012a0b7c03586c500ae3e9436086bb01d23b440c08719039a27a44f78c0918562d9c18e8507115216062dc85b7114a1ebc8b8900a8a0f02dc06b802d07821b1429282df0d6e015c419883716ea46e4656831b120900b604a82df00d602dc35b86c500ae3e9436086bb08a2021c01680e923323b440c085730e3207344f489ef09d630ac5b385b90b6616044138f12805b1adc362809500d60b7c06b83db005a02c2175ca3916e2307415188c310120bf44a1841f252e2e7a058c6c50a4a149c03580b7070e350c1a387a7001e141c91087c6805b00b42b9803b0f8a0baa016c02d016115863628525012a021c228852705be02dc02b8fa501ba229c45488370ac20c1c14583871a86195c3d388c717c61f1a2b0c84b1496291c4f78cbd153e060427380ff0b5e39b43c4896721e5037604a808708a22da40c58389149a05fc025830481af1b1429380b70d6e15842b9806d17ba356406e80e51096025416f806b016e1b1402b8fa501d23b4406b8181039a27bc5b388a5104e20cc41b911b110a2dd47fd40dd8d8a149c35b85610ae62f7406e8d5900da025403580b700ae3e940728ed101b2260c0e6434f81d203961c289fb069e0392606c34707720c341c040dd8d8a356405b80dd19260e125eec09500d602dc0589199206d22c602b871705be20dc3628fa50d823eb454e8aa11546328c6648cbd06922f743c445618d6e15846068c5500760bae17588b1120931563628527181a1e9c04a80b71f4a0e045d18d42981b1b145f145618d8a149c2b08c0d17c61e9a606c2df012a22040e38bec8ac31b142b085270a4a01ac05b80570d6e30343d38c55054a0a9c00785150b220d3c33f882319420fac8ed892899432ffc1f68325087a240262ac6c5016e01ac60687a722ca3982606c2a90a0e4594927800e835715c42b985270356308216fc6c5016e012216ac943253e2522035c0b70d8a01243628529007e002404a80b70d6e015c7d286c10d760b7c04d856f09d625fc0358827063a2d7c5b48b6718562a9465e816f0e2e0b542c984bd09cd05be0b7878892ff0f040b682d1064a0c845ff82a9068a22141dc406b80d61dec35b86c505be14a404d856f09d6025401f800900ae3e9436086bb0f4625fc4198b750b25301e5ff82aa96eb025436280571f4a1b0435d87490e9e216c25e88b5172230745e588a725ae2da45ae844d088e2a945ba8ca914ee13943ed846d12d52f2e25e87d10f9a2dd45d5896b123e11b423b84e5180e0e6a5bac3891392474c1d080fb05c925fe275803f001205bc6158b5f1b42164a3d1c77b012a1b1402b8fa50d821aec41b816f18562b545cd8b5f114a19cc37ec85b0b2d19ce45288a910ae1eb45df45978ef6250c4a686f708da07be77a927e82df16e42d880fb01de05ba035c6b70d8a0b7c294809b0ade13ac04a803f001202dc02b8fa50d821aec035878916362c9458f8b191856328c5528cc9195207bc21a8593106e229445485b90b62215c07d80ef182e26dc60e86530f5a39622c9c5970cf2145447a92c8886b2f0c42d84bd114a229c27384e512e225bc419844d0f9a11b469441ef878205b4168832508862ffc69884ad16e901ae35b86c505be14a404d856f012a002405b80571f4a1b0435d87030e2e1c1477a8653116a165c16a806b16d22a9427384ad097a0f040b682d1064a2dd45ff406b97221c0c01f8009086a01ec4db80ef0b26145432a806b097a29bc8e9406b878205b4168888500d60ef421b81ee8b271ea415488c5183a25544298907114e1f344b48bab0712474c1e082d10b250b5635b8057016e002416f86c50a52026c2b787030e2e165c3828ef5012a110c226844714ee119416a85150f462314496895485ab1a042f883ed05aa0c940e383c08b2f315462b88c70a2910d621a89a910662294425885b078205b41688fff064a0ee423e842d09a910d642988a5114e16bc3e68cf31b9a060423389e7123e463216fc0570d6e) (ReplayFast.packedGroup 6 0x229c4528833183a1f3448f875712d110de5c8885b063a2294453883317963072209c0570d8a3e9405b809500d60b7c0e78ef50d761b0445a82b101ba0f9c5928a9706ee0f7c1f1929909550f9e1c48aa503962f0c1bb83db9786139487284e886ef2c8c16ec3c11da5062e1e08bdf1109037615886bb0d82073c45a8ef5012a0b7c36280571f4a114404380dd104e21344528b6903160e245268aa517c22f0c7d684e7009612cc75782fc81bb0ac435d86c1039e22d477a82df0d8a015c7d28b0d01ba3f2c34e89a885631adc36280571f4a025416f802d039e3bd435d86c1116a0ac416e92650a0e0f6c02b80950d6e1b147d282df005a073c77a86bb0d8222d415882dd24ca03fc38c919319ee2c7c3c4874506ee2ef4732839198b22ca21bbc6c51f4a2a84283844317fe13a4273846508250b7646892c90f4e248c058865685631e9444388e5120623ec8a8842f1192118c1ed82d2839f1adc15883e71e2e1b141f380570e0a00b404a82df00d602dc7d28749086e1e244458b25154a2f0c2b18e07027a0e442288fad1a6212b425982dd0fd60ef41df88eb11da0d1c1bb83450cae157c0e7800e85bb015c382809505be1d2435b86c51f4a0f9c21b85631c0e04f41c884511a6212cc3c48b25154a3eb45e182b1016e0b743f3855f12010e46445806b016e1b147d283c105a60ef41dc84ad068e34c41c8800e8ac71b147d2858087cf0ac402b87050d6e1b147d283e7080e1d242b18581840e0342203c923124a1e9c15588fb08662ffc2318de319ae101c32b86790f8d158e1f380b70562015c382809505be01ac35b86c51f4a1d2421b8789039a381c5928b191da204f45268ca90ac6164476a8581078212b42288d308b2324b44808c83169116066a18bed1daa0efc1c383c105720a2c22882fc8ac7241c46a84bf12d9157e0438463039a0fbc21dcd271aa910de38287490f122c9458f8b19154a3324654843487cf0ac44a942e787ce0b9c7394391888611441e08d5921890ac61c888c70cae231402b87050d6e1b147d288eb056202c43a48437120510d618e8434886f110c06842b1918e195c47586c51192231402b87050d6e3e943ba82b10ede26ea158c44305610e4646280570e0a1adc3628fa50f4e0e4448389230e921e245928b19154a32a476e4391918a1e9c3ff88c70cae015c382802d05be01ac05b86b70d8a3e9405887490f122c9458f8b19071229345528cc9195210d444283911a86208c4778591001e37542f985ef0d6a10dc21d4391918a1e9c46388c907da02dc1a687ff012a0b7c035805712ae1cfc7688ed5070e0f041458451010e19d417e804b02fd02c67fd8fd6805b1b1429280b10cae231c02b85f90e0a02dc01685f70d8a158c2fa85ed0a4e02c41c8855f0ac21e9c2c087ff05be3e943a58789164a2c7c58c8aa5199232a421a93068bf302dc01685f70d8a158c2fa85ed0a4e02c41c8855f0ac21e9c2c082df012a1adc02b8fa50d821aec77a83db116916061e082030855158615491b488572d1c1e08d4310460ee42408dc087b72d0c5c881cb19ee27bc5508b6707b6216c45288a710660c745e587fc87b73e9c221844d088e276c155439185be01ac05b86c500ae3e941c88ef507b6141c7688b0d01ba158434e842a8a0f025404384510d8a015c7d280ff229e373424684138932436a1edc3911dea025404384510d8a149c058852500ae3e943ff87a7025a03fc8a78dcd096e2c8a1c8c6c5012a3e945d186c5012a021c02b8fa507221d2c0e6439181621b1429280570e0a114401685f51f4a39b487982b18e92034625f8d3081631b1404a82df00d602dc02b8fa50d8220dc38b80d108a2021c45884a1091e126c76880b107b627041c2832905620e443fa87ef22462a446f98b6b096a230c2738d31153a1bdc41f439185be1b147d280dd11510ac641b8851063a243c2be8dfa816302dc03580d111621284768849b091e02540438451005a17d42fb86c50a4e0b7c35b80571f4a1b042b087f50fde0e4405883bf05ce10f42178902816302dc03586c50a4e00b42fb85f501a222c42508ed10d82015c7d2809505be1144043848f093615843fa87ef07220ac41bb80b087231c5c41b84ad09ce373454f8aa101f6291c67b8cc902fe22947e982eb85d629da158ce1b077a350c3d382b113f5034602b871705be20dc01685f50d8a158c2fb80b70d6e3e9436086bb01a20f041018b47095a356c62c8757171634c45928b19088e2a94654906f14e9080e1f482a51d3d034602b871705be20dc3628fa501a22a745508aa31946332465e831d0ce6229437e878881a3015c38b82df106e1b1404a8fa50d821aec101844d088e081c1028aaf0f362f744548673114a1ebc3d8885b01a213942478dbf0722051c17287a301f626fc7a6439180ae1c5c16f8837012a1b147d280d702fe3c942cb40d18d8a015c7d2809505be20dc35d86c1040e2f744528447089a12bc53b8df31b7e0344577420385be015c41b80950d8a3e9436086bb09ce13a425784b5093629dc6f98dbf15de03444528b690712072e8e980fb01de0b940b7cd2100de05fa068c0570e2e0b7c41b86c5012a3e944288857072e0e443cf80d70dee1bd437c80d102fe2f744f48673107d034602b86c51f4a025416f871701ae20dc037807b1a421e8c07780d10f5e)) (q (ReplayFast.packedGroup 6 0x25143d687fc8afb0b542be45ed90721e743cd884f0ffa22943ef8b69096e2a942becb411be507f635d86c100d61c1c45a90a90e2e1dec4ce802d0d8a1adc2be884f104a22945b48aa503fa3eb41f3457d8d761b040358707116a3bd485487170ef6267401686c50d6e165c1f381fd175615f442c908b097e24d22bec02d133a01ac3838ef50b2e3ba435d86c1116a42a438b877b0d8a07bc2be45979f5a2a846648b551f9a30722bec6b707ce15f40fe8b69173e2294454894510aa1eb44d441fd829a0e24518919303fa05fa2bec3c1106230743e4912a80d7267401686c50d821adc03587550f122c6c5928b1f194628c45528cc90b2e15f44e98fad09d2139422681ff097e11cc1a481ef107220dc37f83e7029a0a022bec99d005a1d543c48b25154a0b542cb8b1f19922b841c48b1b194630ac03586c50d761adc24f848f126e15f445288a9211631644258855109e07bc37d811315721e7c89182b1168e0f9c09e80b70a42178a2cbc99d005a1d543c48b25154a397c016885d00d62674247849b126e22945b48b67154a32f49088ef514ee111c867457d80d624dc499848f0942267401688a9114a1f2c42c884f0afa07bc9088b1b1856328c2cb879f0226111c1cb459785621fd42c8c1330efd15f64ce8a9d1546328c65e85970f11141e8928b68886f0d141d68bff0649108e12c81f90501104e62c8b4687fb3d644ad812305690f9e056863120e23ec2035c99d005a01ac829810f90620f9a035c99d005a1b0435d806b104a043c54889a90f3e2dac45a921116362c946518aa5072e113422381130f650e5e27484e7096e044a16fc0b7030205f403d816f8286305a087c02d133a215408787551fd1043e016885500d6043c41c816f0fde1f3c3aa899d005a1b14360878916362c9458f8ca307122a9457085e905aa073c5b982df09d211343d942df827a1284247849b026636fc8c982de85ab111c85f41cf82261394274844d096237ca089c48f093637ca087c06b104a20e40b7899d005a1b0435d81cf164a2c7c58c8389146229345528ae1199232a408782d510b21d4c21188a70f9a25a2087c99d005a11447d684e70942123c24d82eb13c637cc20f8397021e044c05e90d0872f004c00e82fc85d71e7c42a933c85ab03a401686c50eaa0b5442a88a70f9e17a409e814d05bf18c41e6921685ab00b43aa86c501d22a443cf8b3d0ffa229c425885d07821dfc62c8b47027a07f47038631015a06720fec1fd00260a0405f810e839f2674829802c821f278c08780b7136d01ae4ce802d0d821aec0e792111dea22d45b882d51736332445488a50f9601aa0e7cb1f0afa33245b588a9114a1f2c4278a9082df267401686c50d821aec41b816f155a2bbc2bb9211163630ac20985b125064c920b7c837133a00b43608b710afa414a05bc06f1c21025642a806b909e26a202bc9e913de328c5b38506805b1b1436086bb00ae3e9404a82df005a20dc38b806b039e2dc421b88b502de22a42c880b713d2328c4a183fd129102de36280571f4a025416f802d106e05bc45288a90f961c5c03581cf086e1aec36088b50b2233945548b59168602dc0e5886d0f36202c3fe839708a2021c458926f148a123c24d82ea82df1aec3608437116a015c04a8b690712464c07d80ef23d605ba2c8cb59172220dc45488a50f9620244368c1d1242072c3d6848f22a510de0e78b4300ae00b438b82df106e1b147d284370dee1bec487878916362c7c6158cc90b6222a445287af0f962c343fe4437839e2dc402b802d0e2e0b7c41b86c51f4a1b0421b857d96362c7c6518cc90a0f250c4a488a907fb0ff46b64437805a1b147d28ff6872f30ac1cb41cf80ae00b438b82df106e02543628fa50d821aec5568aef039e22945af8b67185632f43c486f50dee0e5e2db85b108260e5a0e7c6c10d762bbc556806b00ae00b438b82df012a1b147d281cf1fed104e6158ca30b621ee44a141cf906e2c6c5928b1f1856328c1c48aa5199222a415881cf0afa16dc2d8839781f613e2158c7af0f5a39642d841cf8f962ba43cf8b3f16a61ff4436808720260e5c0bf406b80ae00b438b82df106e1b147d286c10d7601ac0e788530562307456189a915de1d3c5b789f71636328c28889430936230a158c1cf00ae00b438b82df106e1b147d286c10d760ac406e8aef0e9e242c4fb83e796362c7c6518cc912861eb445442b18e2e20dc54e8aa11546328c6648cbd115227dc3d68960839f0b7c02b802d106e1b147d286c117ee22943a78b69154a03765e183db014f123c93a406b8e2e20dc3cd884d12122fdc452874f16be2dc46518943253e1a0a016c09505be01ac05b86c500ae3e9436086bb039e3bd445a8b43056203741f38b69005a1e743cd88270ffa22a2016c6b70d8a015c7d2809505be073c77a82b10d761b0445a80b700d603741f38b69086e104c1ed8aa119ee0f04016850710a626a43d480a7068a16440078d59054e15bc01a8c788b230f04005818723261606169834e814f0f045ff856307da09cc1928d59014e0d1c0c345639d02157e73987a68a0f1b1402b8fa5012a0b7c0e78ef505621aec36088b5016e01ac06e83e716d22eac45288a7106630743e6850709664872283c6c500ae3e940e78ef517220ac405b809500d60b7c35d86c1116a03741f38bab16d2) (ReplayFast.packedGroup 6 0x234402f802d0d821aec70a8c0f095a316421684d308c611943a284431a82006c72a9009079e0c6c381873f02023c3473689e913ce33dc2cc8c2b1aee2a842b78dc709be13ac79a8e7081af01ac6f191b900d623944748de30d8a1adc48280d7124a248c2c940d780d6254a02fc06b0d8a035c1c1805f0c8e22b48198d4080bf035c02f8de3070601ac0f9405f80d61b14468865700d6035c35b890308864b241c18123005a12ec02f85991a82267c3aa8fb680bf1b1435b802d00be048c0358903088612ec2de852d11a24b24778801b200219d22dec6470c62267c42e883b0b790e0e03580d70d8a1adc492892305561a0446892c911f6195c3d388c90a560fb4217843107061faa340c6b700d6035c49286c51246301c091802d11ca378c46687a70cae340428186810c8e3ca2091c06b01ae1b1435b8123124a248c15583e71a8a23ec4728de311d2164e3d3865707da140c6ca43e7986e25d496441238d8a01ac70480d70d6e0f9c61b88c52592378c09143e78d6e01ac06b805f0d8a38241f38c5911921e845de8509250a23ea1f3c6c500d6382406b85eb03e746e4091c05f133e01ac06b86c50d821aec6808c471076127438c810903e643ea02fc06b01ae1adc09183c307ce017c155859312461dd49648a9511f51dd647288f7080d164e8198c371a72316458383ec80bf0fac6418345099e39944818c3700bd0f9e09183c300d6035c01686c50d6e02b41018c0718b224941a2911b069b30dc3b841238d8a01ac70780d70d6e0f9c34080ad180e249409185930ade0d343a4cc07124a1bd6463895282470f340048123054e0c848b28c7922aa1f8c23e8e14869b035c03586b70d8a383c1f38681180e0f3405686990b261bd459c85610f4e0d3439f92908deb14ac32b469980120a9c3f491648d0300b4362911887cf1b14707802d0c6204ac1f384510ceb21744cf875502ba12ec7d38d3122d22a6a1f3c12b0d8a18c4056907481af00b436286b701ae006c31883e7025619d434084bd003600b442c8753132e1b04228818925ae139c38187f515362a842e58dd9195233242ba8e2b12e222942f086f110061a6233ac0d707ce04ac016801b10b21b1431887530cea04f44ad810d0bce14048584675878604ac31881971d8e3f121f3c02d01ae006c42c86c50c621d4c4cb806b0d761adc33a84bf21161bd441a882907ce1cec0948b790b96256c2ba86fd0bc2179c228815925ae1fbc6c546fd8c6202b41e38d4d1916065c27f900105a23e52340c0ad0ae2145c34046f5805a1d4c4cb86c10d762b946ec8ae1154a2c645d384a50f12482c4b7468190b21d4c0ae810d0bd119d625e80d7003600b442c86c50c621d4c035867507ce1cec09485cb0aea057408685e687cf006c4148835005a1d4c4cb86c10d76127427292090e123bd453e8ac707cd19d6845801a8bf3307446c8b228beb0fb45ff926c87b72dfc5b48b5d154a32a42fc83da81af17d425e802d10d61d4c4cb80d70f121c6436286c10d7605742fe8d191c1e139c54d8d7719b2376467789ad1e6a179a2fec753211604342d185e68beb1aec360802d0ea6265c06b87890e0a22d477a87190e0601ac3628e0910b217d41e18127097e422c413883313f63b544d487c90f4e23141548b0d186917e65e184e7192e11b42c345f5894a32dc21a44a597863c8c1ed40d7805a1d4c4cb86c5164a2a9406b8e7e886b21648f440d7963232a458f8cc9164a2a9422184511a3202b442c8435114a0f1c04d883b164101ae362806b094a17d41e78d3b005a01ac00d899d01ae473c5928389154a02dc06e82df02e703ec93840d7894a01ac2fa83cf0d6e1a4406b84431206430c472817281af00b403584a50bea1a440a7899d006600a400d87170d821aec27484e7091e12d453b8dbf15de1d1c06b45f5894a01ac00d8717005a267436286c10d7620e424f85f5020217e42748cf3153a01ec0378c2b1d9216da2fcc49f1072006c35b820722f638022fac64718751296035801b0e2e00b4362899d0d821aec22885f51072127c81584e90ea61d1c54e8a9f15423bd43298e911946291c67b8b9116e241044a6915924fa191c07a8dc5136e129403a82bd1add17d603586c51c1e01ac2fa85f7133a00a4228801b0e2e00b40438033029e387c2738e07091e12d43a3925e8bef31fc5b145f588a201ac00d8717005a26743a980d08be721f461045ef82ba17a22f6d06f192d026e168809b06490ff631883fc8b2f213c96643e787ce30722c3c44d088e37ca1f3c85515362a846ec8cc90b0e07be3e788a680d701ac3838ef50e361c5c3bd899d005a1b1436086bb0d6e07bc24784b109ca2a8466485ed027a05340ae863102520f9c4278597015a0f1c0cb43e7914a20e4412859707cd17b654d8dd91aee29ec5598285050e08c40ec85ed10aa213c2908d530bc517b65508cc91536376445285e7104a354a0fec85d073d07be03587070e361aec85487170ef6267401686c103fa044c2be81ef15362a8442e815d097635dc6ec8cc90bce0a144528805019a354a0fec02d096e076c16a8a9b1aee0a1c14181531a1d07be03587071dea1aec854899d005a07f441c857d1542332445288a903de213c58641ef805a267441c86bb00d642a42be8aa11992229442a88a9153a328c84587071dea2d0c36285ed03de))) (q (q (ReplayFast.packedGroup 6 0x2d1a3bdc3c11b091d261e08f71133a1c5c09e874900da32040b587551c0d1d261e08717064a0c9c1d982a7001e05ac3aa87891636328c4a6883718411bee011899d0e2e112c22683f307e200e441c9205173e2e6c5ce8a61154a332465e8e5f078e1bec3c487550eae18ac65346fb933a397c41c8717114a1e246ad836f09ca212c3aa83292106386a011c44b089a0fcc1fb83f107ea110c37386fb0e92324401c877b1206378c392899b106e1c8c011477b80721dec391810904ba47dc43d477b8dce324411280390dc206fc0f58c91133620dc3bd8b5f1d22328c1ba894d01d21c0c13247c78eca499a3dfc95b1c5d1e9642d83c718951dee452843510b618a495247498df6113422583f707e2110c3a4877b0f491ee611c82648f4b266c41b86e71e721e9425f843f09ca01b46408a9d1542341c8f380bb194633240a280fb128a22944548c17101227c23d2c76d0f471e446e78cba8ef7266c41b83f107ea1c8c07f8d73184e48123a4d01f0e8f266c25f885909ca32dc75a46fb889611341f983f111f21bec437814d0d760ebc4c880650d211bee22588f907e60fc41fa80ff1ae6288467b8a5d0df620e41ba46fb889623e425386da8d8b0a9c00746c1933a1c5c41c810117b60dd235dc83902021a061ba8f4102f9171627787be81bb264406e45bd8a3a15622c9c6c323b9160e00d81010172122c8b644578dce483a219cd65148e1fc43ee83008707041c4d341f392de1f4c4b641efa23a123c24d89ec8247111427340d780822984552837506e613a427283f3002e031c44a406b827a05f40b4405f82fa060403d8fd28067020c928402d805a00cc03588590ea6017c4cf86c50d821aec06b81f3010e01ec03789b7168a194c0918ae11992229445387ab0ffa1f3c3e685e10df61bbc219412381ae017c0f9806f00f634840358033133e048c016875310b21b0435d89b70ca6115c25c84b31b7e0fbc60b8593010e01b41c18aa1163e12943c487050b79035e1c1802d006601ac42c875300be267c36286c10d76050c06b806d010e07bc572838922b605f41e082030b8907be0a180050bce17a42c180c314f605f455989ef0a422d9c0f74383805a00cc03588590ea6048c02f899f0d821aec0a78383097a035c00984e708ae01bc54d865319b226dc33ac0c103f916f609985bc8b8b03a407685bd8782166631c85f48b271c245918e4e88af139c6988a9b0de2337a0f9c05f005a053406bc02d006601ac42c875300be267c0bf8e0713ce27bc6ec8b670bce17a445288a70dde20143e787ab234901ae091805f0066267c035802d0d6e035c0f984568a5b053c7798e1688af4b2447d814d02fe33dc55084e7095a12ec1edc883186e38544928d4483e71adc03580d725921b0435d81f30ca63bd4091805f0066267c016808700f601bc60389b708ca24941ed915b19ee2a8427484e7092e12b453b8e15096a30da1edc143124a267c10384e7154233dc0be80ef08a9081e964820683e7017c019899f00d600b43a381f3010e0f6c6f1865717ce073493243db80be07cc043802d0e8e00cc4cf814d1c0e01ac35b805f006607cc043802d029a05fc4f38dd90e8e1c1437787a11a02179c425885d1206320c231842d110635120f9c02d0e8e01ac0918033133e1adc60383eb124a07cc6f192c9063634c438192008637378c103c4ad097641a20f9c06b0d6e1d2432b412380d61b1435b844302461b748074123840e114402f8033133e00b436286c10d761d4c42c812317562e9c5d4838915c2332465e80b7030205fc45288a70f1202f43d585af03e61ff459f8b3d14f62a9c37785210bc107ce3ce87cf0bc21bbc6a94123805a00cc42c8753040e017c4cf86c50d821aec0918df112d212cc2c38ab90ca61bc437d87891c0e3fa458f814915c217843e78520824700b40198859088e11444cf86c50d76048c45288a70f561f343fe88e3143e2cf2091c123005a00cc42c8753088e267c35d8b5d16ce376465e87890dde1bc42f0896f0fb212cc47185871701048e016803310b21d4c223844d133e1b0435d8ef50ca63fe453b87cd09660f6c453410b897a37c2019c05f00d600b435b8123132e1d4c0858e65120623540198451031221ac25e814f19ba25c4776817c8313344c2e240338246265c00d805f005a062425e838309ce0404019418980d61adc0858e651a2622bc63f831b0791042e0f98443005a048c3a989970036017c035818908ae0e0c080810a88af0f2445790331a250e0e25e8a6f1ced042e4cb9033079e22bc4ab8d130e06042a0c4c1f3088600b40918753132e01ac02f8087063634e4819846312ae10bc21687030312381c63f8d131ea507ce221802d02461d4c4cb806b120e0e0c0f983e91192117418d8c7f1db50c6e02f80870246265c00d8101063612e46e641f3805a048c4cb87530886241c1c181f300d61adc23183c9115e212c68988c52592256446a8703086733a44b44383897a22ac71541f38886048c4cb806b00be1adc20a845708664b2418d81f31a2612f401984e68637017c043802d02461d4c4cb801b020238148a787050916125c92f41f3915e048c4cb805f18fe00cc7d3412380d61b1435b80d72592234448188fb1a82232409189251246195c1f687a70a5610bc8a8412380d61adc36280d711f623249648d411206) (ReplayFast.packedGroup 6 0x1e322f6c99b0ff212fc3ab8b3f088a044c2f68fe71e9e3fa259fc99b09ce34c455089411b6517b642688530936266c3fc811317021e7c4188b55193e2d7435c86bf195217b227bc85b09ed2cf624d848f1336023422887f9005a0e543c6894111522da45b08a13149a35946968304872b00b43fc8b1f072a4bc2026ceef1ef9012e000808b00361fe468384e50096013454f8a471aca0c042ac855b0f7a19746fa4b2190a636fc51f8a97059a1edc1804103982e3bbc0818374818f2c1c2f380bd818e02f41b94b078186033c1b94ab98d1a25c2557ca471aca35e418080250ab12aa68d391371cdd2a9e28d89a893f3318c479c92509a1234e07c8fd2837b27e40de48bd93de2d9c5aa48ab964a2c7c1c48ac102fe0604706855d027e434a40dc90d1b7d1ca615d8f188363266441c88ab0e0e339a0d7c72f0e5206c42078731003606bc0179145128e1b6446a88fa881f103c3e188d2835f23cc39882490e5e12842e886870e061254719825b035e09722b6c99b103506c60d886350e621cbc25085d10e06006c4cd8aa70ada1dac6dc883920f23eb45508cc9191a43fa280cfc50a02256c0cb456d803600bc25086871b7221644cd84bf0eca21ec54d8ca912de242c4868a9d19461a0c6bb8c09128e20e43ef8e51129a448c3f787f50ada26a433688bd1b7e09742148103050e05644db4aa78362262e31a82b4928f266c43d84bf0eca21645d08a9a836306c4479ca2119ee302454e873104921ca4397801b191221ec256817d094e01ac967861b131506c639882490e5e12842e886870e06006c24a825b04ba38cc4cd81af835e22d457781b104e247ac00a8e36836305f46868cf7096e2a8495c8a76835f1cc439787030492096c4798ca30036266c719825d092a174434381b1034a19b40d7894d128e20945538537124205145c683e5096e3432553c72f00361c0c398824904b623cc651899b04ba19b44a68825034a1b9c11487290ba221ec8b68aa11e6e33dc66481810c36006c0368aa7221a27c4453806b230d2a9e30d852500c615ac4a5c4ff110923ce00d824913d22a74644827102f921c678d894a8e83096c12e8e3320a9172602c86e90c3217242c5858d1f75172637486190b9213f4280887111e614942dd82670e821742479c619005e06b44794a97909a214c4d446118f4e0b4c3084a958ff20b4c3f54611a37e1e9a2b2c6190aca184253ac76f189929be4728de30a75287e22f83e9203a419a4fec461203d27b618683b893c720cc3f98ce693b700b40848719093a1e1458d8b251812284c72884911efd27063b78657203a231c4e0897711f527063b786f50cad26fe6638a8712cb24943d9ca2705551bde274825d07ea3ac2201c59b003504d638d84e9154632f43c687890d1200b45508cc9153a328c604827504b2096c33080f701fe006c4e981350dee251c20187b2826b29f46ee8135171a0f844a3896512411ece38d84e9154632f43c687890d1200b454e8ca31812096412d866101ee06ec6ee89fd0dee2dcc3d949ad8c3a29fc59449a7906620ec151498387fe00846bf49759e6219ac68d4961897624d64cf8d368ecf0a1413f81dd0ecd1e4e8288f571be51a966388fe08ce31db401786290f2a1e4c3388c710d461a944918c0e8ce319c43a1802e892b1254499c22b04b5243e5aa84490f3e214499e48ef896a111427048eb888623347eb91b91c0123666388e84919b24948334395963e2b045928aa5149a284c3fc899f08a22fbc04682111f5a0c141fd8467072a34b2458c6b7133e1e2c58f8ac1164a2a945268a130ff2217480e845117de02341088fad060a0fec2338d2c915720e477588a919ce327c0768b6916c21c4c1c48d651c1a156c92b8f0a80b70f041548327063e222402d8b50912b09fc14181590ec2314a445cc091d2209541ba81a10541221e25087231336322441b8c9491071d842f3483f90723cb4840877a8277006c08088390e2e127c011899d0df23d0c41f817d0302010409d878d11061b044a6801705ea2e6c0478ad50a9e16e2441c6b70886406a41fc99d093e20e44f48cf71d22328c5508b1f1e5e25344a484e50f1a1e2432f86f7082e1a244ee413b96362c947488aa502760dca3e4cd1f064d1be6016871700462674223878d164a0e24552877b14ee36fc8e980fb02e60b940378cfc856f0adc0168717088606b40a5899d08a233f40368748856f12ec15b42e98df2194a15bc443035a1c5c4ce82e9164a1e3435b87e90f120adc3bd8aa119ee1d54422808b00910ade22181ad0e2e26741748b250f1a1adc3f484450f12008c3e48cf715421394344899d0eaa3fdc15b47e9879e430c3a48903063e025c8aa42e9835a2674011844307122a943bd87c9082a11141e790c30e920c7c036809705d2435c0bf47c99b7e345493782e517c11dee2478d4a8e930f3c91e46fba3c205cc1d7c17d0302050488642b78226194c35f804880470fc41fb83f3089a008c38b899d0df61b0415b8e5f153a328c4a68837075d0ade1f883f707e6008c37d86c1133a11341d787490886113422583f107ee0fcc01186fb0d821f8c3e482b702d51d26221844d08960fc41fb83f300461bec36087490f921dea3f1c3c11ee2431a3e9d0c5001d1f261f883f707e6008c37d86c1133a1c5c22583ef106e48146ad8b9b1d96)) (q (ReplayFast.packedGroup 6 0x22341e0845d17fe104c1a2816d02d61b1463c4849805a022400d899b097e1d5c8438e571a5e123c45585870fe61fb44244bcb88c22e861e08f7105b92e760b682dc96f31adc1104b758e3621ec65f8b8a96c7007495d4969990205ac606496385a60ee2401c02d133e1d4c42c804b20fa4bec3f987ed164a2c7c58c8aa515c232a45e18a9317021e7c401880512d2258c2f04b59933e3a6c65f907c968701141d04b3f80ee3e1a286c03d0a1a1e9a201c5190aa903ae00d80eb1542100a59ec3af0fe63f544fc92cc875f229c454883113f103ae67b8cc901d64b9c4f888251fa103ae8f080eb075d2cde54b8dbe882f105c45288a906e60dd4406846f07e64c4207ec45d00b6158a062c71b133e2cc407e883900e603142a98bf916362c7c595cc091946332412e86f7842a2caa062c83901fa2cc438d899f185e22a45af8b6918120e24552825b02fa031437b4b2b966e2532424c8490f3d17b625e885b0bd92c863f987ed104a2abe2c3879e9527139427484b30b0d2a0604483f109ae111c6c48469100e4c421b5ccf7199206041b588a893f3214442b879e931f00b426b899f10b21d4c025907d25f61fb458f8b19199232a48c284aa828f42a43c640f7947e36240a382e5059603dc1cd8d87030112ae22383f11a4e263454991a10955263622383f10b0e349c3cf8a93106a12aa45ed10d13e122c634b820a909320944c7884d1b75121642d84bd262e340c5b441e9829a213c42a817f117a1e7a025c75310b23f9a00ec01b003a012c4ca899f26190386595884880970074017801b0ff2012c0f484bb10ba2a0496b8b6908a228c455280e11162139444790350eaa04a48778cee83d3012c00e81e916d22a9424288b1256212fc466cd010f42170a458c635242512160f48b67197a012c00e802f00363bec3aa8a7f0f421e2c61b8c590d6e00b44b2877083d3012c00e802f00361fe4453884b10b234043d085c318b243d43b8404b803a006c3fc804b03d212ec5b48aa52562437401c404b80960074017801b0ff212149868801897e21642f6d2eb09c912163fc84850eaa00e441c88a9193e2da45b386b9154a32f427484e502463fdc22584b11935012e00e802f00361fe424f803908a22cf464e930c803b006c3fc808b003a012c4ca899f17ce34043d085c3108a052c4f58cf713de291c5508b670bda228c3db84bb09be199c4008453933e114c7b64801a09a23aa3dbc4d909ba0c1c18283f91b121edc40384691ec917b600d801d009626544cf8d010f42170c397885d0c3a4b922e1cc5913f1012e04585c30bda2da4025814b0976341a2f6c5c3003a0e245528d8d09ca053425684bf1359012e2e1801d0116006c3fc88a7009634043d08c59135a05340bf8d0719ee12dc2588aa1163e13a45fe84431be617b433388cd18c517b64258755116223346d892651c29012e00d87f9114e22a4400808b097e479c4298d0708aa012c09f91d72109170e00e808b00361fe42f68b69114e22a442582c1030233dc55085c310b614b425d8ba309ce192680e88ea8b87006c045801d0ff217b45b488a90582060467b8aa1114e170c397895912ae231c47984bf10b2139c30d8f370cce1e3a2f6c389154a06040918455092e122c7e78dbe8b870074045801b0ff2229c454884b058206044f389eb19ee35dc6548a4715422c7c09185c30f4231644d685ed0eaa123424c8df31b6117b600e90f88b87048c04587f9097e1d5c72b8b8b09ce00b435c86bf08960e2c1428145164247ec2368b7f192d0e2e23586f313b9048e25b812285830dac22a401d8116006c3fc899b0582007412484a103023ab47758e3719e627bc41c8825106212c42258b67155e36fc6f985ec803b006c04582c1131a266c3fc838b0b86453c7d68a9f1542291c67b8cc9136a3634454801d027e051441c8dd68b87006c04582c1131a170c398838b13361fe4247849b022636fc5a1864916d20e245268d8d030226d400e91ea8c93006c4548b55104a0bac54b861b0c9126364cd8845029612ec4f78d0716ce044c487438b8b861b9c4c68b69071236340a6838a931b2d642e1801b0582266c04587f911522d5459f882509623f040a682eb02fe26346f94b598b861cc4373801b0582266c3fc849f091e126c08981331b7e1cf45a181c30bda2da41c48d8d029a3ae22f6c01b11522d544128a9705d648aa2e1c01b13361fe42f685c316b2229a2e1c2c113362da45b38389154a32f46c68bfd09ca09f4258878b0b861e225acc01b0582266c04587f911522d5441c8825167e12c4557844b17fa33cc54f8aa1148e33dc183889d1b1a00745a9cfd318392abe04587f91b7e37cc51b89a90fae1f5455789eb163a36347fb827d26721ae47c64b3f80361fe44cd88a9104a20e45aa82c10116341c2728e37027e051454f8dd7148e007400f830108662c4a2f6c2c11336022c247849b0bda044c6df8b43167e05348754b43947e022c3fc88a7204a2da45b08389149a2d0c6c642c19336022c3fc84b7088a139c6e68a9f1542291c67b8cc9060e0c146c688a916aa227400e82c1027e458a59fc49b091e127c4cd808b0ff2044c6df8a7716b628fc51b8b3f16d22d841c48a4d1b1a06045a1c14523d6007400f830108660b3259fc08b0ff222a45aa8825128221b43eb87d5155e2c747fb90930c5e) (ReplayFast.packedGroup 6 0xe9c1608fc886a312fc0a6880106a2341c3f987ed10520b6c60e4097803a118410980c507fe053400d876518b612fc8de836b0dce3db495f84ab012e3204741826501aa2562255c14d044608940eb81bf1c8207ac5168bc11ce90ffe062801b072226540628391097e084c00d83ff0112144c5b491a109560d448f38d07106a03e4291cfd30881144e1c48aa502fe060446984a48957122c24e8089097e006c8d085111152229c160885309563732288c48b092e02243f987ed1faa27c43cf8dbf0b0e0b546e68aa101f233dc286cfd302fd0e4653f87a107210ffe109801b097e0ffc191c4e506a22a8441a882919920c8c220cc1d13e248da1ffc213093a0dac1d2c61b1ee90dae109848b092e127425f80c500361d5c1d2836b16d22d745b38389154a32a465e8fcf09ce395c5c58b0f1b7e107435f91f30e4d0dae1d28213018a006c00e91a106d627bc0bf8181027e051416080f91ed622a21b5d1a10eae122c24b84bf17522a8c2738d15083a106c4b8896d06d622a47ea8b8f123e1bc437f8daa86d71d5c41a8897152e0dac5c78a2d163e247c14186f317150e963ab82130916125c25f801b003a01fc1d28b6916ba2d9c5188aa5195232f42738e571716345420e841b0d721afc4b682870de247ac45a43a580fe01cc3ab82130916125c00d801d23420e9445487f313e2154c60b8e5701da32f41a943a58036084c8d0807f0eae122c24b80c5003a0b0441a835313de32f40be8e571fa6154c91b8c1c86a712fc5d48aa309ce345420e841b12e2214c60e8fd319fe05f2109c0c5003a006c07e8213132a267c1ff4213803a031407e84550036084c1d28353077e0e9c1ffc5c31a010e9e0a6817d19ee2a844f38ca91bb235dc1d3916c877f00b485b43a7897e1d9442c8e410f06139c4b789710a360fc42368d7086a700742308352874b0074893435387823dc2109c01d01fa084c04483a506a6449a1c8c61d07210e96062801d00b629fc25f823e86a705b400e82d1078207841dc897f1a860d1402e87a707da23b43f541b1812e25fa062c01b133606c424f883906a60224062814d1a0e05fc25b84b119ee27bc5508b6709d2165c454844d26210316062801b133606c424f883906a248aa1a9c01b133606c424f883906a200744fe4351897e13945508cc9234222a44f8832385b6479c4698d0685b701fc8868fd301da34320d8c01b13362d8c04481b1029a05fc67b89ef15422d9c16a859705b622a43f987ed039f073c3cf43118afa0c2625884e485b7006c5b18089036209f44cd814d02fe27bc5b3859719ee2a8416a801d10620b6c27284e9096211342be8dbf0f3e3f547b942db8782128429c8ec3224e04cc2c8834505a24be462c89bd0be909f60a6817f13ce32a44cd84bf0eca21647e48d07126e25ba0d8c0c50c36451400d8b63097e031430d80891336007411f81b100b6078413e8d071c6e04fc0a280e90492375c0d780110b9e144c33f82af8db2241213ec3c104f9007e25f8089133622a47758b6916ba2d841c48aa5195235940bf82d501ba13940a28fd3156e126c00f855d0ab21af4361852320de214c3ec896a84fb128489385911ffe0f0429c91271a860d141d4805d1c6108fe1e0844317fe37341a28f5484270074230805b03c20f044b481b1803a25fc89340c58036266c00e8849093e20e428880c5011200b47bb81b10fe6084c13e880d06a603e415783e1089a0b6c2748211153a0ffc11f42af855e12dc2588d271b7e28cc7e782a1047e27a213ed2fb114a2da41c48aa502fe09f427242db941a32bc7488a9f06de0b5424384e8855b33544e942138fda1fcc7ea8fdd25f622943a5875116ce22d465e80e78e261e32062c01b1092144441c899b003a2f6c45488a50fe603142cb92291faa039c2a9910d01da42da073c755029a3ddc7c78e06818b006c4248839133600742888bdb11521fb43f988a508c2127c062888d1fba1ffc406835301d203e4073806d190205ac156831104260fbc15784b7096234546df84e9196a3f3a109cc59077e0b6c1a883ed11d2084c22042ad82d6223450f82ac855f13946838a9d1fa63a4451c9302855b316470d83bd06a23702073c8490036266c24f8839003a14445ed88a9114a1fcc3f68fdd101a0d4c07680f901d21ffc23080c5055a0abc073816b074e003c191828b00760dbc52e8bd717361c0c4e940e7803a287c073423f9d220dba073c2ad111a118462c80e7047e003a157c83913362294404880d093e00fc1688c1706462dc4145836f1d22297454e8b9b09d2274c4a2871307ee230a11fc461037e08fc1df832305b60abc13087a70e6e14c4308423f85a60c2428640e798b22234005858d01ce0efc1918351047e3b8c3e283ed11d217346a386a712010d4e1b98a5f1d2227bc65e8a9d030205f42728553047309f43c540e784e60e941f6823901cd0ab644684611ee20c9419382d30f4e0ab48b5816b08c20c941698f7118b217d470d835106a645ac3d34bdb9072127c5af8b6916ce3a446518aa5197a13a42728ff7096e12c468a83f307ee0dbc1ba89450ace03b45cec8112091144641c849f133612fc84384e50d721afc54e8aa11946332428891a10c1e22a2424c01b16c600b4424824917f233e472948498036266c5b18089005a3ddc00e8849111a16445ce84129157)))) (q (q (q (ReplayFast.packedGroup 6 0x13945fe90bc858320944188755133e2504247849b0f122c9458f8aa51992048c6f982ea823f053400d899f003a12fc42c908b021a2dec3c1880515161bbc0529087216e250416040a58d16196c92d40158036267c00e8619023e0294124849d06c222341c8871b10722cc400a806d0b5a04743da80710e8a1d44309853713d201aa08ec01d0c321ba408e4361814a047c24e8249003a1864374801b133e12fc8f384e500da2a8466484c5023b118475982231dce14942948938814b007430c86e9014a2fb44428fbb09fe04741d240a5803a02948018e82814b007437485bb003a18640528b348567007430c8d110b763aca08fc01d0c321ba4159839106c212ac5f6811f1f750ace265801d00362dd444689fd0f6a455c15944cb826612ac1b5c88d06d60e42255c01d16960d8206fc01d0c5a3ccc27e86e30ae20f0404d832716a2037c20785d10d5e24021edcb25163e0e24664915907b5120e42c875325f5109641c802d22b602dc23d8d21182e26dc2128b8f09061c1c854874d25f6327c3c5884f24522c6c49087b11d22364a241cce70f1a2c6c58f8ca31992253445287ad245111ee03d80f9030110961ff8c17136e42a43a692fb193e1e2c9148b1b0f5a328c4a243ff984a1e3200ac015002e44fc12e43dba3ae165c17543af803a1b8c30c86130c2a162c2d6858d0a4a149c294850b0ba2195c3d3800f11961a121d2c01d0c322afa1b5c01d0c3204cc898805917d21cda1b0c01d22ae17221a8c16503350cfe60b922883a3179c31e880e81ab1b0c2a38aef0bca204c4f840bf845609fc0fb8254812f02fc6eb401d812e0cfc00e930c80b74bd4816401d803a006c02d888f012e074419f8d010e7604a413280d51a46255a19fc09703a200bc00d805b06a217620e8c097005e006c00e885d00b6266c8a5401d867e084c04b833f0036016c017801d132a12fc42c876506a21cbc0e8849d09ca3d6c54d43518eca12fc4ca815f100600b424e898f1a5d0cfe04b805b10720cfc1a8930c80ab076403b851d00a90d66115892086a3016c41c849f0036266c04b802f0eaa0d44725802d06461fcc3f692fb164a213c55283110f3d0d4604b802f0eaa016c41c849f003600741ac812906a10d664cd907f0e362c6c5928ca3154a253427284e907ee2a121a8c01d08c2025c94e87be867f025c017801d00362164845856d03a304a44c540fd8fe63f5419f8dbf0456243423d92a880b7025c095801d079a00bc00d805b01fa266c4ca899f1a0218d439785cf201a411c04f819681fb025c02d84bb01fa00bc0ae8039025600741e6801b070a3b0c19481fd14d632f419186350e5e46c42e740fd812e00bc00d805b10ba12ec0ae8039025600741e680fd09ca2a6c5508cd9199207f44528329264d03f604b802f0036217425d84a1091e03f43aa802d140234bc59092fa81fb00bc31a873104ca06740cc80db1e79016e04b812b003a0f3407e863917fe0fb402d827320620a9c1e6863917fe074464c8ebe86471d54016878a85b712fc19140c59fa605f204bc01b012e071c00e80c513361e844cf8b090e5e255a073c8b51b7e069426540c5812e12ec0a5801b018a039c77c84e51a0e03e40768a9b154201cc16d89b719b2332480389f11152229c41a89f881cf006c04b80c501ce12ec0a591bd09160d44044817f13ce33dc4f78cd915422d9c80384e70a2222a4453885713190d4600d8097038e031407387a114fe12ec0a591bd07b20074230835110ba0d8478689e719b23a1c1ac4361803621740a582c106c2271445243518f4229fc5f3861d203a03ae93289ba81cf12ec0a5849f09ca341c54d8aa105b6336466492e7200e27c2062c0970976052c00d801d01ce217406284551df23c344f38cf713de33645508b6703fa0e842738e17114a11a420c83f115023452062c0e7012e12ec0a5801b018a03ac77c84e51a0e2a6c039807f19b219d46eb40c5812e006c073885d0976052c06280890a5a05fc67b89ef15422d9c2738a811149031624d848f012e006c073885d0976052c00e80c502fe279c67b8cd915420e8427384191a29031600e8461094204cc03680c50dce1cc439e86e104ca06fc0f540e7812e12ec00d81c7003a039c5f38a7f0f42115430e89ad209a3f8c7868cf71542139c2218351137640746848f0086a3378c4bc826712ad039e04b84bb0296006c07380891a0e05fc247849b19ee27bc5508b6709ce0b542c38b3d1b7d039e04b84bb0296006c00e80e701d63be42728d07074a2a6c039807f1aee33646eb80c1017e0e7c1cc8dc704fe215c3a884252199039e04b84bb02960074250848f09360e94062817f13ce33dc6bb8cd915422c7c7d38ff71a2a106420d8399050e09fc3a88d3f0d7e039a062c49b091e128404b801b06a22c945b48ff7018a22a445287f30aa6402c3c590890f190d4603f8073012e12ec0a5801d07122724552817d1f4e375c68a841901820e62062c941003603147868cf7163e3fdc3c690930d7e154c57792e6818b250403f8073094212ec0a5801b1bae030405f86df0e961d4406288970aa60e7c66d878c818b12ec0a583af25ce044c57786bf0f1a258459284192285025e00e801b018a025c4ca84831199025e062809704272f9c53f8d010f42316432b8de307b5025e1ff8213018a006c1a880970112) (ReplayFast.packedGroup 6 0xa346b8409d803a030a031c01d002a1b8c31680ad05d500de01e801b002a0274031801b132a12fc9588a9b1bb20f0c095801d006e3b147e24063803a0ff201ec01b132a12fc00e80150c5a00f4031814d237a3e7206fc49f10723892031c01d002a1b8c31680630e5e1da2031c03d0036265425f849f1072139454e8aa11d22328c67b806301be03a41ba9181051a0a3c0768e8302c21fbc17c81771fa62dc460e89090d06251439088c282c320e425f8995093e139454e8e9106ea0a3c8c08aa1199233dc54d8d7718121f7c30488530f3e30747e9817700e226dc1148e510c061c3a076c01d002a18b4294816d0aca467444240df8036265400e80150c5a06bc02c4063803612fc4ca803d093e13945508cf7153632a46bb8a9d19463a446048839003a0054371862d01da092482f837506e6037c0b087df0f62018c6ac8c93017616341cb878f0a7e17421cbc7451e6e25bc4b886591212243462f839194a20d0a031c01d002a18b4799894b00c5058600a80ed0492007400d884b109a214c031806d1a223564649817701760ebc0a2874502c229441a183e104560a0c12a81a1135d05864d5829b1349018e00e806281bf007400a862d035e037a076c01d0c5a1b8c13487311d06037e00e8b64807b006c4ca84bf002a00f40a6876510b2037c397845502fa3d6c4f340df8036265401e8859097e007400a862d01be09f4036808701da1e0c28b8eb281db2b946ec8aa516ba404c99e403d803a005401e40df802a007400d803d01be01b413e40df802a007401e801b132a12fc371862d01be15c4221851709ce37a43c1403d964e1b4201bc01d0c6200bc00d8197027a05847a485011555005600d801d133e00540178631006e00f424e80ed06462c945528fad17f60f1c15a844301364002076c01b007a00dc00a802f133e0074374815f07220e5c53f87a101d90e5e3aa907f0a5e2c7c4278cc90da90e4600e80ab0dd218c4175d0710df900f600e80150c6204ac1e1906c806f0054017801b133e084c1918b25163e2a94664803705aa00f47d691d71f9a125c2458dbf012a45844d4403d8252007431882b4806f0054109803708a20f0c00d802f133e0c8c5928aa5005a04a400e86312562047c256803d0e7629fc3d08c370b962e0c5ec8820807b2c7c6648b25154a00bc00d859716aa0e5c1754037878604a400e8631015a3ec42c885f502c2256c1a28501054e00dc01e42138252007431886e90156030e8388194802b006c4cf8015005a084c12490b706d60e4408f844308a211ec061436b805a267c38d84a1229a2fe2109c0150036267c1b58323164a0e24255847b0426267c24f84248957005400d899f005a0dac7bb808700da0efc07483c10b2216621dbc30b076d0dae00a802d0036267c1b5847b0722127c2558fad08a2021c54f8aa1154632bc67b8cbd041e2c540bf447b805a12fc3ab90871cae047c24b848b164a111c6df8a770712491c8c9847b213512ae1b58015005a006c4cf801d093e20e4843888d09561d1459d85250e6e13cc2e344ab803600540169087133e00743c592fb193e2c943e58aa506222d145ad87fd0f3621b21b5c015005a006c4cf84ab08a2047c1b544ab82660054016801b133e030c239c4431156047e25f87571a5d030e1e0801d0136449a00ac01b133e007400a8755023e030c12484a7216e33dc58f907f0f122f9c384871524b60f6e34386568187005408f80c3042503b661b896518b21dc2061c4ab002a05343aa801b133e007424f883901da0f6c0618ff70f161e241fbc8a5014a49245ae40ed8956005408f814d0eaa006c4cf801d17b6165c239870701da2a6c5508aa31aee376467b8cbd22b605f40bf878b01f2023c05280430bc60a1c14092550962441a076c01b002a1d5425584730e0e267c08f8bdb0b2e20e424f814d17f6139425b84b11a2a0fdc1f9868101da132c2628adc8997006c255849f17f6267c27284b7096234541f983f7002a1d542398707023e2f6c2cb814d003a03e407684c513d228a458d817f0f16023c05280430bc60a048839254898b20e47488ca306de41dc4a244739072127c4cf878916362c946518aa5129225345fd84e508e60fdc25b8d148957005408f801d0dd22f2c088873b058325944ab4111829a1d5400d899f003a0b0408880c3114a4bec5ae8b671bb232f42f48ff703d302943c440c3829a1d5400d899f003a07a454d8aa11546376467b8cc9197a05f40bf8b551fee1e2c3c4801300e248a40528c170186178a0f4c01b109e00744cf8755029a132c16084e517fa0d842588df3012a29dc0f4912316aa01f403884aa8223007400d899f0eaa0534265848f0936044c6df84c5267a27845b48b5d071237640be817f1d6e004c0618110899712dc22281231a5e34c454d87070e2635dc92d81e5050d131600d884f0936123c160814d0eaa267c00e811314ee07a4891807d00e222a4255cc9f182e2da45ae8b670712376465e817d1fee1e2406183a4858305343aa801b133e20c441282c1095613144d48c1d06c22b2c54d8aa11546376467b8cbd1d6e05f47fb9254898b006c00e8fcd0fde2d747f48fe71bb21c1c05285e88957006c1608825106205343aa899f003a48a404a8acb06c22a6c5508aa31bb233dc65e817d1fee1e2c3c49255074b02942f143618246)) (q (ReplayFast.packedGroup 6 0x14462d880128a1f16cc009450b8b6a004a280c5b9002513fe391801289fb2f5400944f38b6e004a265cc51002513165e980128957145400944558b2a004a214c8370025109639f801282f71d6437f896e829305240bd43fd802605ec4f389eb1bb2359477285e2875f004c54e8a9b1856272c6ec91c1066a423c2f243a38a321d7c6d3439d89ca13a412e84b5095e0fd468a4397829e07f2109c013133e078450887050e22022458f802d0f160e5c4f58d650b5e16ac05482130aae082c34d88b4872f004c01681cb030222d405488b086f30224016821083c3004c67b8cc903c21bec18e8833201627c4453436580260f3c6c288af0c86331a1a8c0130b7215742ab882f10821f3c81042e18026122c24b82e11a4e29dc4f58cf713e632bc6b28aa1163e139c68a8089005a1e343c587050e222bbc34986970aae3cc410542e58026122c24b82e114e236fc8bf89e7147a0b9466c8c1a866f10041ba42c1802636fc51b837506e60cbc160855d006613bc15042c180261ec4243902109e21f3c2ab40ff879e2f7c72a40f7802603fc72989ef16ce27ac6b28caf13d230ac24c848d061213740448b231b7e37cc16087ed11363f5407b88130b6a16dc2a691b28613004c0448dcd088e161c1338dbf1066209c4fc8fd51d590c0e223844d0b0e36fc3cf8a530a36415c2f242eb888e11342c38a770583004c45189f919a613bc386871f212e1572159c01313ce37644f48c2b0f3e15e499185b50b6e179434991f084cf084c98741e183c2004a109c013039627bc5b388a9063a3f520f4c01309ca2a840f0ccf719921bec454831d13e104a6009808901fe04a465989a1175a2ecc53881a304aa097410886f3212d077e1cf83a1066e4b4a0d7c01309de13b45964177802622bc43f86431f7905b63738bbc82c31b644c44147802620ec0808e37082e13a2099cb07068504ae009899b093e20e40808089023a04a471b89e913de3a445b3841682530224679411d80260224790411182f2004c4f489eb185632bc5e781df1dfd0436287801281f33f141a840ed83460952075c22b04523aa2070ce33184e417a060c48d093229c202ccded0bcd014e6c0823680970b44169853c808f39dc7098e16805f044c1848df2803b2ad44d48521100e011c029817f1b0e0e7200dc3c10b1d00560d6816c8027004c00a804b2619005600a801b002600bc42e801d133e0164016815d09761d541918a0125f62c9458f87ab146227245708f9b14860e7c1d085e903b2440c3e88d8a80b3006c4cf8015002600bc42e801d0072016424e815d09761d54816805b01322a7454d8aa306ca30246ec8cbd217217a40f4878a80b3004c00e80ab0dd200e400d899f002a00bc42e86310252065487b813d07ae118464584bb0eaa3a22009c04b002a007400d8059002643fc04bc4bb133e1d5401683231eee34bc59281fb1462290a009c059002a006c025801d0dd2004c2538cf71542166c5f380970c5a1cbc80b4097897621740a784a713ce33641d089ef16ce33dc550899f1f4e385c1788df88027025c009873b0096007437482c0812f00747c940138036005425d899b00b2217406f814f0eaa04440708ef91a0e026400980c1012d03864cd84bb091e126c0618fa71a622a844a0845a8187345420c841b227102661bc84e4812f006c4cf801d09ca341c54d808f19b22d0a02cc04b002a007400d84bb02960c0c4cf8059237a025c5d180990c3a41349328c0f0e7622ca04cc02d133e052c25d849f1072397c77c8d071e862a6c55180f900de35dc65e89b71f36051a04bc015029612ec18180590036267c8de804b003a1ba404b8be714fe1e8430e80ea812f0c0c02c801b133e00540a584bb093e20e472f8ef91a0e3d0c55080e901f2332404c890f00e226da02cc015029612ec00d899f00b21c0c061802d126a1e3467e8447089a2c9403d806f03f60e24518827f1e1a2cbc04b40c3803a1ba402c804b01862f9c53f8d010f42099c30e91a911ee26ea061c0590036267c00e8619002a012c061809d0e6e2fa42928fb909fe07843b78fb4813b092404e4099803a344408e82b280b3006c4cf80150096007404c8ba300b2030c59c4099803a186402c809916a1016600e80588187006c4cf80e9026602762508ef8809f02b4635404b81861c0c00a801b10b612f404e802f02ba1d9402585d10e621cbc34384a1128e21ec54e8a9b1812328c6bb8cd90d06290c83291a703fa0e84214804f0fb6238c5bb8b7f149e001c503834120f6079a025c09d005e1d9400a815d0036265425e80c30e06216c845818f1a62043419180ed0bd2179c7f4804b088e2c943e788050f562724552879f01c21dec1d140ed805a4522061c0c3013a47ba061c01b003a0274318802f002a216c0ae818f009604340958adb0f8d012e25e899310b600b4241804b20fa313c06f8b5910522c9424e848b06c626344e487d1073502760d6801480c71c6c2509208806f06840134015802a00743168037228900f66ec85e2806f007400a862d006e1cbc5f94037807a00dc0948062806f00f401b8839003600bc42c856c80c700f401b80631072127c00d802f10b21d944ca84bf003a0054371862d04264ac43ef8a9d15361fbc7488d77195225bc4b88909121a242c58691231b02295c04e8fc5017608dc1a1828306de) (ReplayFast.packedGroup 6 0x138a02bc993085213fc04e84a100ae1c245b48b9f114a22a45aa89d30f9626a47ee8361196a129a384c389154a1b5e7f7836080af015c4c989fc86d70b7c3e5894085bf202c441900480af264c21484ff05be021c77581810fde1fd44f489ef071230246158b67092a13cc28088a510162a444d48b6b171e2e8c7ee857712722484334805685bf10a427f898906d6053416f84a710aa1c244c5882713d10dae4c9836b0dad262621484ff0fca22942758b6907120604253806d06d626224a0c98b177e14043d68940934f230c4a14993885213fc250887b131f2a745958aa0931b0e247c8498b8f5e2efa4c4c6211e65220e5cd8ad509e5148633f840e8757003c1688186832305ac0c8401582d60054007423d87820eaa0e4c76d0c420f0444686130c2a104c292852907d20a9465d823d18f209841a381c9001d0b7e3ce884f029a14e42798ad9159e0e245128dd9234605e43938969110601ec2908ab3000e29ec137c22904dd02de42c870b16d20e2455280dd016e05cc16f497b8aee14424b4c84f0a7217924a5c48f1299251e29b9052928338b44a6493988522da45cf88a5128621644904937885214dc67341498e260b0c2d6407180e20522487c9091216162213cc537039a0b7c100827904b904be097850089eb20e4748839106ea184439087bd09e90e4641c8e91185618441b9850b07ca2c1c29c8390835709a41e781aa8cab195425548f7829a1d9425f8d771bb2390414285e303b615dc2b28cce91a705cc53b477f879e39143bf82d11da120fe3168dbe8dff1bfc2798565046d159e41c84ff18123a446518e331ca212541b986af173a159a3a6c249107e20e42508e77029e27a435d8d0d181230ac25a874c919b311461e48cb8dca3e148ae413b893e040409d84e9154233dc78648b18d3212aa365c6cb2029225e622873312ae1b8c3c7897b1159223e2bc858f2149221e3118fbc859b29041664879805a083a439c36d0a4e0d0a436c5790aee1c5a021c14b04fe3c3442290cb008603bc04748418f161e343a58840907720ec3c5474f9a5e1d3c49a48498af234f2420c58f15dd20ee3c6874f8b1e1d3a41bc4971be520d63c68c2d09e520ce1e08885075a0c92418c48b24321392417c80b101a13cc1b985790b1e125c4ee482b914a20a629685151839209e6158500856706047758ead13d627bc2968515148e2d9c44e8fdc803b092473b89e71bb2053c24c848d1b7e37cc4d482b30a721bcc2f286930039209612d8e510e1e3bbc075836c904314e436a48138a260a4491488a2900f13ac28040d18eae03422afcbdf22360d1c09b44c1988a3ef2205c4c108d20e5a173c2a9100d034e1e08fff01a63f0c00782a70d81034e1e080d305ce0a949278d5885cf0b4c1e080d30abe0b9c1528cab08160e041a38dd0875b0f041d6480786420eb61d6911a900b0f041d483808abf0f0416980d31aea157a069c27307820fb431c83c107da2d1c1a280d307020a9c09b48039b7e2d9c54b88a48ffb217463b8e768d833f0c76f40138d82004a35dc6bb00250ac615880128fcb2b5c00947df93c6004a011c02300251ed64ed8012839b073400946f98df2004a3d5cd7300250ade15b80128d3b1a7400941cb8396004a3a3c74700251e868cb80128eef221c0094769934e004a0b9c17300251d668cf80128e9b471400947439f5e004a1c1c383002517162e280128e7f292c009473b8eee004a39bd111002517f62fe80128e63473c0094435886a004a397d0a700251c9e8768012806700cc0094723a4d6004a390d04100251c7e90d80128e3b332c009435f86be004a0e2c1c500251c6e6698012863b0c74009471993b2004a38bce7100251c5643c80128e273b2400947119c7e004a387ce4900251c3687180128d5b1ab4009470b9d6a004a384ce210025142628480128e0f498400947059e3a004a37fd325002509be1378012836706cc00946fda382004a14ec29d00251bee61f80128de74c8c00946eb9b2e004a14bc29700251b7e96080128dab26cc00946d1a07a004a357c7e500250b6616c8012817302e400946a79dc2004a351c6a300251a2e93e80128d0b49ec009467595ee004a325d26f0025191695080128c871bac00946419852004a31ace27002518c68fe80128c5b2f84009461d9982004a30dc9f7002505560aa80128c3320ac00944938926004a308cf2b002517562ea80128c133cd400946039d7a004a2eccef10025174672e80128b9f3bfc00945cd9c0a004a2e5cf6f002504de09b80128b933a9c00945c795a2004a2ddc64b002516e632280128b6f190400945b58c86004a2d9c743002516c65e78012827304e400945af9bfe004a2d6cb97002516ae6ef80128b5327fc00945a790e6004a2d0c5a10025040608080128b4b16a4009459d8b3a004a2d1c5af0025167e2d280128b3716ac00945958e3e004a2c8c71d002513b627680128b1f1c44009458d8b46004a2c5c59f002515fe2d380128aef15dc009457d8e1a004a2bdc70b002515e6382801281eb03d400940f381e6004a2b6c57f002515962bd801281df03bc00944ef89de004a29cc5790025041e0838012820b041400940fb81f6004a278c4f10025042608480128a6f1c5c00945318e32004a297c841002514b641980128a4f20bc0094515904e004a289c83b0025))) (q (q (ReplayFast.packedGroup 6 0x33dc06b8d77163e07c43a988490f161e242c7925b0d1e3902185c6dd095501f603e86328287050c0f9c5650bc507c631180491cd60f5436941cd8082004c00b818102fa01b404386e9029a05ba0e3d11d225e3c8a0b7c623119e15c209cc0410026005c03181ad0b062622020c04119ee2c7c55089e71bb2004c00b813902de071c0a78753109221ac3c587890bd200b405241c78c4601240c486e91a22233c7594189805a20ec252416f910e1d4c3c586b7005a118409dce65031104e600b80d9835a1302020c013002e010437484611cca062473b8bc68083004c00b818100da03640be804100f600b409c8e77028201241aa89b7094a2a8c65e878b111e1e3209cc013002e060403680d9077e221a06ccc450dc613042b88e77119d035e67b8b1f154227ac657808708a2453c0168bc306d63734108878b0b1e12cc1fd909e818b25fc1e087d280e305f4325807102dd01ae7e5882a80bf2a5c028c5151149005e09d8757097e005c00c805113ce33dc4f78d7719522a8458f8b6709ce13940918b8b1cae1a74225858f0af2496c347868d050625c42358b3680a304ec00b801900d612fc3ab817d03023fbc062813f142e2c04028844508960bec6df805f10523f2c5b48b5d0e1232a423681f280bf11142258dbf16fa12fc3ab88a9193e2da45ae8a310e1232a4235846d05061a3c7494051897e1d5c068811f09ce163c2bc8a9b0d9235dc654868f0d1a0a0c825896c803300b4228811e802f01ac25f813b0eae071c009805f002e279c67b8d7719522c7c5c58e570b1e15e492d868f0d1a0a1c141896d12e204fc23c88091b06247a00bc1c70276014402f846100d612fc3ab801302fa06040a2813f011e006400b8ba10a26035c56c8b2516d22eac28585011cae46842c786ef1e2216243468ac912da2e3c4188bea81af004c2308ba1028a04fc04780111a2212fc5188aa501ae139c24b848b1a2a105420d8283044e1ba4370822301b239b40f88265001a04e206cc5250d6615bc48088c50955017e016847b1cae047c84383c1164a110c223809b0712017c1bb406b80a212fc09d8757038e14c428481cd171603440368b2508860e24552806b09ca123424c80d91fde048c6df40d9878225fc4198325064e034c16983a905520a9415383850f4e003c06c842a8277014409d40c58c960312028c14d10b205f44f389ef1aee37645b38e410f062dec45388a500a21a6c3e785390a5a362a09dc01300c71b8c3108bc480270c2c00980630a3e148409d88768a3f018c28f8c45115a2e646a088751f06140c58542f5893e20e429b85010da21cec56c82f51c69004e031851f0026148491c40138616018c28f8013188a2624465849f229d147e0d6851f0a4214ca28fc0630a3d0c2e2e585210615172e1858063188a14cc466849f1df20f242f9453380c606b48b6849f13110c2e03180130616012409d88868617188c3718049110e20e424f81ad1cbe1db46638a9d0f1e328c3818cbb0a662522031c063061614863aa814d0b950c2e031830b085205342ff817d16d233dc3858b550b2e22a455080952246048c089836086171b8c0318429002605343fe817d13d227bc7488b670e16165c454884b10b221545df87b103560f0403089051206026c6f18ed100d232ac6ac89fb18b20c347e14061878211745ff8c59068a006c030830b1da231e20d5c49f06e901a661c852100d1018e03181ab0a6e0dac21485ff15b22c94280878d0f123fdc32e875124b517fe1c48aa50e123fbc091848f093636fa1c7c53708521c7c5c580d1163e0bec6d9436b805a0e3a0d5c0630852004c31081ab1ee909e625f842923ce3bac0c08dcd091e126c3fa89ef088a200a0d5c6210dc6114404381811b9a27bc2568b67114a212c25f81358eda1dcc064ccbb0f1d018e0318135005a03244fe41358a6e10a43c68937106a2c6c58f8c2b1992140445287af101604be3e58bbe819310a400980c90dd2344421f40c98a6e00b43c68835164a0e24552817d03020374064835480c710a400986e30c42018c0d6876d0f1e3c343818cbb13d2149461588070ad1018e00986e3013a1884031888d0eda1e3c65d85251fae183440e84fc813b188447340638c42018c24f809c80c712fc21484e51c6e343454e8aa100da01ec6158cc91e66229445484eb109a018c1b5409d80261b8c310826905b9018e285857b1e4d015e8ba83430cda1a2c57c8a508027027402b81ab00c6128409784ff026a17dc39789e9153a43ec0c084e9116e0bd400941358356018c02b8135131106ae250916d025f015c0979238826b12842b389e9153a1b5a097c05700c6128402488390c4613fc8a786e923ce1c240368ad9025d018e02b80630dd23444250813510720f3c6c782a91caa45b431181aa826b018c2508d1108c21ba402b84ff026a09e43a491a9120a1d341e48d8f00d200ec771427989fe015c03184a122da04d668886e90c4606ac2b984eb0a021b4456c828b144a2a946c7839d0791018e25080571106018c0a7874d1a1a233437c813480c7015c44186910942015c2ff83c9176e128403187310ea612e458d8b25026a30241c48278931331147df488380ae220a4a0c5751069220e441809d12730f247524883894213fc016878d16362c946048389154a3e243d5825b2346068c59784b7088e) (ReplayFast.packedGroup 6 0x8c68a84191b22214406d83890086023c0bf40db96d22e7c56c84290e7e22a433987af0562144483989428087052c124810101de28c44e4924700863aec3a58a19046d027629b802d0df22582006c01b085202dc009824901f603bc006804590ba22945b4838913922a940a784bb1afa1dec1d084e7008a008c20c837e801b1b8c023876d0c420274006878f197614946f18a7503da240a00dc0db003602dc00980ef01cb10a40a680e506c22da45aa870b1152165c914912300fa407c6be844319ee33d4550812302250d861c48aa506c103960a6842908a2021c6be8cf51fda33dc4f7848f09361fbc3fa8aa116ce0b5402840db802602dc00d888d0492018429b842901f603bc03280e503de0d844f48cf713de30ac58f8b6701b50d86091862d02fe0d8403e80a683df048c7e991eb014e0d820e4c905120623943d387c30b51039629b8429153a2a845518c2b199232f406dcb55114a22a47fb878d0f121f2c3448fdd24b6202c32e851080cb1144043802d126a33f43c6827707390186371876d0c421e3c65d85251bc63f5c808892a8037004c0748101049202dc032801b0a6e0f040a68755128e381c58f806d19920184385809b064a0c9c42582d305520a9415387a718b2104c2fa800f1252036c926406587822234455809b00ca31641528c7907520c7a034c3c108ba2ffc62c8345076e31e200dc01301d2040412480b70dc603941e0806900da35646be834713de2d9c385884b195631e4186801a80d3004c0748101049202dc37180e50782018448289031bc601a2030c3c100c210dc1c240e5808e05ac0e440b7835a02dc0098101131203940248731164a2a941c487530a6e0534968862d02e607ba072c0b70026040463f80e9071e118468887e3064a0b4c072438f816e004c080898925461cc458c8ca9164a2a94518875301f603bc25f8e41135e008c24d84e2816f06b405b41f191c625aa05bc0b7071e07c21cecb25142621e20f8c01302020f040f886e908c234446c7890512060c94207843d0fce20f20f8c013016e00b43228017164902de05b81f110b21c2c5b48aa507121d1c0a68123091e126c41f41f183e2004c12486211ee9081e25f8429040e2da445288a9109a2c348918fd31a0a404a103c389154a05fc7e991eb03dd07c605b8013010e10a407d84bf002e4ac45b48aa1114a22a467b884d02fe3f4c58640b78026092407d80ef016e027442c827d0e161d9425f808f248e2da205bc6e3016e1884134801300e3040412482dc80cb0f040c88d59001e0314153845d0d8208f45a340478c4209a46ac800f0ae615c428285251976379200bc0fb01de0e2455280dd06aa1432009c013002e011c0f886e9094a01c4032839d1cee33dc5508b1f08ce499448182072385119e03d853120a50e7602483d51cd501960388013002e07c402386e900f648e423080651cee240c4f48cf718122a849328531093a0e72038c013002e07c402386e90f661194252807b10fa133c6b58a871c2a1a443a2923924ca14c424e8789164a0e24552807109d22ff436641f18026005c023807b077e48e203dc6e325362e546a0404789fa07c4233807b008e05343aa90b702fa279c67b89ef1aee37645508b1f16ce21243c4869d1f9a163c052925b12d2050c3478c1d13520a046c0836108d608da27ec46706d601ea252c6e912c90f9e37483e70f6624944aa85eb23710f9e61b83e7206507c6233807b008e00b4228914f010e06046e689e913d627bc6158caf148e2d9c10883fb03e1119e03d8047002e004c0a086e908ce10ac25284af9e1a32d47d344a5888623ac7328ffa885722342158e6d0841119e00b804700f6050400984671e1a3be467b89ef093212345508b6702461a74224831d1a51119e210888d0dd2119c238cc5908be2ef2233c46708e210944bb86f488e31ba45948a871ef63992233c8d1084910ae37489651fad108644690f2828300b42288087030237344f58cf7195e2c7c107827b0f1501ee009801700f611848d486dd0cad01ee02383bf00f6004c00b814101a5107e36e88f511f90506023802d0026005c7868cf7163e1e343818b3881a72ce47368bcd1bc61dbc6328c0680f7011c01685310f1a2c941c4818102fa034c1df807a81a700b4298878d164a2a941c481cb02820d5406984af096a36fc5918b4081a714c40168935257a139203dc047005a14c43c68b250712060403d817d002e223401685310f1a2c94552850905aa3f4c0698b23095a1baa0e6c78b0ea2210445a900b0e6d011e0098017039a101c023836b0081101e37183e98e661e447c188c71f461eca1b5c4a7029a33dc4f78aa116ce048c34e8fcd04362ff468684b100a1086e24c848d00a107360238013002e01040438451229e06046e689e913d627bc6158caf148e2d9c0f88ba3039907c634e8451113a119c0288421083e083c10482fd0cc200840f887690546229424e821b245107c65198a3915222ab428a8820839b1b8c1f784990e6631d42e181399e2e101a028cdf31b7e1e7c04a805081af0a04143824b08e208a41a18372808f004c00b86e3180e24941f4804101ae053c42e8e77008e1ff44f3852d0a2a33645df87d109760e8206bcc5918de31c463a40418dc61db431088d90a4a378c9648ffb0162248c27e40178082005c09c81cd13ce)) (q (ReplayFast.packedGroup 6 0x3c341e44139802601244c48f51029e0c4a00ec00d132e004c62281ad0da600344c8801d0e66004c622915d035a13042288087131212fc0a680b90916358200ec00d1322004c62286e3008a31c400e86ab0f29036e96488d11862176200ec00d132231c4395801d093a09240098c450dc64b2448185d9088614944568d131cee12f46af4045988a2fca00ec013035a2622009c01d008a004c006899f0e661b8c62b80b1124a248c3d3906711ca234447d8657119214ac1f6843118e502c63998956803b036c1248045002600344cf80411cee27bc5b38cf71542279c66c885d029e1b8c00e851307b212745738681097602c209bcc7112ad02c61d084df05720bbc2218e68803b00344cf86e3008a004c0588c711bc60074072c94f11f5007606d8045002600344cf804110ba092473b89e719b202c463884bb072e1a1c07291a9029e092473b89e719b20e8467b8aa11aee110c513846109be11946da82bf093236fc00e910914a61e6c001834081cb00344cf8045016231c40098de30dc6240c06d8249008a004c006899f008239dc4f38dd9029e21743938cd9016231c425d839706520e84395860b0d0e24bc67b8aa113d632bc2218c8509be134c24c840b190604dc18a83870e1a07b4639851712d2179482b856501c904de02280b1002600344cf8c711bc61b8c06d8249008239dc67b8aa10886137c24c89e719b20e5c194885d029e0e8496486870e5627ac6578dd907020e141538319026e12ac05d856f0a2e25a42f2905701cb294452a83e514fa0d540d28ef681b70114009800d016203664cf86e3125e31c46f18c6509a223ea058c045002600344cf80a58dc61e447c188d1012f25dc4ab406b98e22552034c25d1b961402022c99b001900f6335865d0421006e8db84f880272654006c01302020924006801b007a0124034889724ca17dc03586e9094a240c4ab84430e060112035c087005a3dda034c00d007a004c0d68047820203a463f8d6b1daa18e42d48d130f8636b201ec01b00260924006806900d6101c2529033007a01f442e84bb008d01f60588e6d1cf500f600680690026092403584070036040407d80ef085605343aa809700fa00f4222844b016e2b9459288490f12167c1d2403d89ce34c454d859f0af2029401e404781de01f43aa8249020203ec0378445089602dc5728b69008e3ada037c4e700de34c203ec7551eee34bc03e82fb1fce327c2969228812f129481984ad063639b41f3406b80d62e8c00d406b801a01a400d8013049201ac032c02d010e03ec077845100ca163c2bc8aed10f228446578cf7153e2c748688239256101ae371873318ea23cc09c406980d2036400d800d0026092408080fb01de1d5c25f80db088a112c04b806b109a214c05b8b2516d22e2c34e858f0b4615e40528c1d24b622a40b9807d1fa61a3c178817f138627aa05bca31154a491c2728d21087628142359121050501ae25f87570492040405b8aa5248e13940b9843b00d611b48ef40b7964a2da405b8b8a812f092408080fb01de023c04b908702ea28c421d846b049d036e25f80d90eae006c00980fb023e0344273858f0b4615e454d8aa124b635dc664868f1f961a744528287109a2d4a06cc01b00260924080800d01d21ccc62b864104ca06fc0e08ed7216501a600d801301f603bc0438069005a023a04bcb2516d203643c6878b1f961a74426858f0b7d023e3ab8e5719f62c7c0a28fd3199226dc7e5869d00d621343cf40698026092400686e30e663f7c0218de48037004c08080e9003601a404780ff00921de425e8753029e3372047c0130492003406d808f0dd211849328902811f006c01680130492003406d8069012e023c20f86dd118a23247fd8dae811f12ec074844317fe2584697808f124a1c0c3a284091085036e0d6806881b32c945b4878d016f168c452408f89ce24d4037caa10b46116a034c013020203a41e08bdf00d2344c6b5406980260404074824907822f7c0378c3700d2026c16e406f80de004c08083c108c234443f18581064901be0098101078212fc00d875701d200b402190871cae047c2398b25088e026c923817306ed006e006801b01b201ea00dc01304920034399801b035a2ce200dc00d00260924399801b116631d200dc06f0036010c009406f802604041e086e308c234443f18903064a1f9c1a7404390b2010c5728b6916f6011e2bf88a4808712fc1c48a31154a35f472081fb09cd006e009810107821b8c12480e90316011c1a7816b068e258a006c01302020034024801b008614dc15b80458eaa304a021c0430036003400980b7049231145d188ca808700340098101016e012400d814f005203ec07788cd056e010c37484610fd1010e29b802d0f1a33f4592806f154a34843bd84e7096a36fa00dc0b7002604042fb800d8036010c009800d008a14dc21480b701de052c1b08b2516d22e7c7fb87890f1a2d5418e84490ea2496c4d4865f171e302a022c537005a34d406d4043801a006c05b801301de039400982490c422e8c7ba400d803610a400980fb01de011405b801b001a14dc00980ef011e010a06dc77b0a6e00b437c878d09ce13a459284b509360e240e58dbe811f10a454e8aa1154a328c664831d0ce6252c06d40438036003405b8537013a052c25d8429002603ec077877b1f4e) (ReplayFast.packedGroup 6 0x360c089e91946302427f84a1092a33cc71982df1352382a005c009132a12fc0058757006e03bc07d8249002a022c00c87f90e3e023c0068445089602dc5928b691716168c646400d932a00342d180d0802b00dc12481ad1796005401bc00b00120174045803680bb26540048181002e33dc4f78b1f16ce2e2c72b858f0af21ae457788b500be110201bc00b132a00dc0d6800900fe007c021853100ba053442c85fc80bb06c416e4043932a00245c58b1b164a2c7c2e38c2b0712332438d852302f900de0048089005a3eac0c0400b932a0024005808b002603ec12482070e6600dc37387910f2e19042dc81c31e6d00de00487f9097e265495884511542003467b8cc90a5a145429190d0802700243fc808b097e265413c91e71b9a005c81283f1088a199c42c8a971b7e12343999018801706b41e08013001603a4124873317be3b543d380150dce11843f187b9180100560d683c101d22f7c76a87a705a6265400480890086221400a8b490ac617d41f6831f11da0a9c3f58535016500560d684bf132a08fa005c01300120054373846100161ccc3c887970b7242ea005c015002606b41e084bf132a002402e818123ce373400b89e913ce27ac4f783f1091a30246158d771aca2d9c68a841b1c82002c28a8441052e04f47e980110abe22140d8800f181a00da005c18113de2d9c23083c1132a229442587e3006e002c1a38191030e0c34402405d802a004c0d6806d006f118437383c10fc605b46a485f5064a240c00581d507d60b4c44886b30441007e230801f01761f8a00ac013035a0f0425f8995001202241d3818123ce37344f489e713d60fc422184471aee359400b80370e6610ec62b8465002a3ab44ab8ecf1d9a0eac6a1892c802b22141e080090ac617d41f68273063e0a9c00a80b3059e0ee402e84391a862a543d34037985630240048089097e12345918dbf052e28dc7e9829f09e200da00bc0090a5a1fcc7754013835a004c00b846107823dc40384073878231e200fc3c1001201b48868327064a27c415482d31609005e07d8429097e265400480890086007c00b87f30fda2da4452884d13e21e7c7e9817f1a0e33dc0898aa105a9004e1c281ad071e1b9c23080a30dc2089411181bf03ae07ac009870308c20f047b88ed104c9004e1c78461070a10a40d683c10026060413e89e9002a30ac7b887e309e63b441a3921e80270e3c21481ad132a0024039807f02360034454802316be2da46158ca3071228c428084f3002605f472084ed16de04fc4db8acd121e18d44d3411b88c2265400485510fc61f9405d884d1179028e1c78385085206b41e0899500da3204051818102360d1c4f78c7916ce0c340c388a4871f10a425f8995001202241d3801f0302479c6e687f313de123c24d844710050e1621484bf132a002412484ff19121ddc250861d153a24244858d0d00fe30ac79384f286ff30743cf8aef1be61af47ab43778c4e1db45cc43618e0616c21aac7f90e45033600487f924d227bc5b388a310a2215c57389eb148e279c6bb89e91856052c0d680890e3613cc2808ae909e22c448e880cd0ada1d9a1a7c4bb0296371c6e4827e86371a5c3184319835a1d143b58f831b8e070c11392e8862b1d8432943138fba0b2a17dc249020216a416e82a911e1001e07d80ef0012001c265909c85c7040463f8d13055216a211cc4f10a0107b60d7855c839712744128b2f0b2a44a412a41c1801213b427884a114ee44a47e987ab1e9605e20bac22b050905ae2be8aee815f12c424784e2809314e4279403d916a0e24009401d801202240c089eb13de32bc5238d6516ce08440e288a310a2198a009c00902fa04fc8c5400d897e34ca004c01d007a01245e6926512062f3401e801d00264b2447d88d11a822324004892512460fb432b87a7085e14ac3f54009807a004c0068bcd11f6232400e92c91a82234403d8fa50092053c70a842d18b20fb423e8e5512ae1c0c73686a902d611841ea8175015e11542b788230956454400482e282eb002c08d90b282d70074009803d00f600347d28755005a118c3c283cf164a040492c414fa146303a09cc8c911f5021e69c8c8507d9018696487752065012600e8013007a01ec298800d179a3e943aa84a719ee2c7c3c2802d094a1ecc03d900912a619ec212403d803a004c0068139133a1b8c6228061007a240c4828de311ca32ec794878f0cfe3e0a01ec00d002604e44ce801d00c2053462288cb088601240808839093e05f44f489eb19ee3a446578aa106e6137c23784bb180612dc61083c9010e0e4401e84f480c3331c0304049888600340098139133a007462288cb0dc601244c488cd1ea2053493484bb13d2279c4f58d6118563364523848f093624ec49e814f115a212c6da893111a5053e66c84f30a02159429c84eb1cb615a47b285171d760bf42638a55004a305a09cc01d002600345e6899d188a04e462487951b4a3e0a09cc00d133a12842218139029e20e4513846508c213fc124816b13d233dc6048e9118562a8412e87210c22140426f866b096e44a20b5c01d0026129c91c414f802601244c484a70976357a09cc4ff001a26742508443027220e4124814f13d233dc6048e9118562a8483d825d06ea140426f81a3034a1ef427c8a6325d9053e006899d002631141248f611b0a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x442037c3cf109635046c482a906520e02015c00b079e06b401582e3115d01960ed81d911a500ae0d680090112003c00583cf005635ac4258d13075a1ea415485610b4e0c8432c810c8057003c0a68009011205e44f3800b079e2644014877d132212fc3b2814d1aee0a1c6548dd9001225bc2f48971121a007e28d8d70802b13fc2508740801f002c36d800906ca003600581ad10fe35aa005c009001a003c045800b029a35f44f78b67002a267c3aa8c8d0b46381a00ac009001e002c2dc800d049203ec00a87331891002e006824901f6003c005801f0056005480e9265215a23144b2807c8057267c032401f801a092407d800f002a002c3b68733011d005600487f9011610a44cd801d1fda2da455281ee801f0034124800b0012003c4cf80150eaa027400f802b097621740f0806f154228b472f8a431b8e0fc420d846b087500ae1e082fa803f003c4cf8015013a1d540a6800d049203bc2148537128e00ac7038b1f003e36ca04ecb5700110056005801513f900ae4cf800903c22a847d38b1f145a12ec0a584290a6e07a4247849b0f1a3fdc8498d150d7e106c53e8d5704fd0056004800f0b76267c006800b011200b400a802b0296078467e8aa104263e9a015c0e900120f0444688ab1daa2f7c0e487a70d4623947804015801e00b40048089133e0034005809d0a6e223467e813d002a104a007c00b13fa003c005800d049200ac01740c583b64b52015c009011235f44f78b6719ee2a840a684291336165c3858fed05aa21543f981ce801f002c0068249005e27f400480890852266c007814b097607846838aa1091e126c13384e6801f0034124800b01d222ac44683c1002a31647ff8c6903221dcc062800f1a4632ec0158260802b0f0415285a8801b002400a808b0ff2060467b8b1f019a267c00b9025001a42dc424920d012a3d8a006c01500121fe4066899f204a212c045818113de2d9c00e800d0016046c32484ae8237002404587f91dd61454812884b002e06044f78b67003a27ac6b28fdd05661f5452d88ea819b0054004808b030227bc5b3801d001a33dc55089eb148e279c66c8d770016033425d817f10ba046a0bfc4bb029600243fc808b1b6a228c98b839f074214b428a87b7057e0af44d48f47140a36fc23a834e8237046c3b686e700121fe4045884b10a223ac182830709be0fe40bf87a918ae3d94246873282ff1b9c4b28f030f4d033600686e700160054004808b030227bc5b3801d019a05fc3958c711f06378c4b28c668363289c481417f801216e462440cd911a05043b98c71019905063738470819b1db462b8b28803b0024214899b1919003600a800d133e0502006c009002a022c0c089eb148e1fe44da845113de2d9c67b8aa1195e279c6bb800b001a052c25d87291746137c1fc817f019a00742c986bd0716371c3768ae709f505fe00487f9011622643db400d8016003400a817f0362086e3998c10840f00240f5c50b03ab174c2ac41b1801a02cc1b5417f8016223400680e482fb366454882091466068415140e582da31c436c8de301ca3f5a0b6c76d011f1b643c8405f88c2410a00ac08f002a267c0058009011200b41df800d0302005c67b8aa1163e1e343c587030b1e15e43a2875115de194c1888c57165212b46e6858708d2017c0a5900b1b11046e49188811fae1a9207bc6e70f6646a405fc925026d028e3738e8b177a170a00ac015011f002c4fe4015801600340178015001600340048089030233dc55089eb1aca279c66c8d7713d23024047852d0a2a226405980a3029612ec1d0839f017e2ba43cf8a3d01a24c6c6b082cb0b0e076492240d18932123405b40bf8976052c004808913ea1f7416486bd0b4a16bc12b81f904fd02de4d289a914a236fc1a081db045209fa059c0090b72312439586d908a5023e00a800b001a0024044818113de2d9c4f58d65195e279c6bb89e91856302404788a30166028c0a584bb016e358405f82ea816f12ec0a58009011203dc26e81db04fe090c10440b3801202242dc8855235a0d84624408f802a002c0068009011206044f58caf13ce33646bb87ed1136023c3b680a3029612ec1d080b31ac2110c15788c511921b647fd8d0923c902ce25d814b0012022407b81db1dee090c13f40a380be01c2047c9e71bb227a461580090b720534624863d06c101c63b6888d02c1017e1e08c590be20a944028e42802b002c0068015005f1ccc60240158012022400b800b001a06044f78b6719ee2a844f58d65005e3bac7568515002a12ec77c89f909ce00de2468586802b212c00480890016005442a87d50eda156c0b086b7095a31648f284e71192378c985402f801202240c08cf715420b5400b87ed005e14544d4879f1bce0c42017c0090112060467b8aa105aa00bc25d80f703d100be0048089030227bc5b388a510961fb400b800d19ee2a844f58caf13d230ac00a880d1016213c279850b13ae1db42be859509e215345768161041612b412884e4802b0b547ee879f04360c42006c009011206044f78b6719ee2a84214899b1152229400b82d50fda00340e780090112060467b8aa105aa27ac65789e9194630ac405880909e6142c2c8857b0a9a0054226802f16e6194c46181dd128a082c05381b71e6100560048089030227ac6578cf30422083c24d81dd12e9) (ReplayFast.packedGroup 6 0x9c14d8afd0a361fea00ec00d0012001c08e89ef16ce33dc55089e91d2202240058147132a02cc44680e4801b0024003811d13ce32a46bb89e91856002c080849d0916125c006844709ae13742c38f2317262e0400e8691127239043b288f7029a07640ee82850a36238c64b8705205d00760038497091600342238dbf09ba1274004811d13de2d9c044800b0202144c00b88a5012a2a5c5e4400d8012001c08e89eb1aca32bc4f38d7713d230ac0448101001a1a4449c84bf1c821d940a681db03b207741428f230e0a2bbc27686c30b260d42006c007093a002c01780070202265425f8dcc8017002c25d8007093e04047868cf71542137c22181ad0019002e0158007020200240458181001633dc550849f003a137c221800d801a407a00ec02b000e0404004808b030227bc5b3801d093e20e44f48e910e4218444f38dd91856003437384b1096e4bb46f98a5323d6011c437839109da0194381857b0b3a0d2c901865280cb0dcc279870f0265011e25b84b1000e0404004808b030227a474886111072127c1b981ab185613fc0e0835e805700342308007093e00ac1e48ea5029a1aec145832700da002c80f402b801a001c24f800913360b6c80f400d800e127c41c810100120224095811d13d2279c4f58cf71d2235dc6b28aa1001a052c25d8f2f1ac246542c3844708a20b040ff86c30d7a0a1c174827e801b003400388390202002408e89e91d2206ac67b8aa113d632bc4f38dd90112127c22886110e420a4426f84b1096e4bb469383e523d627cc5b58b8d008e0e44276802b1e62082410881d903ba09ec2a087130bc500ae00480890016001c08e89e9194630ac604849f1072040427f8e3300561c3c4904047800e0404004811d13d23a443088cf71542127c22884df096e12c46938b6b095a20e40d5829102560224005887d194630243138c69120e00ac36c8134805713fc43887aa801b001c004812b01121a44005c007093e04044c891e6800f001c005800d008e0194124802b0012391c0378d41001f16d445640078012003c045800b001a17dc42289eb1aca32bc4f38d7700ca092407d80ef0976052c0158451005a0de443c8f9b04d607646e387550e96001a047c6df14ed0196047806500160034023806e811f019400580470056003400485b5115a023c7238d40811f0024007808b0302279c6ec800b001a17dc0a5802b0eaa1bcc0328cf7163e33646bb853121261e1435f903880df331c4e0901d0f6624948048fd7029e369432b40658012003c045818119ee2c7c55089eb195e279c6bb89e91812002c00680470bee12ec0a5802b08a200b41bc8f9b09be3d5c0cf83fb00ca499421d846508d211ac6c48dc710961d144ef8c0f09a610b4131894f11f901960168531048612343c2874b1989011e015800d0016003c004808b133a17dc15b8d7a80570034005806f049200ac932873318ae48044ac8d41118e3e0c36c89df085a240a015c065097601bc12480470dce03a40078009011600ac6be89e719b235dc0a6800d203e289c18c87910e5a32ec6f188fb130a103c1c3404780de003c004808b005635f44f58caf13ce35dc0a6845100ca12ec023406f801a002c037808f0dce03dc3d9892512a623144638d411f06053a047c08f088601bc006901e811f019425d806f0dce003c004808b005635f44f38cd91aee27a4615814d1c3a3584250893b127a123c18c84f30a0218d43c885650a7213c42768cbb25b61a1c43485ac80df003c004808b005635f44f38cd9029a0034005845100de019425d8ba31ac226845d68baf176a2bec04780a124ca1ccc4ac92012012231c7c186d913be10b483340a1829a0024007808b08a212ec6b08d7d13d632bc4f38cd919ee003424680c10f2636d408c86bd10d2237a047c84b1a8236d462b80c10e6501be00784510012022c0158d7d13ce33644f48c2b029a019425d8ba31ac224ec49e848f011e18d427985010f3a21a42b284f125b50196006800b0bed011e6b0849b091e0192015c00b06ee00360078009011612fc006814d1afa1d944f38cf71aee2a8458f82850056265c7bb8e07241a36f409184e50d7e0e2a015c00d035a002c007802b00de1b9c0238009011635f44f38d771c82075c67b8aa1097e264453c812309ca110c05382231e1205cc01f80b480df003c004808b001a35f467b8aa1035a12fc00592b11322011a015c00d001e00ac037800b001e0024045800d1afa279c6ec89e918561d940a681ad1ad6212c6898183074636dc39387a9118a14e44d28959035e2d3c38188470a0101be3738009011635f44f38d771c82075c25f8765029a0a1467b8aa11bb227a461589910c3a45b453c8123091e110c05382231e12360450380b5007e1c140f382370a32050a015c00d001e00240458d7d13ce35dc7208cf7154227ac6578765029a002c0d684bf256207744c88d6b08a20024045884b1a26060c6db87a918ae16b46598732801f002c00483cf001e4904015846100161b9c03787e90bed01be005802b08c21b9c48188d51d16003c0a684bf035a1d943f18347027601bc074824900e6103c050843e80df0f3c4c888af079e212c689897105522eac4c6832680cb019418b402b8016003c01585f709760024044814d079e01bc457408f801202240bc89e91856358449e85b10d7a)) (q (ReplayFast.packedGroup 6 0x359465789e91856122c009801709ba0de443c81db03b20b946f984f103520d442bc8652802f001c24e8009020200347868cf7154212ec00582d505c1004e0038009020200347868cf7154212ec8ca800b133e0c22006c00d0026005c01380430056001c006801300160404004808b0302005c0138043007a33dc58f8aa113d230ac6048531217212447289093008e137c7a3844514ee2bbc36f86bf183d011e003810100260024045818113d23024006800b002e009c021803d0a62096c67b8b1f21260974728849121723a4425b82750f0a1afc672865313e637cc72681250a4e338a021c00700260404004808b030233dc58f8aa113d6359465789e91d22002c0168451038a083c10881dd0086137c258827b0f0a180c3da858f0af2149c2d28983116a10cc4d440438012004c0458451000e04040c089eb195e002c016820f03ba07641088d65038a3d5c52389e91856127424584971e4636fc69681b7156e0c1417e8f310fe20da41478d5d0b0a142a01ec49d005749940158c5908be410a015c87d1c2a249480e87b2804f001c0808009011606044f48c2b1d22002c41c849f0a6e267417a83730b9a13cc2768b072629005e00381010012022c0c08cf7163e2a8400589970eae479c72b81230f12122c24b86b90d7e15e44ee4013801a0f2400581770011003600580070012267c006808b06a9003600684610026410c00680130016267c00385130202002424f85370a422f6c26288a50fe61fb416f8fdc8027002c4cf80070202002402e807f00261ae435f8553098a010c5b485790079004e004800b000e040402e807f133e0b6c24b848b0eae144c72b8c9f25f632f43f9884d06a50036005899f000e144c0808009011211ec016811d013a1c8c00b89e919ee27bc3f68e9118562a8458f8b6705aa051c3c588a509161d444178fdc8017001c080800b001a3c344f38d77008e1b9c009873306321e42009c02b0026001c080800d1e1a33dc55089e91d2230244f784bb035a002c24e902d26323d1c4d08bad1562009c538402b808e1b9c0098007001204040068f0d13de2d9c67b8aa113d6291c4f38cd91aee12ec0d6800b0a2632343fc817f00562b9c425849d11d6137a023c00d000e004c1ea8009011604047868cf7154227ac52389e719b212ec0a581ad0016114426f849d09161ccc88087f9200e4722009c00d035a002c0178007020200347868cf7154227a47488c0913de12ec0d6800b093a40b426f8443002626845d68bb51562009c2c39042804f0cac2488f2d045629cc2be85271235004e0038101001a3c3467b8aa10976127426f844313de2d9c4f58d6513d230ac748814b035a144c1ec86811e5a0a2c1f980130dce345420a890311ca1f22009c1010a263cb424e837300120224223931305d50036005800d0dce009c009804700de1ccc4378791069602849328f83118e443c47f40a1829a001c08080090116060467b8aa113d635944f38d7713d23a4425f80b91c82137c14283e30462075c221847504463c241b680b5051e0bdc01f8d211346498a037c047000e009c0808009011606044f38d7713d23024006806f029a02841f183e109621244115857d04fe0c6c14240a18016009c009806f0142011c00381010012022c0c08cf7154202cc7a384df09ca111491a89a08167002c013801300de028400381010012022c0c089eb148e27a4748800d096e02cc22180a2816700240458101222e26845d68bb114e2049414685270a5e4732053c7f1135102860a6800702020024045818113ce35dc25f80b90eca05d2037c013001a1b9c005806f0eda05044df406f8026189c0238007004e0404004808b030233dc55089e918120034373800b097e137c221821f000e0404004808b030233dc55084bf09be11147a389eb1aca279c6bb89e918563a4460483e514ee294414b8145027e040c7778872808f004c013800d0dce002c003849d09161ccc437879101723e0c63a81c304c5004e003802702020024045818113de2d9c67b8aa113d6359452389e918563a44604800d0dce002c2898c8d00261fe4451802b093a04941ba837323022034023881310aa081c04a81b70f3e13b49768e4d09be095422285c0808f212c4758fdd0fae0c12015c6e70e661e44059876c804f0034373800b000e118409d8027093a028c0038009132a0b6a013c0090e6600742dc8f04803b1ccc37389d50f21003600580070012022408e89e913d633dc4f78c091d2232bc5238aa116ce0034228801d09be12b425884bf096e009c60186d90252499470a88f311f5009e08080090a261fe41ee8373060a228c1948e94803b00340058007093a122c3998027005602e400e402b836a009e0058007093a1ccc0068101002600765b680b0801b0024003811d19ee2a844f38d7713d23a440058101001a009c00e8691079239f449c84bf0eca053426f8285088600ac232847507da0db4139828b063d00ae25f8009000e04744f38d77029a1d941428e4103fe07740ec81db19ee2a848ca89eb1aca27a461580890202161c47b83e514ee2d1428d8a150e0a08dc329856509da1bf43fd855c804f00340048007023a33dc55089eb1aca279c6bb89e918120224080801d0d2224e425f8e410eca053426f919503b607640ee81ff03ee0a147f98f671d3a039c2d783fd0066) (ReplayFast.packedGroup 6 0xbbc7b281a7080a1a8432f80a0830b25244b7870322e5038e01f82df024e06340cd8429007212f49588aa119923234371885b1142032411080bb0462061403687f50fde2a7c6578a9b19523364228849b091e038c48491231eca295c1a0839a81c71b8c0c6896f12d61d146b8878f041232ec0cf853f01c6097a064c18d0ae2051429286070191066e0cb819b029a03e216fc09d007d09a62638229182d013e0cb80ad000e09a434c8267035a03ea01fc03f03023efa003c007009d0b6e0038670859f001c44942c1800e353215bc0071c1d0ad60038e088567001c86042af800e44ca14fc00725210a6e00383ba852f001c3d24293800e1efa13ec007052509ee003845684f3001c952426b800e23e2133c0071ebd09960038cb08073001c01c4263800e3bea130c0071c5d095e00392068493001c7ed418f800e063a11fc0071491057e003815e847b001c9174231800e1162110c0071f89087e003929c8427001c33b4207800e18120f7c0071c0507a600390aa83cf001c20641e1800e38ea0e7c007241d072600383b48383001c59941ad800e3faa0d5c007056906a6003905c833b001c7bc419b800e3d720ccc0071eb1059e003816682cb001c0b24091800e0242090c0070241049e0038126832f001c1e64195800e0f0a049c007012502ae00380aa815b001c0564185800e06120c9c0071cc506360038628830f001c31d4183800e18920c0c0070c7d05fe003864682f3001c3154177800e06320bac00718f905ce0038c6a82d3001c4884163800e32420a6c0071931052e00383c6828f001c1e94145800e06520a1c00703310506003895a827f001c0b1413b800e318209ac0071a7504ce0038c6c8257001c1e54129800e308a08ec00707a1046e0038c3a8233001c7114117800e2a6208ac00702d104460038986821b001c08a4103800e305204fc007013d0406003819281fb001c0cd40fb800e065a07cc007033902e60038bf0807f001c01f80390112017c05c845100ba024c16e40e59212243455740b990b212fc05c87f925ad02e600388590eca00e425f842900ba326405d80b509c62a6c5508d77195233244b8919b12de227c4f88fd5121624343f68d8116fa08dc14181db124d02d60038c99068e0f0c33b405d800e049c1e1819312b60a9c11e8a48807f001c01c84bf0852128402f80b5007e216402e8447089a03e405c80e50176326207cc8590eca13fc214889f16be2da45b08ca3146235944a49065121a29dc07791ad20de03de27686c30ab903be04180e780ee305a072c007088600e421484bf094202d41e180b9064a0c9c05d82d10d89017600388590eca13fc2508039097e10a42718a9d15362a7c5508c09194635dc6578cc90d062534832889f1faa1fb43f98b6f0f3e3c6c12e8105136e01dc977403f800e017c01f8039085212fc25080b5078618a47ed806d1932027c05d834700ba03345af80e5030e0c345f840e5885202e444f40cd800e00e422684ff094210a46158ca320be1a0c4a4894d121a161c5668b730b12144427784ed118502e60038039089a111c27f84a1085202e45d28ca30d0625247ea881a8173001c3f987ed0072113422384ff094212fc21480b90eba1d8c0668587121a08ac4b589491ff22e7c0d28a2504b103365c0879f11c625ca05cc7ed094212fc84880fc80bb001c27f84a1007212fc21484e3153a2a7c5508c2b194632bc664905f0d062524659890d1efe1af478888b50a223f542778a97113d00fe0038039085212fc25080b50786045c7af8c9905a202cc42c803f09c6110c192403f800e1d9427f84a1097e00e454e8a9b181230ac654803f00ba235c4b840b588a21fe468584e28167001c7af8117193225fa050c42911421fbc3fa8ac30ec62ae204ec429097a216c97b408f90c24242045c007024e31e476b825e8113001c09383c30079017e00383c300bd01fe1ef81db083a0bcc461406f977e1f348a3403f800e13fc0748f5f007e1d0202fc0070c76009c08b80f91ebd017600380e91ebe00fc2e7404781e6305a021c795257e16ca01ec00702d218a40cc4027800e18ec8364017800e05a43148f58802720e40d5400f893e26447d6400b8fe21fdc00591750f3d00362d685e080171fc43fb8674801316442bd8652800f001c080800d035a3c3425d8cf71542003c0138013002e137c221802b001600240068007001e0f5408080171df2330c2da84bb1e1a33dc5508f4726322c7c4f48c2b181214c485c84911ca2424c0474017802e004c00681ad001e009c00383d50016002424e9265007a330c2da8cc7138200ac7bd8c0e807b001c24e8013001e009c080800d1e1a33dc55081ad1f4e110c015d2651a49005e0078007001204040068f0d13de2d9c0058513133e3232009c00d000e003c1ea8009011604047868cf7154227ac6b28caf13ce35dc25d814b001600b495884511f3646547ab8cc306f221e426f8f230b6a076424e81b7156e3e62007c007020200340d6800b001e11840098e391df1004e00681ad000e127c02f800f800e0024080800d1e1a33dc55089e71aee27a460484bb029606b40058f9b00263be426f899d133e110c223801724ca317447e8f011a8223240078d08802f14c474e4013800e0024080800d1e1a33dc55084bb232a002c0a589e71aee3e6c016808913d6))) (q (q (ReplayFast.packedGroup 6 0x1d142f4404d80aa006c0108025007e003c25e886b093e20e45228a65153a2b745af8ba5126213846d08667089603c40c081850f2a1d1404784c302aa000c08382790099015600d8021004a00fc00784bd10d6127c41c83df088a23bc15d8485153a2a6c54f8aa103023a446158ca319b2291c390825f1292253449884c91212242c6908c17136e04f45b7800b045e0bfc0b382910c9a230a00dc00f007e20e400d803f093e3a6c007401b9542332400d4043830e00fc00784bd093e0084270844308a2199c055827b03d2088c6d287950ba21aa4033853c804b00fc00784bd004221ac24f8839004a010c7488c2b1946097c4a4894d1216243402b805502120274270844308a2199c22580ab04461a141f281d702b624c450a8a6b046e1d945178288813b00fc41c849f001e010c748825f0e4212f4010886b15363364498868511763c3a02ac8390e421844813805480af00fc24f8025001e008443588ef153633640ae84c880ab140460c893e8087061c01f800f097a127c41c8a9d16be13846d0844308a2199c13d80ab0ae608947458da50f821042012c187007e003c25e802110d6127c41c80ad008601547488c2b194625244a68909121a00940748107028a032409e81471b2222945b48b5d13922a946ec81fd09c20d7401184931be62a24164879f0bd222e43af906e804b0cdc0124055815a00fc00784bd004221ac24f883914ca2a745af84e11b42110c0a381bb064a04f47434043815a061c01f800f097a0084435849f10720f7c0218e911856328c4a6802501d203240a28147027a22946c88b690832340a012c3750a021eec33480250425010e01f800f10722d7c00dcda104d5003e04e8021021a0604095800f033a006c0c986e7008609ea00dc1650351003e0868181007e015c010801b093e1144007808d097e1d945dd92b115362a7c6548caf148e35948cd80550e0616442bd81cf15de1adc5fa81c51306472c60e4055807e127c41c84bf25622a747488721153635dc6518c2b15422eec01087651292242c486805501d203d46958dc280ab17542d8815905860152086c0570036033601f8839191a2d746548dd916d22a945af8e910042216424f84bf0eca13844b780c70896111448686850a3a05642f44057824200fc0108859097e037a01ac839093e1c2c5af8ca3129a30ac748871b0fca004c03284f108020332018c14b035604340c9814d02ca03f200dc03f093e02ec0c382d1003604ac013800f01561b940ce80fd028205940188035199a0874358856a801f13fc01f8109093e20e40078a9d18123a44651825b04ba0dcc4a684750196015a00dc03f05a2061c24f802110b21c2c5af8b6916ba2a9465486e305c202ac171801b0b221d9417284e112de111448684f485cb127c25c84b309e9006e0108859007e1c2c5af8ca318563a4424f883912922534486801a85c700fc24f81090c8612fc0a084e1037e180200dc72123021f94032866900350b86168803f093e008442c85070e150b46010814b00760b4409a403b815a052c0c38443000e3ccc19283270f8a012c01d865485bf052c0c386e5033a11fc0dd42d18042216401f870b16d22a9424f84bf09c109e627782910da1097e07a832d06e5084e15090c909f106ee0c380ad01f9069e0a985e6824306047de4027830e009c11e81210281008601f80210a6e127c8ea4185807e20e43f887f705ee42bc4a48b9f14c240a41b7416780da01e432183730a020cb4265413f805a376a010c02101cb063479d40cf86e613cc067910481c313c460b402189fe00fc2548109004220e443d8a9d094603846048e911856328c0728e5104ba1c84416850109e625342e4866d0b122b1c5f28af91e3606ea072c4ff007e12a408488391d2230ac651837309e6417c357890d23d903361508a3514a10086010809d813a02ee25f875719e2186a05ac14b02d20c9416881928043063401080b5028e02ec049814d032604fc0a140bb81f203f40b38192816b00fc010803d097e216c06f403d831a052c01e82790126064a010c09d007e20e408484ff01c202d474d8a9d18123a446158ca304ba3944009882d09e6253410a87bb00423a8a05ac4bf013a24e427f803f021220e44c78c88813b127c01fc039007e006401f8537007200b43ab8787164a2a9425f84e5007e02d429b8039005a1d5c3c38b1919522c7c5708b251462027424d848f01760574521886b021617a43ec8d708177128408e80bb068e0d140a6877f0be902ee08e8212816b099404ec039007e00b404e84290905027601f8039003200e401f802d0c8a2c9455284bf09ca00fc3d0809d016a25fc16e409d807200fc0168645163e33245928aa51636328c214853709420ffc4a68fad013a1d4c42c889f0f5a12fc58c8ca9164a2a9401c84e312e21f34072409d807e00e404e80b3022a0654250802d0c8a2c945528b1b097e138c080827d019a02ec0a640e392e20e843ed8d70807f00fc06ec181014304746c2403f807e216c050870b16ba0b7c5b48a31154a376401c876502ba1f1c06e8cef0ef61c9c2b280528193061c05680f8814300e416f8127031a066c228803f10b610a425e92b1153a2a6c5508ca319b232a46648c8d11421b8c3f787f5019201b411080bb01c60614484890d161a448c55b8a57216a0d04263839b182e) (ReplayFast.packedGroup 6 0x2eac5d38aa51992139418e8145891a2aba01bc85b099a25c430f8bab0a2a2a943cf803709c904860cb80ad055e0c9419382b9054e04846e9827c8243061c1858f3281f3003442d84cd09ce2a6c6bb8ca9019a451c4b78907022213dc006810d11aa13342738aa119922a7c657800b0f9a03e43f98da1063a20a44d48b7d01de305c0d0905b04121af40ed88e282230544831410d805a047a07cc0ad032e061c0b98f332066234445840e78a52099a070cac1142103360ab92e2811f0014919405f831a3122006c08f001a11840a5821f1ee2064c149400d819a00341918b19195212fc02f800b001a03343a9814b115e212c689896f118a489a047c0e10296003402f84bf019a1d4c2988109093a1e2458d8b25163230245188aa51952124412e84e307ea023c68a841d0efa37c2047c49d021209741fa907b088e023c7f940e180be052c45781111a26053417340cd8296017c76c40b596d22d9c5528cbd0311026e01685130f164bec592884d152e2a943cf8bc3208a2a4a02fc05f0a260034845809a816316b445a8ab52519026e00687570136017c28984bf02be00b43c5811f25f6327c5928443088e11344268aa509ca122c6df8fd5030602b405a409f80d20dd204dc00d0a12017a033c10906ad017e006809b024e017c0a58bdf1daa1e9c16980670b6e006c04982dc8037052c190801b01f5019e04d81270296019c05685988137027c0068039005a14c43c68b25154a052c25f80bb0b6e02b405880670bea138c1a2844322360c9404d82d304ce436205dc1990356059413340b1829602b403385f5068a02c4080801b18f502c60068039005a052c133809b0886047a04fc0b300bf095c0a68347022a052c0c589ed0171005e2bb8bea801b04840068017086a2da455284bf09ca005c42c84bf001a002c21a8b5d19521d944b78907093a02c2021c37306de041c15040258aca069a00bc00d0a2612fc0a58115007a127408484e5153a2a846048e91185633241ba83732342131445287b10652212c4298297077209cc3cf8a3b007a042424e851306e60dd426a8465220a033c00182290e060a8412a81a303910036090800d0016005c42c805f007212fc3b284e510022a6c654806712e225bc02188d5004a110c223844d12061adc3f687f3013e238c5bb8a71122e2ba204fc7ed0fe621643b2804d029614640ee809d08ca08ac48b85f5050627c40368a2d15c22b0431e855702b2038204ec1dd0a3201346df8a77135203bc29c85e115ba2b946048a131462082c143828303420914120808f82b2478a02ac5190d7a077434f40258eca21642718a9d15362a7c5508c091aee37646548caf1aca33244b8802512dd010e0218016804b1d9442c804d004a227c04780550a3617842f485770afe16340ac8c5304b9015628a852d10b21d94026882915d203bc5bb8cb311c62bbc1ef83e300a9023e8d688d701de20a2012c76510b21fcc3f68025196607440ac808f20b6083c0ee8fe4811f1a342a3880f0bc1019e152814b022e32aa02cca7707ca2bbc5c684ed0b2a2fac288403f982e20a2006c05f002e002c25f814b001a049c0218bdf08ba158a006c0390eca2164005848d0932013400684470b0e2c8c1f28b9316e62e040778a51067a00fc4538b6916ba2d845188ca91aca25c44b791ad00aa238c3ce891e807f36fc42c800b0fe61fb47ea8051117e145429c8b5f16ba332438a88151bb232a448a85e112e214647fc400d893212343b2885900164b5c273803f0fda003454d851512e225bc6bb8fd51ae22e3c4f24057837e0a4a02ac577045a1d9402680ef1ece0a0c0ac8d71182e146c27892dd0bc101362b2906502a60162022c0ef1efe28445608b3f0066305a021c039024e1ccc02e873d013e074c7c092bf0f2100fe3b28859091a126401f889f16be2da45ae8b611856284c5188dd919523594832897100861a34361804d0f3235c40228286809b12642468765009a1e7428d85f90bc215dc577404d9ae216ac022c28302b2092c12385d480871d9459f905b182e2c8c0ed88db008900fe24c848d0eca216400587f30fda00344b8896f1ae2010c01f8045808a28a45158c2b195e083c106807704a209342ea4045850e0a0c0ac824b0486091c2ea820d14262b62021c68d0a9a151c36185ad0bc22b745728c2b1462142c1238282807f126424687650ca2146446d8b2307ca2e345f585e115ca284c518905b041e4194073400d8fda1fcc5d58ba7142628c45709065004a3dfc65985470d7a0032012c54b01de1784010c53913e1006e1538140801f019428084f314a213b42bb8a7c801700fc24f80bb0036002c2bd8591007e003c25e802110d6127c41c802500862a7454d8e9119b23764390825f1262348445a875f0a3217ba021c01b00161c0c01f800f097a127c2708451019a09ea012c00b0e0600fc0078839004a2a846648da1008900960c3801b001613fc01f800f097a127c27080430886114433383d7015608f423f80f8801700fc00784bd004221ac24f8839004a006c02a804d1d22328c390825f12922534484890d00ae2a6c54f8aa119b2291c4988685136e3bbc01188bb001629b417f4057807e20e424f804d19462524486800f1d22097c02a801b0042009425e886b09c2199c2258685057a14740ad89311b2229ac0c08ae30f2a)) (q (ReplayFast.packedGroup 6 0x6400bc0010eca12fc006800b016a00e400b818104f6047c381873318e221ac0ae849d021240b43438aa901323e2c54e8a9b01960cbc1168c0919b232a412e893112de44ec8464017801a02d401c86e7001600043b284bf10b2144c21a8b5f16d22d745b08c2b149a2a946ec8ca91aca00944b8896f11aa4abc09987f902b6005c0b3816b02ca11940d8416b8de2196c57f41678a3a05647a4401780021d94012800d097e4a3c00b848b1232138426580f10ab9005e000800d251e1d9401284bf0016059437884cb0aba021407889ab182e13845c68f23002e109c1b3850a82cb000400585d5020e1d645c880170bc2144428d84ed09de3f920adc00d0ff2000442c87650a3218f434688d70bc2282c0ac859d0b42173a05ac00b00021d9425f800d016a060408f815d25622a6c6bb8cd9195233bc4358a43073e0e844b8896f02f611e40ee88112686247c5588b76823f04ac6c240b5801a114400580010eca12fc42c92b125ae2a7454d8aa10ff21fbc3fa8c091bb232a466481330dc6061c4b8896f114a235428a88d1259226942ec8b8d0a2e17842c6857f01c6005a04dc57d0aee13ca000c11f097a02d401c800101360034005875702b621844338165153a2a6c5518ca9197a395c3c486b90d7e15e445a8a7d19ca29ec0d789a9171a2dac5bb852f0fee0a448c78efd118201be0378c9682cb047c0ad886710c200043ab800d016a00e404d800b1cbe3e9c0e38123092e122c0788dbf1a4e26a45b5852f0fee0a440af86b90d7e2bbc46085790b8a2c6c3c4415f8f16367c0e2415b80021d5c08f84bd001a02d401c809b0016056c72f91d515362a8c2c7857919b232a465e897112de395c35c8aef17222dfc9a1839b065641aa0adc0010eae047c25e800d016a00e404d800b092e122c0ad8a9b154633646548cbd12e225bc72b87890d721afc2bc8aef003e2dfc19793430735056e05a80390916125c0ad80010eae047c25e800d01363e9c0e3812301e206dc55b8df31702057c0b286b90d7e2bbc0dc85790f122c9458c8b1d146229344e48ca9070625c4884934302a2055c8c14165823e12f4000809b0f163e345928b19139232a485a87d912e1057e5c080010eae047c25e800d016a00e404d87f70fe20bc43cf832f073629ac5348cbd174e395c4b886b911c5056e05a803900020556298849d23a9047e006809b0002098c085401980320032085c1790da5026e005809b016a1ba4055816e816b003400c80008137042c000815f0002144c0068451005a02d47e5869d114a280c04d89670e9d042e000800d003200e2000c00d0016063425f810b0002022422892b1011a2a7454d8a9f154230247488d77195232bc5238cc9021a03940da8cb3093a04245dd8145023e1ca4117816b1d39047e0848145001a1fdc3f8811f183a1d745774145865e149c1b9411f801a0444066811f0c6e25ba08fc7f10fee042481d8fe518a60e0a086c513191902260c68fb28003042c25f800d04ca00e43fc84512562023496b84f7153e2a84425884d10a604540448195195e291c6648307060a1a7415c879f077a0ee451d847d09aa1054589800103b24b14151410b8016018a07cc49905ad038e246893281931c0457640c183023eca024c515009101be1f0891e808b011453b4059802e413c471401f923e464487e401d863a2bc2006c00d099a00740a3803710d61d940ae801f02c61184192826b05720e8489c8a6b03ae32f46fb8222803f003400e803702ba1d94435801f099a09ac016811f0f1611345928b19146227246548a431cde038a01bc14702f2361200fc039006e00740a3800d00b21d5c016878b164a2c7c58c8a3115c232a41328029040e05746778a43021638ac2f48479003d017e066905b02224d1c24684991fe1016600e826a806f0adc00ec00b006e01640af801d001a017c289805902be187c46a86e708c2240a00ec7650039017e01c8059806e003442d84cd0016016428980c10e6601bc39a88a500be11345b48b5d16c21d940ae8a31139232a46b29147050e39bc1d08d7103fe07ec4fa40c18eae00b497d406f806e002c0994059806e003442d84cd00b201bc3ab802d0cca04343c592fb0fda1fcc5928b190a2a1e7c5528ca90b0e461472f406f90b61334005873303de089c02f876502ba33bc5168d77145e2b846648a6915362ea43798da103fa139c4b7852d08ee0c0a02cc037001a216c0278757005a19943c592fb163214b428a8ca900dd013e0938197019100de006885b009e00e4006885b006e013e289805a806f003442d800b006e1d5c3b287630eba013c07c844d088e016445385ed16be2d842468b231aca161c55b8aef16e61b0c2ca81a509da19bc5e88799117d016607c8447089a216c266800b0fda1fcc0aa81450a2a0c745af8b6918562a94272848d018201645bb81f0828b1fcc3f689f10f3e2bbc2c38595034a123411591f881f3133427384f7153a2a7c5508c09195e332418e89f115de32cc07780f304dd013e0c686e3009d00de006885b099a002c07c84430242056c3f687f3006e00b497d86eb0a2a05120adc00b001a03e42218121088e113442d84cd114e17b45b48b5d16c212345918a31139232a46b28dbf019a04446908c4300660a0c36186bd247500de005800d01f2110c09087ed0fe600dc46a8ca482ab) (ReplayFast.packedGroup 6 0x3c04c84de833b042424e84b1092247dc26f40b98fe61fb4084849d0a2606745068a9d09be12dc05c8df30346019c0c58a2115aa00820cece9118561c3c067416d8a26229465b8e66807b0004011844302da00f4051416d800200ec020403d8002111c0118035093a00f43b6818d022a22343098575033a1c0c0b6419d8212144c2798ad9185628945308b5f20f612441ba8487114500f62268447007a136c011803502121274289809f0afa16540ce88a316be2da45b08c091d2228c46b28373035208ac198816704a906a6223844d0b0e29dc3298761235a0134077419d8002008c01a809f0b2a15f42268447007a136c24e87ed0fe602740b5c4650db2301a04ec447089a161c32986bd0139027e2238109093a144c06388a316be30247488c2b0922027a063c447089a042424e85130fda1fcc05c8a3b0b0e08ac248916714420a8456a8238817300040848b810f3e23843878ad915a6289402a8e9c807b000401180350212127428988a516be2da45ae8b6118123a446158aa51bb20dd41b992af062211bc25692ed170201a40388a530afa165432980550ec22384063879d068500d6000816902de2ffc2678345124a122405c8c6f18c608ec62340239336067424f870b16d22a94274800102d600f40a58027033a110c011901f0002266c3858b611aca2d746ec8b69154a2d7c748849f08520c4416a80df17262e042588a77006a002402a876111c2031c3f680ef235900d6000899b0e162d746ec8b5f1946127c2148949006a06a43ac416b833a10a44cd80a716be229202ec16b00b906a60ac851d12d21c9c49041a784b209b4104419d82d2045c4444199a4962ffa0c7c00501e6173a010c7f30fda063c2a880ef004214420c7cf7f0d7a16c40798cb31efe16b42a6851080ab1d8402a418b800a03cc12e8deb0b9d062627f84a1129a085493c8f1a830b09d413885aa82f703bc4f8417389fe32cc0b98f7f041e023c07981dd0e8105ce35e854d101e14420b7c16902960c9c0b5c0b9029905a600082a705520a940a08c370825059e0fb8894813b1d8404e41658416097412c81d9020a2cba0adc5510a9a3dfa04cc2710c79006e000814b0dc6061c00380ad0582006c1018c588037000404c804f015a061c0a5815b0ed63e0c02585050a060c84192801b028230dc1bd830e82b7061c3c781318cf216ca088c0011e0a1cac7c1907881cf00040c386e51f2e079a060c63d15dd02d6393863d211e1c4c2f240b19e0a1b3c65d40a78002127c084856681330004056818702ea039c0b440638e5e2d7a000c0010132029c425895d12be26544c881811842047c08e814710d6039403180170181029e0538001016a26544c88181097e1d940ad80b102221b9c13d8e8d0f2a1c0c3998c71093a0424098844309be059454e806d18123c1c10e41318d561b9c6439113026105960008991132a029c05a84bf0eca056c058811104f61ccc38181090302047c0ae849d1f1608b463886871552013426f8a9d15362a7c7488cd91bb2291c0a284c912620e8414e91bb1dde0afc3fb81b28223060408f80170e661b640e7401788a2127408484df153a2a6c54f8e911aee291c0aa8145002d02c600089950302264437180b104f607a43ca86a918e102c60ad8001132226540538181023e057405a81330eca2aa4084849d097e114426f8a9d153630247488d7719b2376408880cd1ece0a1c26483a11dde077415f83751d3a14bc2ca80b082b700044ca80dc81b71b8c0c38bf30f2a31c435580da816b00044ca826a814f000404c80b5132a264407280c1036a099424e810908a212f426f8a9d15362a7c7488d77195e291c0a28063011a32cc0aa80170ec61d7457788b5045e1fdc0534017811a04440668017228105560d083828197023422881db1eae1ca46da82090d7a1fc40a8815703421bea05ac099000226540a38d9a8133265c000406f86de0db429380598a5e1d6460e401f8a86142a00cca4d13920bf41ad839a802f1fdc3f889cc801b146435c855a801711440168d2e80030004006800b097e1d9400b80190072063c00f886b10be219415a805901322a7454d8aa3195232f44248e57035e1afc5778b9116e22dfc60e852f231e23041ef806e8133003400084bf0eca005c00c8039003e217c432818f001621ac15a805909ca071c09184e7092e122c0788df316e61e7c29787f7052213bc0af86bf15de23044248cbd15e9016690686b9164a2c7c6978aa51582112c22280f109ca07148c4401f8132005c0008765097e007c05a805915362a8c6ec8ca9197a00944b788491cae1afc3298a1b2096007c000801700b22a8c65e8849016a395c35f8653141212fc54d8ca91be235dc00c8765049e0a0c0ac934880b302d400f800d003200e400b8001038e016458c88490c5e395a02cc00d003200e400b8123097e139424584971be62e045c980b5003e00043b2800b1bb232a46f8805912dd02d600f8019002e00040068039031e1d9425f82b502fe05740f485170bd22b9451889c9154a290c6da893121aa071a00fc019002e00040068039031e1d9425f800b0c9a194405a920d0a321ae45928b1f163234bc5528ae11952112c27285e11be225bc2458539003d02d615a817f02ba07a428b85e915ca37645188b1914861a3c3c54099803200e40aa80168033)))) (q (q (q (ReplayFast.packedGroup 6 0x3e0c6f192b48043007c084849d0a26000c25d805b1336008426f8a9d15362a847488c2b1bb233240a288a313e21fb43f982cf02ba18f42d885950e21008600f80030a26016c4cd8109093a12ec0108089088e0134115832b1e5a008c52c8a5f1d2205440ab8cd914462d7c1cd8255114606843f68b88809b007c001851300b6266c0108089088e1134084849d0976161c53b8dbf159a01340a88157182e13c40308c091d2230ac83d81450a1615f42c44061947e144c5328b5f11461fb47ea82cb22690136000801f0006144c02d899b004202242c38b17088e11346df8a770212127425d80491faa228c5af8b6916c230247488c2b142628c46b2825f06ea03bc03480f70afa194c3b386bd03ba30ca010c443003e000c289805b1336042424e84bb02ba008c01086e702c60894111819f03ae01346048e9104ba0dd438183f30696030a026c0010dce28a4521874523524792024d00722de0512010c51302ba008c24e809f0afa1654010402382123cb48b78e6e804312ec0118ae7138e06a200fc001000612ec01c8197003e00843718187000e02b409082c1180e1a6403084ab124a1cac01ec8c712a9008600184bb003e0b3c01e803909760574010852d0a2a01241f183e1091a137c54e8a9b1812056c6ec816b21c1012601085150a5a057401c84bb009212640478ae515be2b8451889c9073e0e8405b82c70fb636fc6938df300aa294c5b58341117e013438a875b0ca5023e28a852d02ba00e431e808f01321fb428d85e50b1602745338d650aaa1564361808300ee1c4a04ec39f013a0e8204cc9a90179023e0ae8a2914ca0e7c1d0809d016d01260ae84bb09be2a7454d8a9f181235dc66c8dd9195e0e7c1d087270c7a012428d82c90bca16342bf8d68809314542968829016e2ba457783df147a1b0c04782ca8043057401c84bb00420f8c1f0822b091a137c54d8a9f154235dc66c8dd9195e332413f839f0e4e18f445181d901aa1fb482d81de8043057401c84bb013230ac0108ae716d22d7451889c9154a37641cf83a109be1c9c31e8499009202740d780b50a02142c2ca92d920ad02d608280f3048e031413f409d858e146c6df85e514a6415a024c53912d20cec28e84cb0139008601c80991856057425d87ed0fe6012426f8499016a2b945098a3113920e7c1d080b7067614e4010824b04a609fc28584f1018902d63f987ed185602d47ea80bd817a2dbc45f40b58a7225a42a1809d8a22094c28540498fe6057454d8a9f19b23764657839f0e4e18f406a808f20b6012496d80b50b2a1ab2024c15d009102660ae84bb141a28a45328a9d15ba2d7c1cf84df0e4e18f445184990fda1fcc06a80b7009325a419d854b1efd00f600184bb003e0b3c01c8447089a000c25d801f009214b428a803d1b7e3f5404c403d82ba111c22684bb045600f4604815b0a3605ac2f28ae515be28c44e48d65234e09fc1d08c410ec21d6c04e416b8b1a15fc071415b8002057460e89a916de2df445f88e1017a2b9456f8ae11462015438a8e3d234d02f660e87270c7a1c440d786c30b2a48c201ec15d1452299455e8add007a09fc1d08c410e4e18f404ec1d903f6132c3ee40998002057401c844d0976161c5c98b730f3e247445f851b013202742be85950b1a4b7c0d4409d889a111c6df8a5314ee057425d809d15ca2b7c57089c91aca1c541cf81a920ae1d6c8e3409d8e4e18f42f28aef0b161b0c918409994ca2b74181839e8093000c0ae8039088e113425d804909ba123459188a51b7e2d7c5b48b5d14a630ac4e48dd9073e1c9c31e8aef0b2a01c627685110a72415a024c00302ba00e4223844d097601245738b5f16d22d745b08c09146227246ec8d6507421c9c31e80710352194c1158c41137209fc0ec81fb09960c4a038c6c30b2a069459f8033242901260008003007212ec00f816b004500f65148a6504fe0e7c88f81d906724a1a011c7f30fda0574223844d0976161c6df879f147e14e40118c2b007a15f42ca809c807b1fcc3f685870f3e14e4226844714ee057425d80490a22041407984ed182e1c4404e8ae50eb628c4066402394ca2b741d090610bc9007e4cd842925ed000e0008023005e0004011801f00061184051401f800200f401180350dc6301c0b6892501b231d2001c001007a008c01a8109093a144c0a5800300e205d42568c59099e137c464845d153a2a847488cc906ea228c14590e9064e024c5374003893a144c04c857d0b2a000c4518b5f16d22d747488c2b154a376426f80b902b6007c13a82710a3617a205cc49d02120dcc23783750f360a6437e92ed160e494a00fc18502b5000e084849d0a261fb43f9800307c60f84258822b09be2a74748888b06e60ccc51940038fe61fb4084849d0a2602f426f84b7003e30247488c2b06ea0dcc05c8003000a08a40a9833502b62b9405a40b981724414508853915c2142c0c28dcb04a9007e3f987ed0212144c5068add030a056c56c819d000600140a98565016a007c4b4419d830a12dc084849d01720dcc52f8a2304aa068c0d092ed14ee34840ac871082b7042424e8a2514c209541ba81a30342425497640bd82122a7454f8e91185632bc1b980b904522c1c05e83ae8173441429c815b0a150266084849d0a26067405c88a316be2da45ae8c091d2230ac5528dd904b6) (ReplayFast.packedGroup 6 0x4c57781af03fe29dc2ac822b0077176c141403380020292013c49d0a26006c7488c2b004e22a45b48aa5255e0c4405c879e804f000424e81090a26006c74883730b2a15f43f98fd50f3e423c5be88b514ae0c4435e81dd0ec22a6c6bb8a8d01ae23840a983e32209006e54e8b5f062222a43f9879e800f000400a800310ba00d424e81090a2600ec00d86e3030e001c05682c101b213ac36586d100960a2c11f401b8002000c01d889b002a217401a849d0a262154427884b003628a454e8abd006612b426d84b1096e058402087450c9a194401391ac8067127426f9195088e010435e81dd0ec200cc59f8b2f050501060848e9d1bd616c201dc0150006217401a849d0212144c42a884f00821b8c0c3803b058213a427588271539010624e851300362a745af84e9018e22a200dc1090a2630247488c2b09221c6c06740158002000c42582db00060054000884f09fe10a44cd84a11f5a2a745508c09194633244a689490d3a02545c78b6f1e3609641168358802b000c42e84ff0852266c2508015014e2a745af84e91152031c01d4015800212844cd800310aa213c42e84ff0852006c36c80410e8a3e0c32c8015008a13a454d8aa11aee3324027817b1151011603b8083089a111c1008b2f031647e469092ec804f01dc0418a0d1452013c4db80270089013e1148153031607d4140404595da4b1c02240278d7a194a00ac4a11336215427f8429002a13a454e8a9f154230246158ca3195e33244a6894911520d2445d83e102e5005600084a113362154427885d09fe10a4425844d088e009c4548b5f16c2328c6b28949235a005448992810aee128427f8c091856328c12c851109de0622020c6d90006217400d8855109e212c00084a1133613fc214804111521fcc3cf8311153a328c4a68949116e241c4828a87099e2ffa020c0010942266c27f842916be2da46518aa512920df46444027800205a44cd814b08523f542fd81171b7e23a46558de080431c7459f84ef067d005600091ad01ee13fc00981af0ab2174c2ed85dd0a222b6456a8a2514622e6c21192811291004e8d681ec801f093410440038002003c0c080210eda41e4000800f004206d425d876d03020284011849d0212000c22884df153a2a6c54f8c091d2233646578a471aca0514009804101961b643c7870318e21a1c74e4013893a042422884bb09be2a747488145153633646048a9f107213fc71980130c223cbc390905904ba0a4453681a51d1e2bb40ab8015182e1a1460e88dd13a10086000800f03020284011849d0212000c01086e704f604443ca870310721d143b58f830cb219ec33e8027097605747c58229007a110c26f8a9d153630247488cd904ba1c8430889311bf900f600088ff11d2358a013c001001e060478f40218002003c0c080a100461274084800308a2008403d811f011a12ec0ae84df153a2a6c54f8e9119b2291c0aa8145009e39bc3fb91c88047000481140218142127c41c845109fe04249a6811f0976057426f8a9d1536302466c806704b624c46da8b2e801f000401386e7001e1db40c68794801f000401386e7001e0fa400080270072144c4cd88a516d22a945af8ca3093e003c01184e9095a110c01080010dce3c143c8876b1f061c940e181770e79003e01380390a26000c084849d007a039c3fc88a316be2da46048e91185627243909181009e016c3818c7109221a1c007405b8002000c01380390a2600f407387f911462da44e4849d02122d7c74891810e42013c615809b024a2d746ec8aa518121b9c3c88f830cb2231c4828443144e137c23284b7039629dc0ac80c0807b0004289899b114a016c0314027804e00f4072404d83820922013c00308a200f40138513009a1ccc09987f9011a228c5b48b5d16c2284c52689c91bb235942278307060a03dc8d68291051e052402786d9069600942f0851d169a34840de8ef6809f12ec787404d8a26266c24f804c804f000401e86d9004e1ccc024c7911fbe3e0a013c03d000611444cd84290092229425b84bb16d22d745b08195004e284c5528dd91aca1fe40468e991f5a03dc8d6828b0226022c329819f0e4e09dc104403d80020184001804f00d21dac7c1897d18e200f2034c00100c2000c02786d900d2320c216808708c625e409c40698002240c6f18979026d0186001804f00c2320c03440718eb608b42bb870080d3000436c80690ed63e0c63888c7012e23ea034c0010db2021c49180711bc631c403440718002277c47d88c51192231c3d383ed0cae1f8421886b480d3000449188e518ae1e9a030c0010db2240c1558de3017d013e4cd84290942013628388a480431c0c65d8949120e31ba001c00304d5007e00084610099000e0008021003e000c25d8023005d013637381630dc23e0c3d140239336037a010c01f024e00840c6819a8043007c026802308520082026c001003e000c25d802f0093266c965870a8043000c0ae801f009e00e425d844d088e008c4cd870b00422d7c5b48b5d091e044c61589c91bb236fc1cf87270c7a294c329800900e1008e000802e8043266c65c870a803f000401086e3030e0b0400f8041026204ea00fc021003e042424e8513000612ec0ae805b0092266c011844309be2a7454d8aa11d22336466483750742338445140238002061c37186dd1206)) (q (ReplayFast.packedGroup 6 0x1c0c00186e700261e54434815d0e8a1dac7c18f8b0cb219ec33e8229007a110c26f8a9d153630247488d7704ba18443908eab0789005e0008005030202c2004c0050302008c00b8009059d005e000800f002a00140c080090236000c03d88690212127422884bb09be2a747488145153e32bc6158017011a175c3b0875b19661bf45964009800a06040118001001e127c41c80150976000c08484ff00361ce49a6801f08a2137c54e8a9b153e30247488d771c66019c12e8e51028a0dcc1ba81a515da0e341c98291050e1a5427d869313a2002453b401f89fe20e4254934d0212057443488630976114426f8a9d153630247488d771c66019c12e8e5106e60dd41e28ff3034a2bb41c682910d2a273a00dc00504d5005600281810006212c0958c20801f0374002c0050006003c42e8013800206343b69078801f000400980050dce003c399801b0f22289c7c188c71f45003e0098005003e008c0c387f90006039442a884f001e144c4cd849f021a2d7c5b48b611d222a9400a84e10962009c8c0829109de03d41b78aeb068622ec52992ec804f12c424f89a925da0a34308836f01ea441200ac00f0a26001424f8013003e008c0c3899b021a2d7c748872116c235945ae8dd916d2293465187f901ca000c42a884f088a03c400a9181052213bc07a8301169a156200ac0f1088a112c24f8721183a2a444d48b0316d636fc00a81590a3a4a3c2ac865d0d8e230c3b0894d004316742f140158eb2305c198837280270004002800f0dce004c0c380e703ce1e5410b80a70ed63e0c54e867b0cfa399c221803c802700040098005001e000c42580150036117c5138c59124a318c2f5806a8037000400280a2802b266c0538b5f0219004e00080050dce003c230816305be08940cf80a3093a042428984ff1336029c12e8a9d16be288473392af14ba105a007c0050071002612e825b034209a2003c105008d001600080050046061c0038009001e1ccc36c8048801f266c24f8507021900260008007000a000c072885d0046061c09381950436114404687f90852266c6468b69149a0c1c14589fa800f0004002800301ca2174011818710aa213c003802f0002266c24f800f0b2215ec00984c516d22d84552831105aa2e0400488e100a9004e00085131336127c00d8ca30fe63f543cf908f171e2dbc5be88b506221af40ee876115362a7c5468caf11c20f8c03f89211289003e00085131336127c00d8ca31856252400784c516d22a9418884e517261e7c25884ef12f62482007c49f0a26266c00d8ca3129230ac74887f313e22694548879f14a228cc1888a9f154232bc664800f0dee004c1b9847700c9004e07a875901de4bba007c44d0b0e11dc021400782d20172002c015059e001c00a8003001e144c084849d0022001406d4011845a15f404d8deb04b5003e00a80db0002001c00a800310ba003c3818c10800b11443fc808d00662154427885d000a30ac008889910522eec577401188a202340198011008a2a7c56284df1426293425884b7002625445774013983a0a5453b4011811a291c6b28307235a01140798026800b02342288a45153a2af4182830709be46b401384b715de0014166400f800211443fc808d006621740ca8855109e00442468499001e22642968095171e4bb448e92b1153a2a7c657807106fd003e000885d032a004424c848d08a2213c0098c2b001e1d6c11685770e02144448e84ef012a2e3a007c7f9011a00cc42a884f10ba00d45628a13149a0dfc182871b1b32003a009c499091a02343fc845110aa213c42e8a0d1452291455e8b5f060a0c1c646817d1b32136427782090ab2090c01d4011811a1fe42288855109e21744258013113200446048c2b004212c425b804b031e0102025c00118121d6c116857704b21c040d190fd123901060198035158a284c0d38f7f03461af44ee4035a35a06bc0ea8510806732cc07080f68043213c42a8013113202343fc845109be2a6c54f8d77195e291c6b28cb3060e46b42d8810501e6009c3ad822d0aee096414181f90041009e0d785bd170d00460468451141a291454e8abd15ba32cc18284df235a0ae425684b1096e0ef409e81410022009c2d88ad9144a03e4912825a804f03cc5a685590b4206bc3ad85e2802702343fc84511f5a2eec54e8a9f154230246578a47199232cc1838c8d0d3a20a43cf8aef147608b412d8259020a068c3b44007802a0b3c00a800310ba213c42a80350a26042424e80070e0615f42ca8033004e226c0208c091d2230ac1b98013096202e404a910525da08a40764013893a04240098a9b153e35dc6b28045010601dc075825503ea177a022d1ad035e07aa009c49d0212137c8ca84470026020c03b820122f1004e24e81090026161c18a804480270424115833104aa08140b392e10025011600084470b0e01145c086531576238435e922280830004001885d109e215400a8035000e1c0c0198027113616542be849d0212144c4258abd008212b425884b702c21d14022808300ee012c277804f0d7a100a027caef0e2629dc37e829915b229841ba404b800221544279229012a423c5778b7d0d7a07744708a82808b46b457781af183a29dc2ac82990ba60dd47a286fc80832a74514849d09be46542238041010601dc0fd8b2f0bbd010655e8a29235a) (ReplayFast.packedGroup 6 0x2a9466480091f5a0b547d388a509163c8c7ee8759105d006e001800700161d2c00987f5133e00b43c6858f003a006c0e6401d80060004003802d133e1e343818017000a0054210400b8002000c00b845100261fd43f787f9000a267c289802d0f16002c97d8b1b164a12dc25d8e911856284c5528fdd00123eb4405880d1e462ab43ac8371051e1b5200bc00300261fd43f78005133e1d54191800b164a2c7c25884b7154a332402884971f5900560018537093e04fa003c0010006004c0028509133e144c0168007002a005c069801b0e7e1eb43d7801d0e961d440118b1b164a30ac5528fa7003e2bbc2c7866f01521402011c0010006007400980050a26267c0168007002a142400b80d300361cfc3d4878d0e0622cc9328818803f001416a8f231cbd0076001800100260014289899f005a001c00a8509002e034c00d873f0f52229442584bb1a5e110c20f86dd119236ba00dc003000a00b45b48b67154a32f416a8e5f0f163c8c3a88840802f000c000875525f6212c42e884f0f962efc3d4801717fe133c70c4017800600040a580ad064a107c16988c90f4e31644918770802b000c4cf85130a6e127c3c68b1b163e328c664894d13a622943d6812e8027000c002899f0a2600b42628ce7193e2da45b3858f0af21d445528cbd1082194c16a801c800f000c002899f0a261fcc00b8b25163e2a9466488a5000e397c7d389f90916161a003c00100060014289899f002e2c7c66488a5164a2a9416a8a13163630ac58c87ed0fe6004c00385091fba202440580150e0639b4288801b0d0e13b43a58aef0ca6007679183108037000c6158005133e144c0168511106a13b4278855101ea006c49a820f04da032200dc003000a03d4016844d0152082c0ec8aed0eb22a3c11a8a76802f000c3f687f30026001c002899f0a2600b43c6878b0e06163c2bc8751116a28fc4d4801509760c7400d832f16d22724552900707360b540ab82ca802b00042104013800600144cf8513005a1d541918c9f25f62c943f987ed109e2a943cf82d50622122c41b4007800600144cf8513005a14dc24f878d19ce1f7c5928b1f0fda2a946648311055a1e7a002c0030002001c002802d002604746c28265056e17dc2288755011a12ec0ae8015024e27ec880828b0e0604a45928b1f142628c45268aa515c22b041088cef05fa137c37981c507f611ac7b24015800612ec01685310f0a2c945098a31154a017c26f4013800600040028451133e004c0938015002e060c00e8b25154a139c7d384ad032a22341248191044100760008003002a005c0c180070026049c4cf8005005a1e343c587030b1e15e43a28c571ff62ca425692b11542332434e81cd032a3b5408a88170f4d005e0018013133e00142288007005a1d54191800b164a2c7c25884b714262a945708cc900123eb434e8fcd08760fec106821103ba09dc0408017114a009401f4017909e48a46c581f3182d00560018001000e004c4cf800508a200b45f78395095a12ec191878b111a1dcc3a2812d1651004e001899f000a1144016853112c224d409f878d032a12c425b8499163e0e54664827d0d3a3f340284009800600b403a91fe800f000c004811d000a11444ce8537005a3614132817f005204a43aa808d16362c9458f815f181230ac5098aa515823d5c108820f015e29dc0ee81d91be636fc0db80071e6215743f889a90c3214e42884007800614dc25080070e810026001800508a2267429b802d0852002409f878d126a339c0ca84a1091e126c58f8395095a12dc97687ef0fea049c6f98cc913524cf402887ff109604540c181910d4e0132002c015032e004c01b8017024e0014056818301f63b040d64005800600040098005032e005401b8017024e2f7c7fd92651956342473690df1e01006e001885110ae1e343c5858f0af21d4457788b50e3227c455a88a9138e2f4200bc003133e12ec01685310dd61e344b0827d091a126458f84470fbe161c6df8cc913f20072009c001032e0054009812701fe000c0ae84bb133e0c8c59289c9053e0ca40fe401380061d5400a815d032e12ec01685310f0a2c9458f8a3115c22b040668f9b0de6005c61e801302fd005e001815d0eaa00b42988785163e2b843798cc9164a2a944e48a310976267c42e8e5f1ba607f445288a70fa214b40684015800a000c0008169032e05bc5ff84cf124a0d1488d8c79186e1dc40594005800614dc0cb802d000a12ec0048d8504ca48fc0bf812902ba2c9458f8a3115c22b040668f9b0de6004e457800f80060004016884b1a821c9c2f480250f52132c28d8c1d204203bc2ae40098006000429b802d13321e3458f8cc9164a2a9458d8ca3185610a425d88a5126a339c16a831d0ef6215c2268dbf1be626a45c982b11242043a002c19702d20014093800900e60c9c1a3814c8013049c0b481970331001600086910002000c4ce84a1005a02ec0818b1b194614dc214894d116e25244838b25154a284c6048169032e00140c18115111a02cc2098fd704ae0fbc22e806d0126053408c81910a7612b427188fd088e26040b2861701522502002c0030002128429b899d005a02ec0818b1b194610a44a4890702d2065c2db80ad0642045c08083b307621dc2001c0010036003c00480170212005400281810222127c41c84bb1e0a))) (q (q (ReplayFast.packedGroup 6 0x6c00588b51a7e004c6b3852f005d00360028003003a004425d815d003603c4222844b006a3e7c195800d05e20e62012c0030022006c3aa8015003a007c0108e910976057472f84df0f0203c4019832b004a1464013836d05da0bdc1cc881f0019009e2cf859b1aa1009600185790b1e12ec0ae8755003622d40128027028a0dcc38385a51352423c0164027803603d408380268067000c008801b0eaa005400e84bb09be03c400f8e5f0f023d1c98c80211d2215e42c7815d001629dc6df80351b022bbc5168519148633bc0f182370eb20cb412f814506da1c1c2d282f7135200b64348d4e8043001400185790b1e12ec0ae8755003628a45328a9d157a2b745218e5f2632137c7a38f9f0f0203c428c80210aad007e001801100361d5400a801d0976057400f8e9100662c9458f89c9154a4c6426f8f4701e200d4195802d1cdd00d60018ac115c20074008815d0eaa006c6df8df300262dcc29787f70522071457988c10b8900ce00180050022006c3aa8015003a007c61584bb02ba002c87887850d7e00cc54d8d7719b237645218cef0de600d42bb860907c60f847cf40358036178c2a0851d0a36143c02c85108067000c00087550f0a1adc00880150016499425d8da909bd00b66b3839910d20bb40374027800612ec0ae87550036194c45a89b7057a359c5338a6b148e2b8c18082910025007e0018005097605743aa801b1452299454e8add1636290c67793191e8e43c43c286bf1b463e7a00ec001000a001c005926508c2007a00ac0030a6e26743c48cbf1cbd002e001800500361274003801102ba12ec16c816308c2051c19282b90016137c54d8cd90efa0e82005c003000a006c084849d0a62004416c8461000e051c0b183270016352410c801504ba12ec3aa815d1f1608ac1fa877d0185005600180050036127416c81630eaa14c450e8c091aee2c6c521878503ae2de2008c001000e0052005c0030002006c084849d0a62267441c894700222c6c6048c2b1946097407187430e1e1abc4a682150cda1724490800b1185006e002803880271bcc6478012800f000c002899f0072144c00d802d003a14dc2bc8755004e21740ae83f7000d009e00280010dd21ecc00280030002129437484cf25120d3200ec003133e00a40018005005a007401c8513133e2c6c5928b1f1d222a9466488a523ae3f34425885d109e001400180010dd200e401384a50f66133c3b840278f3e009c809402d800a000c00e8039133e04345b48b67154a32f4016858f0af2048c9068aef1e4613a4018c4e5089612c453b402d800600144cf8039003a04345b38cbd0053414c001401d800a000c00d80390a26267c0b18461003a1ba41128755004621740ae84bb02e1008e002814b00ae3dc40c9401d800a000c00d816308c200e4289899f0b6e00c442e88a516d228c480e80050006088c0eb87551485006e00180050a1200e200bccb70219004e2f486f3154d001e0018513133e4bf2002c001000e0014007ccc702f222b2004c415240100160018001001e001c00b84bb000a1d540ae801b02fe00742c78579002622d4004852f0b1a22b4425802319a1004e00180010036003c009801d0a62499446883da8013000c0008017005a00140078451001233b400e85790b1e05743aa84bb14f622d45778b77005e3c8c0ed82bb148644e45158869006500260018009003a14c42c7801702ba003c2288005097600b401a81dd1f3600a45148a2b1aee020403a82f91d2232bc54d8371041a46541968d16806b000c00e85790b1e1d540078451000a005c25d88b515de00d479184df005e2a6c6bb80cc806b000c000801d0b1e15e453d8b77002e05743aa800f08a212ec0ed82bb148644e451587cb0067237c4e8402f89be2a74748825f0e423482004c003003a15e4298858f0eaa003c2288005002e12ec01680f5020e2bb45218a2b1aee32bc54d8009041a465468b401d8006005c0ae8755001e114400284bb005a1e1458d8b25163e30ac5098a3113922a945708009050a0a1c8ca84df0de6076c24e848b1e4636043ac801d0a5e0d8c7b28398803b1bfc001401b8006005c0ae8755001e114400284bb005a023400d858f0af200740148aef004a33ac79184df153a2a7c7488a47028a08ba012c7f70fe20092014c003001e114400b84bb005a07747cd8a0f041d009600185790b1e2bbc45a8c1d0de6218c011cae513920b1200dc003001e023400b815d0eaa114400284bb005a1e1458d8b25163e30ac5098a31149a2a945708ac1001208441428f9b232a137c37981c50482175424583691eca0bf2007c001000e051c92180030002001c0a38005005a009400d88391b0a003c09487030045003e0018005004a006c0038147115e149c00b815d247e12ec5928b1f14622b8456080cd1f36003a012c007028e04d200dc0010006005c0038147247e006c3818537004714c493290df0002007e0a3910b11f9007600185790b1e057400280f5020e167c5768a43145a2b842f1851d1361006e001815d000a12ec016878516362c946158a3113922a9414380cd1f3646540ed85d501ea041c94a917f207d005e0008007002b21f409588ae8027000c002899d0029002e5c28b6a800f00040018013000a267c28980070fde1fd4228801700161d4400d8b1b164a2c7c7488c2b1426) (ReplayFast.packedGroup 5 0x46a2024c00700023fea023c0070002331a022c001000e2232021c00508c101060028a26807f0014048403d800a2ee201dc005015500e60038182806f001c0bc4035800a058a019c007022900c635f8002805f163c001402d8af2000a014c6b90005009e3a88002804b1d2c001402380022492010c5370005007e2988002803b2fec0014019933e000a009c7890005003e18e8fd5098900360028007000200e40068e5f15423324009800f2472005e00183d70a12001c118400f800a001c000800d0072397c5508cc9002604340074015800e000400740138006001c00280090d6e00e40b180370a120c7426287890e961d440098183053615c2009c0030d7e183a006c0010006001c00280090d6e223408a80390f121d143a5875100160044006850903060a6c30a400d80061afc577801700190046003810a801b13a409180308017001c00180050072058c23080370a12008c11240098f1a000a003c001000a0044003800b0036003424f9265003e000c000801b001a127c00e84970916004425d815d0eaa0054381858f00320024008801b1be636fc5b988c1004e004c57289c9058a218c6474019800615e400d8497091612ec0ae8755001628a45328add148633bc01085190031008600185790b1e0e2c69f8fa8802b000c00d800d091600440ae87550016005432890930a322c9458f8a3115c2290c67780198bc607942b280531e4500560018011001a006c24f801d0916125c00a8021185600940ae8755003201e404287130e2e153c2a290990f0900660018011001a006c24f801d0916125c00a80211856009425d815d0eaa006443684f109de00a45728dd9146229344e48b1919de3a3c3c2823310c615348a04029800600042bb815d0eaa1bcc00987270bc62e3c434851d123a44f4380401980060014008800d0036127c00e848b092e00540108c2b004a12ec0ae8755001622d46728aef13e62dac79181b911820aec013801315ca2b7c5188019070633bc68e886310d244f2013c52f0fee0a442e240258006006c24b848b02ba1d54005864f0d7e13b43c28717164a2c7c2b28a3115c22b046778237142a285c8af8013010a0712010c00302ba1d5400d800b1452291456e8b1b19de1bcc87887850d7e18242f185470a92439a00ac01b093e007424b848b09ba03c42228029163600d458f400d8006000400287550022001c005801524ca003400fc0ab0dd205fc46892c903c20acc255400d8006004400d8755002a00740ae801f0b1e15e40108e91004a2a6c54f8aa11aee33646ec8d65148633bc00680270a3218f40f285e310d216342cf83c4804f000c25d815d0eaa)) (q (ReplayFast.packedGroup 4 0x231402c8041009a012c32b400180060054006800b0002006c00480070022018402887f9021a017c5b48aa5024600747918aef004e00a402940118036000c00a8009002e04345b48aa51f4e014402f400f8086015a006c0150a26006a000c02f0001002e0168000801300840004007803e0002002c70300030004001c019002900060008b1b164a2c7c5528cc91d22006c00280090006002c01c803b179a001a001c01b00060042005c033001600dc095814301fa00fc0c9400b8066144c00e810d09ca015407484168013006c24f849d00a20044005810d00c1001600d8e5f1f4e40b424f84430009000600d800d0012127c24e848b092e1adc00080110016004c28980610d12009464680310ca62da46f98aa50245000600d800d093a002435b8001007200ec003c05d1fe9000600d800d093e002435b849709161274027803100261d1401288b50ca637cc20a800715423324007804700b6001426984810001001e20a8fa70246110c01a803d07da008c7328006800300040a74007800e000403e4005800200140154061800a001c000842a80bf001c00088ea80bb0014003829a80b700140008007137d01660008fa2800714240014057800a000480f4055800a0982029cc9f00050146002901c809f424c001404d800a1b82025c001000a) (ReplayFast.packedGroup 1 0x2b84430002001c001800525ae0052000c4bb008a0002003c84b0001001600280150ff2003a000c001001d001601d8007000a002400780010092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700650 : (runProg 6 (evenMask 217) (s700650,get4 s700650 0) p700650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h15 h16 h24 h32 h40 h60 h80 h94 h109 h116 h118 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u25 := Z1254
  have u89 := Z1255
  have u96 := (R u32 Z1606 32)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u124 := (R Z3914 u60 60)
  have good : Claims4 f s700650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u49 Z2682 49),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z579,Z3424,Z579,Z579⟩,(R u25 Z1297 25),Z2018⟩,⟨⟨Z155,Z2827,Z155,Z155⟩,⟨(R (R u15 Z746 15) u16 16),Z3577,(R (R u15 Z746 15) u16 16),(R (R u15 Z746 15) u16 16)⟩,(R u89 Z1486 89),(R u105 Z2152 105)⟩,⟨⟨Z263,(R u124 (R Z3102 u116 116) 124),Z263,Z263⟩,⟨(R Z1012 u24 24),Z3729,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1751,Z2300⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3256,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1143 u94 94) u118 118),Z3857,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,Z1881,Z2447⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 Z2726 113),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z615,Z3455,Z615,Z615⟩,(R u25 Z1353 25),Z2061⟩,⟨⟨Z180,(R Z2862 u24 24),Z180,Z180⟩,⟨(R Z907 u17 17),Z3617,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u32 Z1516 32),(R u105 Z2197 105)⟩,⟨⟨Z284,(R Z3131 u57 57),Z284,Z284⟩,⟨(R Z1038 u116 116),Z3762,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R Z1789 u33 33),Z2348⟩,⟨⟨Z470,(R Z3285 u60 60),Z470,Z470⟩,⟨(R Z1173 u24 24),Z3880,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1931,(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2753,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z676,Z3505,Z676,Z676⟩,Z1392,Z2077⟩,⟨⟨(R u1 Z200 1),(R (R Z2969 u57 57) u60 60),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z944,Z3656,Z944,Z944⟩,(R u15 Z1567 15),Z2236⟩,⟨⟨Z303,Z3178,Z303,Z303⟩,⟨(R Z1067 u17 17),Z3797,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1820,(R Z2378 u109 109)⟩,⟨⟨Z497,Z3333,Z497,Z497⟩,⟨Z1228,Z3903,Z1228,Z1228⟩,Z1965,(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2802,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z719 u80 80),Z3534,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u124 Z1440 124),(R u41 Z2121 41)⟩,⟨⟨(R u65 Z237 65),(R (R Z3021 u57 57) u60 60),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z982,Z3684,Z982,Z982⟩,(R u32 (R Z1628 u24 24) 32),(R u124 Z2265 124)⟩,⟨⟨Z329,Z3225,Z329,Z329⟩,⟨Z1103,Z3828,Z1103,Z1103⟩,Z1848,(R u15 Z2400 15)⟩,⟨⟨(R u15 Z529 15),Z3376,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u25 Z1257 25),(R Z1998 u40 40),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2692 49),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z586 u16 16),Z3430,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u89 Z1317 89),Z2022⟩,⟨⟨Z159,Z2831,Z159,Z159⟩,⟨(R u15 Z750 15),Z3585,(R u15 Z750 15),(R u15 Z750 15)⟩,(R Z1497 u94 94),(R u41 Z2171 41)⟩,⟨⟨Z267,Z3107,Z267,Z267⟩,⟨Z1016,Z3735,Z1016,Z1016⟩,Z1755,Z2333⟩,⟨⟨Z389,(R Z3261 u128 128),Z389,Z389⟩,⟨(R (R Z1147 u94 94) u118 118),Z3867,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,(R Z1897 u33 33),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2738,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z620 15),Z3462,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u25 Z1357 25),Z2065⟩,⟨⟨Z184,(R (R Z2866 u24 24) u40 40),Z184,Z184⟩,⟨Z922,Z3632,Z922,Z922⟩,Z1520,(R u105 Z2207 105)⟩,⟨⟨Z288,Z3146,Z288,Z288⟩,⟨Z1042,Z3767,Z1042,Z1042⟩,Z1798,Z2366⟩,⟨⟨Z474,Z3320,Z474,Z474⟩,⟨Z1185,Z3885,Z1185,Z1185⟩,Z1941,Z2522⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2759,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z680,Z3512,Z680,Z680⟩,Z1402,Z2081⟩,⟨⟨(R u1 Z207 1),(R u124 Z2985 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z955,Z3666,Z955,Z955⟩,Z1571,(R Z2247 u60 60)⟩,⟨⟨Z307,Z3182,Z307,Z307⟩,⟨Z1072,Z3803,Z1072,Z1072⟩,Z1827,Z2385⟩,⟨⟨Z502,Z3339,Z502,Z502⟩,⟨Z1234,Z3910,Z1234,Z1234⟩,(R Z1973 u118 118),Z2575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2806,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z723 u80 80) u94 94),Z3540,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R u25 Z1452 25),(R u41 Z2125 41)⟩,⟨⟨Z247,(R u124 Z3032 124),Z247,Z247⟩,⟨(R Z988 u81 81),Z3699,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u32 (R (R Z1632 u16 16) u24 24) 32),(R u124 Z2269 124)⟩,⟨⟨Z336,Z3232,Z336,Z336⟩,⟨Z1113,Z3832,Z1113,Z1113⟩,(R Z1865 u116 116),Z2413⟩,⟨⟨Z547,Z3393,Z547,Z547⟩,(R u89 Z1273 89),(R Z2002 u40 40),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u49 Z2699 49),Z35,Z35⟩,⟨(R Z591 u16 16),Z3436,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u89 Z1324 89),Z2026⟩,⟨⟨Z172,Z2836,Z172,Z172⟩,⟨Z896,Z3595,Z896,Z896⟩,Z1508,Z2177⟩,⟨⟨Z272,Z3114,Z272,Z272⟩,⟨Z1021,Z3752,Z1021,Z1021⟩,(R Z1761 u97 97),Z2340⟩,⟨⟨Z398,(R u32 Z3268 32),Z398,Z398⟩,⟨Z1163,Z3871,Z1163,Z1163⟩,Z1913,(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2745,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z632 15),Z3467,(R u15 Z632 15),(R u15 Z632 15)⟩,(R u89 Z1370 89),Z2069⟩,⟨⟨Z188,(R (R Z2890 u118 118) u128 128),Z188,Z188⟩,⟨Z927,Z3642,Z927,Z927⟩,(R u32 (R u15 Z1556 15) 32),(R u105 Z2211 105)⟩,⟨⟨Z292,Z3164,Z292,Z292⟩,⟨Z1050,Z3774,Z1050,Z1050⟩,Z1808,Z2370⟩,⟨⟨Z478,Z3324,Z478,Z478⟩,⟨Z1191,Z3890,Z1191,Z1191⟩,(R Z1945 u40 40),(R u49 Z2526 49)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2791,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z690,Z3521,Z690,Z690⟩,(R u32 Z1411 32),(R u41 Z2090 41)⟩,⟨⟨Z218,Z2991,Z218,Z218⟩,⟨Z968,Z3672,Z968,Z968⟩,Z1597,(R u124 Z2257 124)⟩,⟨⟨(R u15 Z314 15),(R (R Z3205 u118 118) u128 128),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1082,Z3814,Z1082,Z1082⟩,Z1834,(R u15 Z2389 15)⟩,⟨⟨(R Z508 u73 73),Z3345,(R Z508 u73 73),(R Z508 u73 73)⟩,Z1243,Z1977,(R u49 Z2579 49)⟩⟩,⟨⟨⟨Z147,Z2816,Z147,Z147⟩,⟨(R u15 Z738 15),Z3555,(R u15 Z738 15),(R u15 Z738 15)⟩,(R u25 Z1459 25),(R u105 Z2144 105)⟩,⟨⟨Z255,Z3043,Z255,Z255⟩,⟨Z998,Z3706,Z998,Z998⟩,Z1725,(R u41 Z2282 41)⟩,⟨⟨(R Z352 u79 79),Z3236,(R Z352 u79 79),(R Z352 u79 79)⟩,⟨(R Z1118 u24 24),Z3848,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R Z1869 u116 116),(R (R Z2430 u79 79) u109 109)⟩,⟨⟨(R (R Z564 u73 73) u79 79),Z3399,(R (R Z564 u73 73) u79 79),(R (R Z564 u73 73) u79 79)⟩,(R u25 Z1289 25),Z2006,Z2638⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u113 Z2719 113),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z611,Z3447,Z611,Z611⟩,(R u25 Z1343 25),Z2057⟩,⟨⟨Z176,Z2842,Z176,Z176⟩,⟨Z901,Z3613,Z901,Z901⟩,(R u32 Z1512 32),(R u41 Z2184 41)⟩,⟨⟨Z277,Z3121,Z277,Z277⟩,⟨Z1029,Z3758,Z1029,Z1029⟩,Z1770,Z2344⟩,⟨⟨(R Z403 u80 80),Z3278,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1169 u24 24),Z3875,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R (R Z1923 u97 97) u109 109),(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2749,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z652,Z3495,Z652,Z652⟩,(R u89 Z1380 89),Z2073⟩,⟨⟨Z193,Z2963,Z193,Z193⟩,⟨Z936,Z3651,Z936,Z936⟩,(R u32 Z1560 32),Z2228⟩,⟨⟨Z296,Z3168,Z296,Z296⟩,⟨Z1057,Z3782,Z1057,Z1057⟩,(R Z1814 u97 97),Z2374⟩,⟨⟨(R Z482 u9 9),Z3328,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1197,Z3896,Z1197,Z1197⟩,(R Z1950 u40 40),(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2795,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z694 u16 16),Z3527,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u124 Z1430 124),Z2117⟩,⟨⟨(R u65 Z227 65),Z3017,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z972,Z3679,Z972,Z972⟩,(R u32 Z1610 32),(R u124 Z2261 124)⟩,⟨⟨(R u15 Z318 15),(R (R (R Z3210 u94 94) u118 118) u128 128),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1095,Z3824,Z1095,Z1095⟩,(R Z1841 u40 40),Z2396⟩,⟨⟨(R u15 Z517 15),Z3363,(R u15 Z517 15),(R u15 Z517 15)⟩,(R Z1251 u96 96),Z1993,(R u49 Z2589 49)⟩⟩,⟨⟨⟨Z151,Z2820,Z151,Z151⟩,⟨(R u15 Z742 15),Z3561,(R u15 Z742 15),(R u15 Z742 15)⟩,(R u25 Z1466 25),(R u105 Z2148 105)⟩,⟨⟨Z259,(R u124 Z3094 124),Z259,Z259⟩,⟨Z1005,Z3716,Z1005,Z1005⟩,(R Z1736 u33 33),(R u41 Z2289 41)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3250,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1124,Z3853,Z1124,Z1124⟩,Z1874,Z2435⟩,⟨⟨Z569,Z3417,Z569,Z569⟩,(R u25 Z1293 25),Z2014,Z2647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u49 Z2686 49),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z580,Z3425,Z580,Z580⟩,(R u25 Z1298 25),Z2019⟩,⟨⟨Z156,Z2828,Z156,Z156⟩,⟨(R (R u15 Z747 15) u16 16),Z3578,(R (R u15 Z747 15) u16 16),(R (R u15 Z747 15) u16 16)⟩,(R u89 Z1490 89),(R u105 Z2153 105)⟩,⟨⟨Z264,(R (R u124 (R Z3103 u116 116) 124) u128 128),Z264,Z264⟩,⟨Z1013,Z3730,Z1013,Z1013⟩,Z1752,Z2329⟩,⟨⟨Z382,(R Z3258 u128 128),Z382,Z382⟩,⟨(R Z1144 u118 118),Z3861,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1886,(R Z2456 u40 40)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z2731 u118 118),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z616 u80 80),Z3456,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u25 Z1354 25),Z2062⟩,⟨⟨Z181,(R (R Z2863 u24 24) u40 40),Z181,Z181⟩,⟨(R Z908 u17 17),Z3618,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1517,(R u105 Z2198 105)⟩,⟨⟨Z285,Z3133,Z285,Z285⟩,⟨(R Z1039 u116 116),Z3763,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R Z1791 u33 33),Z2349⟩,⟨⟨Z471,Z3317,Z471,Z471⟩,⟨Z1174,Z3881,Z1174,Z1174⟩,Z1932,(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2754,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z677,Z3506,Z677,Z677⟩,Z1394,Z2078⟩,⟨⟨(R u1 Z201 1),(R (R Z2970 u57 57) u60 60),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z946,Z3658,Z946,Z946⟩,Z1568,Z2238⟩,⟨⟨Z304,Z3179,Z304,Z304⟩,⟨(R Z1068 u17 17),Z3799,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1821,(R Z2380 u109 109)⟩,⟨⟨Z498,Z3334,Z498,Z498⟩,⟨Z1230,Z3907,Z1230,Z1230⟩,Z1968,(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2803,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z720 u80 80) u94 94),Z3536,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R Z1441 u96 96),(R u41 Z2122 41)⟩,⟨⟨(R u65 Z238 65),(R (R Z3023 u57 57) u60 60),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z983 u81 81),Z3686,(R Z983 u81 81),(R Z983 u81 81)⟩,(R u32 (R Z1629 u16 16) 32),(R u124 Z2266 124)⟩,⟨⟨Z330,Z3226,Z330,Z330⟩,⟨Z1104,Z3829,Z1104,Z1104⟩,Z1851,(R u15 Z2401 15)⟩,⟨⟨(R u15 Z530 15),Z3380,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u25 Z1261 25),(R Z1999 u40 40),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u49 Z2693 49),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z587 u16 16),Z3432,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u89 Z1318 89),Z2023⟩,⟨⟨Z160,Z2832,Z160,Z160⟩,⟨Z883,Z3587,Z883,Z883⟩,(R u32 Z1502 32),(R u41 Z2172 41)⟩,⟨⟨Z268,Z3108,Z268,Z268⟩,⟨Z1017,Z3742,Z1017,Z1017⟩,Z1756,Z2337⟩,⟨⟨Z391,(R Z3262 u128 128),Z391,Z391⟩,⟨Z1148,Z3868,Z1148,Z1148⟩,Z1900,(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2742,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z621 15),Z3463,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1366,Z2066⟩,⟨⟨Z185,Z2876,Z185,Z185⟩,⟨Z923,Z3637,Z923,Z923⟩,Z1525,(R u105 Z2208 105)⟩,⟨⟨Z289,(R (R Z3156 u109 109) u121 121),Z289,Z289⟩,⟨Z1044,Z3769,Z1044,Z1044⟩,Z1799,Z2367⟩,⟨⟨Z475,Z3321,Z475,Z475⟩,⟨Z1186,Z3886,Z1186,Z1186⟩,Z1942,(R u49 Z2523 49)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2787,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z681,Z3514,Z681,Z681⟩,(R u32 Z1405 32),Z2082⟩,⟨⟨(R u1 Z211 1),(R u124 Z2986 124),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z960 u17 17),Z3668,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u15 Z1572 15),Z2254⟩,⟨⟨(R u15 Z308 15),Z3183,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1076,Z3806,Z1076,Z1076⟩,Z1828,(R u15 Z2386 15)⟩,⟨⟨Z503,Z3340,Z503,Z503⟩,⟨Z1237,Z3911,Z1237,Z1237⟩,(R Z1974 u118 118),(R u49 Z2576 49)⟩⟩,⟨⟨⟨Z139,Z2807,Z139,Z139⟩,⟨(R u15 Z735 15),Z3542,(R u15 Z735 15),(R u15 Z735 15)⟩,(R u25 Z1453 25),(R u41 Z2126 41)⟩,⟨⟨Z249,(R u124 Z3033 124),Z249,Z249⟩,⟨Z989,Z3701,Z989,Z989⟩,Z1712,Z2271⟩,⟨⟨Z342,Z3233,Z342,Z342⟩,⟨Z1115,Z3842,Z1115,Z1115⟩,Z1866,Z2414⟩,⟨⟨Z548,Z3394,Z548,Z548⟩,(R u89 Z1277 89),Z2003,(R Z2626 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u49 Z2700 49),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z593,Z3439,Z593,Z593⟩,(R Z1340 u94 94),Z2027⟩,⟨⟨Z173,Z2839,Z173,Z173⟩,⟨Z897,Z3598,Z897,Z897⟩,Z1509,(R u41 Z2181 41)⟩,⟨⟨Z273,Z3115,Z273,Z273⟩,⟨Z1023,Z3753,Z1023,Z1023⟩,(R Z1762 u97 97),Z2341⟩,⟨⟨(R Z400 u80 80),Z3272,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1164,Z3872,Z1164,Z1164⟩,(R (R Z1918 u97 97) u109 109),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2746,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u15 Z633 15),Z3488,(R u15 Z633 15),(R u15 Z633 15)⟩,(R u89 Z1371 89),Z2070⟩,⟨⟨Z189,(R (R Z2891 u116 116) u128 128),Z189,Z189⟩,⟨Z928,Z3644,Z928,Z928⟩,(R u32 Z1557 32),(R u105 Z2212 105)⟩,⟨⟨Z293,Z3165,Z293,Z293⟩,⟨Z1051,Z3776,Z1051,Z1051⟩,Z1809,Z2371⟩,⟨⟨Z479,Z3325,Z479,Z479⟩,⟨Z1193,Z3891,Z1193,Z1193⟩,(R Z1946 u40 40),(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2792,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z691,Z3522,Z691,Z691⟩,(R Z1418 u60 60),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R u65 Z221 65),(R Z2997 u121 121),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z969,Z3674,Z969,Z969⟩,(R (R Z1600 u79 79) u96 96),Z2258⟩,⟨⟨(R u15 Z315 15),(R (R (R Z3206 u94 94) u118 118) u128 128),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1083,Z3820,Z1083,Z1083⟩,Z1838,Z2390⟩,⟨⟨(R Z509 u73 73),Z3351,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1246,Z1989,(R u49 Z2586 49)⟩⟩,⟨⟨⟨Z148,Z2817,Z148,Z148⟩,⟨(R u15 Z739 15),Z3557,(R u15 Z739 15),(R u15 Z739 15)⟩,(R u25 Z1460 25),(R u105 Z2145 105)⟩,⟨⟨Z256,Z3045,Z256,Z256⟩,⟨Z999,Z3708,Z999,Z999⟩,Z1726,(R u41 Z2283 41)⟩,⟨⟨Z353,Z3237,Z353,Z353⟩,⟨(R Z1119 u24 24),Z3849,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R Z1870 u116 116),(R (R Z2431 u79 79) u109 109)⟩,⟨⟨Z565,Z3412,Z565,Z565⟩,(R u25 Z1290 25),Z2007,Z2640⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u113 Z2720 113),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z612 u80 80),Z3449,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u25 Z1344 25),Z2058⟩,⟨⟨Z177,Z2845,Z177,Z177⟩,⟨Z902,Z3614,Z902,Z902⟩,(R u32 Z1513 32),(R u41 Z2185 41)⟩,⟨⟨Z281,(R Z3126 u57 57),Z281,Z281⟩,⟨Z1032,Z3759,Z1032,Z1032⟩,Z1771,Z2345⟩,⟨⟨(R Z404 u80 80),(R u32 Z3279 32),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1170 u24 24),Z3877,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1924,(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2750,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z666 u73 73) u79 79) u109 109),Z3496,(R (R (R Z666 u73 73) u79 79) u109 109),(R (R (R Z666 u73 73) u79 79) u109 109)⟩,(R u89 Z1381 89),Z2074⟩,⟨⟨Z194,Z2964,Z194,Z194⟩,⟨Z941,Z3652,Z941,Z941⟩,(R u32 (R u15 Z1561 15) 32),Z2230⟩,⟨⟨Z297,Z3173,Z297,Z297⟩,⟨Z1058,Z3783,Z1058,Z1058⟩,(R Z1815 u97 97),Z2375⟩,⟨⟨(R Z483 u9 9),Z3330,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1198,Z3897,Z1198,Z1198⟩,Z1955,(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2796,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z695 u16 16),Z3528,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1434,(R u41 Z2118 41)⟩,⟨⟨(R u65 Z231 65),Z3018,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z979,Z3680,Z979,Z979⟩,(R u32 Z1613 32),Z2262⟩,⟨⟨Z319,Z3211,Z319,Z319⟩,⟨Z1100,Z3825,Z1100,Z1100⟩,(R Z1843 u40 40),(R u15 Z2397 15)⟩,⟨⟨(R u15 Z518 15),Z3368,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1252 u96 96),Z1994,(R u49 Z2590 49)⟩⟩,⟨⟨⟨Z152,Z2821,Z152,Z152⟩,⟨(R u15 Z743 15),Z3564,(R u15 Z743 15),(R u15 Z743 15)⟩,Z1471,(R u105 Z2149 105)⟩,⟨⟨Z260,(R (R u124 (R Z3099 u116 116) 124) u128 128),Z260,Z260⟩,⟨Z1009,Z3718,Z1009,Z1009⟩,(R Z1737 u33 33),(R u41 Z2293 41)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3251,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1127,Z3854,Z1127,Z1127⟩,Z1875,Z2436⟩,⟨⟨Z573,Z3418,Z573,Z573⟩,(R u25 Z1294 25),Z2015,(R Z2650 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u49 Z2687 49),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z581,Z3427,Z581,Z581⟩,Z1314,Z2020⟩,⟨⟨Z157,Z2829,Z157,Z157⟩,⟨(R (R u15 Z748 15) u16 16),Z3581,(R (R u15 Z748 15) u16 16),(R (R u15 Z748 15) u16 16)⟩,(R u89 Z1491 89),Z2169⟩,⟨⟨Z265,(R (R u124 (R Z3104 u116 116) 124) u128 128),Z265,Z265⟩,⟨(R Z1014 u24 24),Z3732,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1753,Z2331⟩,⟨⟨Z385,(R Z3259 u128 128),Z385,Z385⟩,⟨(R (R Z1145 u94 94) u118 118),Z3865,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,Z1887,(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2736,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z617 u80 80),Z3458,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u25 Z1355 25),Z2063⟩,⟨⟨Z182,(R (R Z2864 u24 24) u40 40),Z182,Z182⟩,⟨Z920,Z3619,Z920,Z920⟩,Z1518,(R u105 Z2199 105)⟩,⟨⟨Z286,Z3135,Z286,Z286⟩,⟨(R Z1040 u116 116),Z3764,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1796,Z2352⟩,⟨⟨Z472,Z3318,Z472,Z472⟩,⟨Z1175,Z3882,Z1175,Z1175⟩,Z1933,(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2755,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z678,Z3509,Z678,Z678⟩,(R u32 Z1399 32),Z2079⟩,⟨⟨(R u1 Z205 1),(R u124 Z2983 124),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z953,Z3660,Z953,Z953⟩,(R u15 Z1569 15),Z2241⟩,⟨⟨(R u15 Z305 15),Z3180,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1070,Z3800,Z1070,Z1070⟩,Z1822,Z2382⟩,⟨⟨Z500,Z3335,Z500,Z500⟩,⟨Z1231,Z3908,Z1231,Z1231⟩,(R Z1971 u118 118),(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2804,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z721 u80 80) u94 94),Z3538,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,Z1447,(R u41 Z2123 41)⟩,⟨⟨(R u65 Z239 65),(R u124 Z3030 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z984 u81 81),Z3688,(R Z984 u81 81),(R Z984 u81 81)⟩,(R u32 (R (R Z1630 u16 16) u24 24) 32),Z2267⟩,⟨⟨Z332,Z3227,Z332,Z332⟩,⟨Z1105,Z3830,Z1105,Z1105⟩,Z1859,(R u15 Z2402 15)⟩,⟨⟨(R u15 Z531 15),Z3388,(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R Z2000 u40 40),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2694 49),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z588 u16 16),Z3433,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u89 Z1322 89),Z2024⟩,⟨⟨Z161,Z2833,Z161,Z161⟩,⟨Z894,Z3589,Z894,Z894⟩,(R u32 Z1503 32),(R u41 Z2173 41)⟩,⟨⟨Z269,Z3109,Z269,Z269⟩,⟨Z1018,Z3745,Z1018,Z1018⟩,Z1757,Z2338⟩,⟨⟨Z392,Z3266,Z392,Z392⟩,⟨Z1161,Z3869,Z1161,Z1161⟩,Z1901,(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2743,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u15 Z622 15),Z3464,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u89 Z1368 89),Z2067⟩,⟨⟨Z186,(R (R (R Z2887 u116 116) u118 118) u128 128),Z186,Z186⟩,⟨Z924,Z3639,Z924,Z924⟩,Z1553,(R u105 Z2209 105)⟩,⟨⟨Z290,(R (R Z3157 u109 109) u121 121),Z290,Z290⟩,⟨Z1045,Z3771,Z1045,Z1045⟩,Z1800,Z2368⟩,⟨⟨Z476,Z3322,Z476,Z476⟩,⟨Z1187,Z3888,Z1187,Z1187⟩,Z1943,(R u49 Z2524 49)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2789,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z688,Z3515,Z688,Z688⟩,(R u32 Z1406 32),(R u41 Z2085 41)⟩,⟨⟨(R u1 Z212 1),(R u124 Z2988 124),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z962 u17 17),Z3670,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u15 Z1573 15),(R u124 Z2255 124)⟩,⟨⟨(R u15 Z309 15),Z3184,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1077,Z3810,Z1077,Z1077⟩,Z1832,Z2387⟩,⟨⟨Z504,Z3341,Z504,Z504⟩,⟨Z1239,Z3915,Z1239,Z1239⟩,(R Z1975 u118 118),(R u49 Z2577 49)⟩⟩,⟨⟨⟨Z141,Z2813,Z141,Z141⟩,⟨(R u15 Z736 15),Z3543,(R u15 Z736 15),(R u15 Z736 15)⟩,(R u25 Z1454 25),(R u41 Z2127 41)⟩,⟨⟨Z250,(R u124 Z3034 124),Z250,Z250⟩,⟨Z991,Z3703,Z991,Z991⟩,Z1723,(R u41 Z2277 41)⟩,⟨⟨Z345,Z3234,Z345,Z345⟩,⟨(R Z1116 u24 24),Z3845,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R Z1867 u116 116),Z2416⟩,⟨⟨(R (R Z559 u73 73) u79 79),Z3395,(R (R Z559 u73 73) u79 79),(R (R Z559 u73 73) u79 79)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2004,Z2634⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2705,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z594,Z3445,Z594,Z594⟩,Z1341,Z2028⟩,⟨⟨Z174,Z2840,Z174,Z174⟩,⟨Z898,Z3601,Z898,Z898⟩,Z1510,(R u41 Z2182 41)⟩,⟨⟨Z275,Z3119,Z275,Z275⟩,⟨Z1026,Z3756,Z1026,Z1026⟩,(R Z1763 u97 97),Z2342⟩,⟨⟨(R Z401 u80 80),(R u32 Z3273 32),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1166,Z3873,Z1166,Z1166⟩,(R (R Z1919 u97 97) u109 109),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2747,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z634 15),Z3491,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u89 Z1378 89),Z2071⟩,⟨⟨Z190,(R (R (R Z2892 u116 116) u118 118) u128 128),Z190,Z190⟩,⟨(R Z933 u81 81),Z3647,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u32 Z1558 32),Z2221⟩,⟨⟨Z294,Z3166,Z294,Z294⟩,⟨Z1052,Z3778,Z1052,Z1052⟩,Z1810,Z2372⟩,⟨⟨(R Z480 u9 9),Z3326,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1195,Z3892,Z1195,Z1195⟩,(R Z1947 u40 40),(R u49 Z2528 49)⟩⟩,⟨⟨⟨Z113,Z2793,Z113,Z113⟩,⟨(R Z692 u16 16),Z3524,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1428,(R u105 Z2101 105)⟩,⟨⟨(R u65 Z225 65),Z2999,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z970,Z3675,Z970,Z970⟩,(R (R Z1602 u79 79) u96 96),(R u124 Z2259 124)⟩,⟨⟨Z316,(R (R Z3207 u94 94) u128 128),Z316,Z316⟩,⟨(R Z1093 u81 81),Z3821,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R Z1839 u40 40),(R u15 Z2391 15)⟩,⟨⟨(R Z510 u73 73),Z3352,(R Z510 u73 73),(R Z510 u73 73)⟩,(R Z1248 u96 96),Z1990,(R u49 Z2587 49)⟩⟩,⟨⟨⟨Z149,Z2818,Z149,Z149⟩,⟨(R u15 Z740 15),Z3559,(R u15 Z740 15),(R u15 Z740 15)⟩,(R u25 Z1464 25),(R u105 Z2146 105)⟩,⟨⟨Z257,(R Z3051 u121 121),Z257,Z257⟩,⟨Z1003,Z3710,Z1003,Z1003⟩,Z1728,(R u41 Z2287 41)⟩,⟨⟨Z354,Z3248,Z354,Z354⟩,⟨(R Z1121 u24 24),Z3850,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1871,(R (R Z2432 u79 79) u109 109)⟩,⟨⟨Z567,Z3413,Z567,Z567⟩,(R u25 Z1291 25),Z2009,Z2641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u113 Z2724 113),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z613 u80 80),Z3451,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u25 Z1345 25),Z2059⟩,⟨⟨Z178,Z2851,Z178,Z178⟩,⟨Z903,Z3615,Z903,Z903⟩,(R u32 Z1514 32),(R u41 Z2186 41)⟩,⟨⟨Z282,(R Z3127 u57 57),Z282,Z282⟩,⟨Z1036,Z3760,Z1036,Z1036⟩,Z1772,Z2346⟩,⟨⟨(R Z405 u80 80),(R u32 Z3280 32),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1171 u24 24),Z3878,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1929,(R u49 Z2495 49)⟩⟩,⟨⟨⟨Z87,Z2751,Z87,Z87⟩,⟨(R (R (R Z670 u73 73) u79 79) u109 109),Z3500,(R (R (R Z670 u73 73) u79 79) u109 109),(R (R (R Z670 u73 73) u79 79) u109 109)⟩,(R u89 Z1382 89),Z2075⟩,⟨⟨(R u1 Z195 1),Z2965,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z942,Z3653,Z942,Z942⟩,(R u32 Z1562 32),Z2232⟩,⟨⟨Z300,Z3174,Z300,Z300⟩,⟨(R Z1063 u17 17),Z3793,(R Z1063 u17 17),(R Z1063 u17 17)⟩,(R Z1817 u97 97),(R Z2376 u109 109)⟩,⟨⟨(R Z484 u9 9),Z3331,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1199,Z3901,Z1199,Z1199⟩,Z1957,(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2797,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z697 u16 16),Z3531,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u124 Z1435 124),(R u41 Z2119 41)⟩,⟨⟨(R u65 Z232 65),Z3019,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z980,Z3682,Z980,Z980⟩,(R u32 Z1619 32),(R u124 Z2263 124)⟩,⟨⟨(R u15 Z320 15),Z3219,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1101,Z3826,Z1101,Z1101⟩,(R Z1844 u40 40),(R u15 Z2398 15)⟩,⟨⟨(R u15 Z519 15),Z3372,(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1253 u96 96),Z1996,(R u49 Z2591 49)⟩⟩,⟨⟨⟨Z153,Z2822,Z153,Z153⟩,⟨(R u15 Z744 15),Z3572,(R u15 Z744 15),(R u15 Z744 15)⟩,(R u89 Z1484 89),(R u105 Z2150 105)⟩,⟨⟨Z261,(R (R u124 (R Z3100 u116 116) 124) u128 128),Z261,Z261⟩,⟨(R Z1010 u24 24),Z3719,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1749,(R u41 Z2294 41)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3253,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1133,Z3855,Z1133,Z1133⟩,Z1879,Z2438⟩,⟨⟨Z574,Z3420,Z574,Z574⟩,(R u25 Z1295 25),Z2016,(R Z2652 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u49 Z2688 49),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z585,Z3428,Z585,Z585⟩,(R u89 Z1316 89),Z2021⟩,⟨⟨Z158,Z2830,Z158,Z158⟩,⟨(R (R u15 Z749 15) u16 16),Z3582,(R (R u15 Z749 15) u16 16),(R (R u15 Z749 15) u16 16)⟩,(R u89 Z1492 89),Z2170⟩,⟨⟨Z266,Z3105,Z266,Z266⟩,⟨(R Z1015 u24 24),Z3733,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1754,Z2332⟩,⟨⟨Z386,(R Z3260 u128 128),Z386,Z386⟩,⟨(R (R Z1146 u94 94) u118 118),Z3866,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,(R Z1896 u33 33),(R Z2458 u16 16)⟩⟩,⟨⟨⟨Z61,Z2737,Z61,Z61⟩,⟨Z618,Z3460,Z618,Z618⟩,(R u25 Z1356 25),Z2064⟩,⟨⟨Z183,(R (R Z2865 u24 24) u40 40),Z183,Z183⟩,⟨Z921,Z3620,Z921,Z921⟩,Z1519,(R u105 Z2200 105)⟩,⟨⟨Z287,Z3140,Z287,Z287⟩,⟨(R Z1041 u116 116),Z3765,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1797,Z2354⟩,⟨⟨Z473,Z3319,Z473,Z473⟩,⟨Z1180,Z3884,Z1180,Z1180⟩,Z1934,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z679,Z3510,Z679,Z679⟩,(R u32 Z1400 32),Z2080⟩,⟨⟨(R u1 Z206 1),(R u124 Z2984 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z954,Z3665,Z954,Z954⟩,(R u15 Z1570 15),(R Z2246 u60 60)⟩,⟨⟨Z306,Z3181,Z306,Z306⟩,⟨Z1071,Z3801,Z1071,Z1071⟩,Z1826,Z2384⟩,⟨⟨Z501,Z3337,Z501,Z501⟩,⟨Z1233,Z3909,Z1233,Z1233⟩,Z1972,(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2805,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z722 u94 94),Z3539,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u25 Z1448 25),(R u41 Z2124 41)⟩,⟨⟨Z244,(R u124 Z3031 124),Z244,Z244⟩,⟨(R Z986 u81 81),Z3697,(R Z986 u81 81),(R Z986 u81 81)⟩,(R u32 (R (R Z1631 u16 16) u24 24) 32),(R u124 Z2268 124)⟩,⟨⟨Z333,Z3231,Z333,Z333⟩,⟨Z1112,Z3831,Z1112,Z1112⟩,Z1862,Z2403⟩,⟨⟨(R Z536 u9 9),Z3392,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u89 Z1272 89),(R Z2001 u40 40),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u49 Z2698 49),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z590 u16 16),Z3434,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u89 Z1323 89),Z2025⟩,⟨⟨Z165,Z2835,Z165,Z165⟩,⟨Z895,Z3591,Z895,Z895⟩,(R u32 Z1504 32),(R u41 Z2174 41)⟩,⟨⟨Z270,Z3113,Z270,Z270⟩,⟨Z1020,Z3746,Z1020,Z1020⟩,(R Z1760 u97 97),Z2339⟩,⟨⟨Z395,Z3267,Z395,Z395⟩,⟨Z1162,Z3870,Z1162,Z1162⟩,Z1907,(R Z2482 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2744,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z626,Z3465,Z626,Z626⟩,(R u89 Z1369 89),Z2068⟩,⟨⟨Z187,(R (R (R Z2888 u116 116) u118 118) u128 128),Z187,Z187⟩,⟨Z925,Z3641,Z925,Z925⟩,(R u32 Z1555 32),(R u105 Z2210 105)⟩,⟨⟨Z291,Z3158,Z291,Z291⟩,⟨Z1046,Z3773,Z1046,Z1046⟩,Z1801,Z2369⟩,⟨⟨Z477,Z3323,Z477,Z477⟩,⟨Z1189,Z3889,Z1189,Z1189⟩,Z1944,(R u49 Z2525 49)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2790,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z689,Z3519,Z689,Z689⟩,Z1408,(R u41 Z2086 41)⟩,⟨⟨(R u1 Z213 1),Z2990,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z967,Z3671,Z967,Z967⟩,Z1594,Z2256⟩,⟨⟨Z310,Z3190,Z310,Z310⟩,⟨Z1078,Z3813,Z1078,Z1078⟩,Z1833,Z2388⟩,⟨⟨Z505,Z3343,Z505,Z505⟩,⟨Z1240,Z3916,Z1240,Z1240⟩,(R Z1976 u118 118),(R u49 Z2578 49)⟩⟩,⟨⟨⟨Z146,Z2815,Z146,Z146⟩,⟨(R u15 Z737 15),Z3553,(R u15 Z737 15),(R u15 Z737 15)⟩,(R u25 Z1458 25),Z2143⟩,⟨⟨Z251,(R u124 Z3035 124),Z251,Z251⟩,⟨Z993,Z3704,Z993,Z993⟩,Z1724,(R u41 Z2281 41)⟩,⟨⟨(R Z348 u79 79),Z3235,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R Z1117 u24 24),Z3847,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R Z1868 u116 116),Z2425⟩,⟨⟨(R (R Z561 u73 73) u79 79),Z3397,(R (R Z561 u73 73) u79 79),(R (R Z561 u73 73) u79 79)⟩,Z1288,Z2005,Z2635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u113 Z2718 113),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z605,Z3446,Z605,Z605⟩,(R u25 Z1342 25),Z2029⟩,⟨⟨Z175,Z2841,Z175,Z175⟩,⟨Z899,Z3603,Z899,Z899⟩,(R u32 Z1511 32),(R u41 Z2183 41)⟩,⟨⟨Z276,Z3120,Z276,Z276⟩,⟨Z1027,Z3757,Z1027,Z1027⟩,Z1765,Z2343⟩,⟨⟨Z402,(R u32 Z3274 32),Z402,Z402⟩,⟨Z1168,Z3874,Z1168,Z1168⟩,(R (R Z1922 u97 97) u109 109),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2748,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z643 u9 9),Z3493,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u89 Z1379 89),Z2072⟩,⟨⟨Z192,Z2946,Z192,Z192⟩,⟨(R Z934 u81 81),Z3649,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u32 (R u15 Z1559 15) 32),Z2223⟩,⟨⟨Z295,Z3167,Z295,Z295⟩,⟨Z1056,Z3780,Z1056,Z1056⟩,Z1811,Z2373⟩,⟨⟨(R Z481 u9 9),Z3327,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1196,Z3893,Z1196,Z1196⟩,(R Z1948 u40 40),(R u49 Z2529 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z693 u16 16),Z3525,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u124 Z1429 124),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨(R u65 Z226 65),Z3016,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z971,Z3677,Z971,Z971⟩,(R u32 Z1607 32),Z2260⟩,⟨⟨(R u15 Z317 15),(R (R (R Z3208 u94 94) u118 118) u128 128),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1094 u81 81),Z3823,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1840 u40 40),(R u15 Z2392 15)⟩,⟨⟨Z512,Z3361,Z512,Z512⟩,(R Z1249 u96 96),Z1991,(R u49 Z2588 49)⟩⟩,⟨⟨⟨Z150,Z2819,Z150,Z150⟩,⟨(R u15 Z741 15),Z3560,(R u15 Z741 15),(R u15 Z741 15)⟩,(R u25 Z1465 25),(R u105 Z2147 105)⟩,⟨⟨Z258,(R u124 Z3082 124),Z258,Z258⟩,⟨Z1004,Z3712,Z1004,Z1004⟩,(R Z1733 u33 33),(R u41 Z2288 41)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3249,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1122,Z3852,Z1122,Z1122⟩,Z1873,(R (R Z2434 u79 79) u109 109)⟩,⟨⟨Z568,Z3415,Z568,Z568⟩,(R u25 Z1292 25),Z2010,Z2644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u113 Z2725 113),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z614 u80 80),Z3452,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u25 Z1352 25),Z2060⟩,⟨⟨Z179,(R Z2861 u40 40),Z179,Z179⟩,⟨(R Z905 u17 17),Z3616,(R Z905 u17 17),(R Z905 u17 17)⟩,(R u32 Z1515 32),Z2195⟩,⟨⟨Z283,(R Z3130 u57 57),Z283,Z283⟩,⟨(R Z1037 u116 116),Z3761,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1775,Z2347⟩,⟨⟨Z459,(R u32 Z3284 32),Z459,Z459⟩,⟨(R Z1172 u24 24),Z3879,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1930,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨Z88,Z2752,Z88,Z88⟩,⟨Z671,Z3503,Z671,Z671⟩,(R u89 Z1383 89),Z2076⟩,⟨⟨(R u1 Z199 1),(R (R Z2968 u57 57) u60 60),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z943,Z3654,Z943,Z943⟩,(R u32 (R u15 Z1563 15) 32),Z2234⟩,⟨⟨(R u15 Z302 15),Z3177,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1065 u17 17),Z3794,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1818,(R Z2377 u109 109)⟩,⟨⟨Z496,Z3332,Z496,Z496⟩,⟨Z1200,Z3902,Z1200,Z1200⟩,Z1959,Z2548⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2801,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z718 u80 80) u94 94),Z3533,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R u124 Z1436 124),(R u41 Z2120 41)⟩,⟨⟨(R u65 Z233 65),(R (R Z3020 u57 57) u60 60),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z981,Z3683,Z981,Z981⟩,(R u32 (R (R Z1627 u16 16) u24 24) 32),Z2264⟩,⟨⟨Z323,Z3220,Z323,Z323⟩,⟨Z1102,Z3827,Z1102,Z1102⟩,Z1845,Z2399⟩,⟨⟨Z521,Z3375,Z521,Z521⟩,(R u25 Z1256 25),Z1997,(R u113 Z2612 113)⟩⟩,⟨⟨⟨Z154,Z2823,Z154,Z154⟩,⟨(R (R u15 Z745 15) u16 16),Z3575,(R (R u15 Z745 15) u16 16),(R (R u15 Z745 15) u16 16)⟩,(R u89 Z1485 89),(R u105 Z2151 105)⟩,⟨⟨Z262,(R (R u124 Z3101 124) u128 128),Z262,Z262⟩,⟨(R Z1011 u24 24),Z3726,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1750,(R u41 Z2295 41)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3254,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R Z1142 u94 94),Z3856,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1880,Z2441⟩,⟨⟨Z575,Z3422,Z575,Z575⟩,(R u25 Z1296 25),Z2017,Z2681⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700650 ok700650)

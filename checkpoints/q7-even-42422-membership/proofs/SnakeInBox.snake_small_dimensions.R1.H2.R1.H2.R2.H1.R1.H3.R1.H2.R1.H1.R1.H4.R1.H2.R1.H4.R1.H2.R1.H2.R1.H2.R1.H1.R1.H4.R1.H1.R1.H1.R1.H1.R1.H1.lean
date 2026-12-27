import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s688616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8255266891) (lf 57349) (lf 57349)) (node (lf 100065759912070) (lf 3522823) (lf 100065759912070) (lf 100065759912070)) (node (lf 8855234388183685070992) (lf 1294366) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 52232104534087)) (node (node (lf 40133852209157) (lf 9372026984762366017742) (lf 40133852209157) (lf 40133852209157)) (node (lf 121506572181645) (lf 3424553) (lf 121506572181645) (lf 121506572181645)) (lf 136901614297257) (lf 6241820693)) (node (node (lf 42334217707533) (lf 66528440393817) (lf 42334217707533) (lf 42334217707533)) (node (lf 10847144912192706764806) (lf 3457353) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 105015911243935) (lf 12839492374438441812044)) (node (node (lf 7600842271574581174410) (lf 69826975227967) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1351139264859291684) (lf 3539303) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 12101532535098123534404) (lf 1925349))) (node (node (node (lf 2483200005) (lf 59930564993069) (lf 2483200005) (lf 2483200005)) (node (lf 84628054252196339615170568) (lf 3522833) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11363716797751741415444) (lf 131406606508239)) (node (node (lf 110510650499205) (lf 140753663541456) (lf 110510650499205) (lf 110510650499205)) (node (lf 86441664369572064459407374) (lf 3440943) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 8254906427) (lf 53332287348809)) (node (node (lf 95118293082253) (lf 141303956299993) (lf 95118293082253) (lf 95118293082253)) (node (lf 31338833174537) (lf 3457359) (lf 31338833174537) (lf 31338833174537)) (lf 46734412161093) (lf 69825498701911)) (node (node (lf 97316510998665) (lf 9408965512754617893054) (lf 97316510998665) (lf 97316510998665)) (node (lf 34637770711055) (lf 3482023) (lf 34637770711055) (lf 34637770711055)) (lf 7969930299079227113608) (lf 16443547813))) (node (node (node (lf 1006706695) (lf 62129856929839) (lf 1006706695) (lf 1006706695)) (node (lf 1269787) (lf 3490073) (lf 1269787) (lf 1269787)) (lf 4228309015) (lf 114912858317001)) (node (node (lf 1812045835) (lf 13724936103172250566708) (lf 1812045835) (lf 1812045835)) (node (lf 29139809902597) (lf 3473719) (lf 29139809902597) (lf 29139809902597)) (lf 16980074669) (lf 103971162662587912732344344)) (node (node (lf 43431850270727) (lf 1702428837122228282) (lf 43431850270727) (lf 43431850270727)) (node (lf 828759099802173604) (lf 3424599) (lf 828759099802173604) (lf 828759099802173604)) (lf 125907571875973) (lf 140202833862815)) (node (node (lf 29139004465157) (lf 17249050849) (lf 29139004465157) (lf 29139004465157)) (node (lf 131403519221903) (lf 3375481) (lf 131403519221903) (lf 131403519221903)) (lf 113813212455051) (lf 16040911047))) (node (node (node (lf 13355835527) (lf 140203907735787) (lf 13355835527) (lf 13355835527)) (node (lf 15944730714125) (lf 3473695) (lf 15944730714125) (lf 15944730714125)) (lf 9076653869361651826838) (lf 132506252353737)) (node (node (lf 13624270987) (lf 66528440148023) (lf 13624270987) (lf 13624270987)) (node (lf 125905424130181) (lf 3547567) (lf 125905424130181) (lf 125905424130181)) (lf 69823216705567) (lf 1826971)) (node (node (lf 87420906365063) (lf 1711436586065690716) (lf 87420906365063) (lf 87420906365063)) (node (lf 10994736881380184383498) (lf 3490145) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 12027736546106405347334) (lf 141302345490641)) (node (node (lf 47830836387863) (lf 3326211) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849709) (lf 3391869) (lf 132503030849709) (lf 132503030849709)) (lf 12249124504285601153036) (lf 57731139051561)))) (node (node (node (node (lf 1106053) (lf 16846282987) (lf 1106053) (lf 1106053)) (node (lf 31337759301653) (lf 3391755) (lf 31337759301653) (lf 31337759301653)) (node (lf 168229171806260) (lf 1638472) (lf 168229171806260) (lf 168229171806260)) (lf 52232104534031)) (node (node (lf 40134926016521) (lf 9372026984762097385646) (lf 40134926016521) (lf 40134926016521)) (node (lf 17044242358287) (lf 3244331) (lf 17044242358287) (lf 17044242358287)) (lf 16711622837) (lf 102762974726248130400518164)) (node (node (lf 42334217805837) (lf 66528440164409) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005338443943) (lf 3195211) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833775) (lf 15101305037)) (node (node (lf 9346855575561) (lf 14093884496544902398014) (lf 9346855575561) (lf 9346855575561)) (node (lf 1351139264859242508) (lf 3391851) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 12101532535098123534344) (lf 7315726437))) (node (node (node (lf 9463472261) (lf 68727060930637) (lf 9463472261) (lf 9463472261)) (node (lf 119307280507029) (lf 3277077) (lf 119307280507029) (lf 119307280507029)) (lf 1482917) (lf 131406606491851)) (node (node (lf 92919001391241) (lf 1153054011731607728) (lf 92919001391241) (lf 92919001391241)) (node (lf 122606218043535) (lf 3162419) (lf 122606218043535) (lf 122606218043535)) (lf 11585104751532957843482) (lf 48934106505241)) (node (node (lf 112711552835717) (lf 1153058410315284696) (lf 112711552835717) (lf 112711552835717)) (node (lf 57728185999397) (lf 3195219) (lf 57728185999397) (lf 57728185999397)) (lf 46734143692805) (lf 69825498701855)) (node (node (lf 936828446616682632) (lf 17249067261) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11142112669538808283150) (lf 3195253) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 972891882211803272) (lf 7449944167))) (node (node (node (lf 1543626759) (lf 69826572574799) (lf 1543626759) (lf 1543626759)) (node (lf 1270031589472165898) (lf 3277083) (lf 1270031589472165898) (lf 1270031589472165898)) (lf 7986405399) (lf 123709085573321)) (node (node (lf 2885804043) (lf 139104933028021) (lf 2885804043) (lf 2885804043)) (node (lf 55528894341157) (lf 3277113) (lf 55528894341157) (lf 55528894341157)) (lf 2072757) (lf 136904298930329)) (node (node (lf 25840603750411) (lf 140204713140411) (lf 25840603750411) (lf 25840603750411)) (node (lf 828759099802157192) (lf 3277145) (lf 828759099802157192) (lf 828759099802157192)) (lf 1630279) (lf 140202699514015)) (node (node (lf 10182836931263069331460) (lf 17248952545) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 131403384971407) (lf 3473785) (lf 131403384971407) (lf 131403384971407)) (lf 13893197963) (lf 15503777959))) (node (node (node (lf 7305658333200028598407) (lf 132507192058063) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1279038238836817932) (lf 3227941) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 66524279136281) (lf 8855446076609906966728)) (node (node (lf 1155085) (lf 13798732086666477748310) (lf 1155085) (lf 1155085)) (node (lf 1026919682631049348) (lf 3260741) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 69823216607263) (lf 1126021967398912154)) (node (node (lf 113810124972175) (lf 16980599005) (lf 113810124972175) (lf 113810124972175)) (node (lf 129204361732267) (lf 3195235) (lf 129204361732267) (lf 129204361732267)) (lf 113812943986823) (lf 141302345441489)) (node (node (lf 30238650327047) (lf 3424517) (lf 30238650327047) (lf 30238650327047)) (node (lf 11879702673) (lf 3506557) (lf 11879702673) (lf 11879702673)) (lf 114912724082829) (lf 66527500509225)))) (node (node (node (node (lf 1089541) (lf 16846250155) (lf 1089541) (lf 1089541)) (node (lf 48932092846103) (lf 3326221) (lf 48932092846103) (lf 48932092846103)) (node (lf 12483739828) (lf 1966192) (lf 12483739828) (lf 12483739828)) (lf 12322920488879339946054)) (node (node (lf 84122371432583) (lf 1657386792662171752) (lf 84122371432583) (lf 84122371432583)) (node (lf 52231030431771) (lf 3375405) (lf 52231030431771) (lf 52231030431771)) (lf 12416524441) (lf 5973401623)) (node (node (lf 86321394720907) (lf 13872496543863466164312) (lf 86321394720907) (lf 86321394720907)) (node (lf 127005338427527) (lf 3342667) (lf 127005338427527) (lf 127005338427527)) (lf 1564849) (lf 14832738461)) (node (node (lf 149534722342924) (lf 140204578889919) (lf 149534722342924) (lf 149534722342924)) (node (lf 11611185293) (lf 3244399) (lf 11611185293) (lf 11611185293)) (lf 110514274869385) (lf 7852630117))) (node (node (node (lf 10000375941) (lf 68726792429613) (lf 10000375941) (lf 10000375941)) (node (lf 119307280490633) (lf 3227927) (lf 119307280490633) (lf 119307280490633)) (lf 16443154597) (lf 131405532684431)) (node (node (lf 6198790635083801870468) (lf 68727597867093) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 999903581552459926) (lf 3309875) (lf 999903581552459926) (lf 999903581552459926)) (lf 2056379) (lf 53332287332377)) (node (node (lf 7527046286980775231620) (lf 1153058410315055288) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10920940896786378440740) (lf 3342675) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 55531042021381) (lf 69825364353055)) (node (node (lf 936845489248239752) (lf 141304358904033) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11142328850567594819598) (lf 3342709) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 58829040082955) (lf 7986864231))) (node (node (node (lf 4765048839) (lf 69826438324271) (lf 4765048839) (lf 4765048839)) (node (lf 102815008792731) (lf 3391773) (lf 102815008792731) (lf 102815008792731)) (lf 12416639127) (lf 123709085573265)) (node (node (lf 5033517067) (lf 136355885383860) (lf 5033517067) (lf 5033517067)) (node (lf 10773348923201055662084) (lf 3391803) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 12148121757) (lf 136354476007576)) (node (node (lf 43432789794823) (lf 2072701) (lf 43432789794823) (lf 43432789794823)) (node (lf 58827026571307) (lf 3211615) (lf 58827026571307) (lf 58827026571307)) (lf 56630687899719) (lf 1585320401457348696)) (node (node (lf 99516339658901) (lf 3195139) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 3187075) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 59929625469003) (lf 66527500755017))) (node (node (node (lf 40133315338247) (lf 132507191861423) (lf 40133315338247) (lf 40133315338247)) (node (lf 10478164980977407000588) (lf 3162407) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 66524279021593) (lf 712789)) (node (node (lf 24740957888523) (lf 140204444672183) (lf 24740957888523) (lf 24740957888523)) (node (lf 56628003282983) (lf 3211591) (lf 56628003282983) (lf 56628003282983)) (lf 12819325087) (lf 53332555767837)) (node (node (lf 113811198697611) (lf 2089087) (lf 113811198697611) (lf 113811198697611)) (node (lf 1053944578930204810) (lf 3342691) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1646665) (lf 1153045214564942032)) (node (node (lf 10256777044238889312262) (lf 3490053) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 132503030833321) (lf 3408255) (lf 132503030833321) (lf 132503030833321)) (lf 114912724033677) (lf 1925227)))) (node (node (node (node (lf 4630585349) (lf 62129722712141) (lf 4630585349) (lf 4630585349)) (node (lf 48932092846089) (lf 3408145) (lf 48932092846089) (lf 48932092846089)) (lf 7852204085) (lf 12322920488879339913230)) (node (node (lf 110511187370119) (lf 202317723697256) (lf 110511187370119) (lf 110511187370119)) (node (lf 10551960965571011592206) (lf 3506477) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 9150418326558640242840) (lf 5839052823)) (node (node (lf 112711552835723) (lf 13872496543862660726840) (lf 112711552835723) (lf 112711552835723)) (node (lf 1384489) (lf 3490125) (lf 1384489) (lf 1384489)) (lf 2105529) (lf 139103053652125)) (node (node (lf 114908697059469) (lf 9445881521099734106302) (lf 114908697059469) (lf 114908697059469)) (node (lf 25841409253391) (lf 3375473) (lf 25841409253391) (lf 25841409253391)) (lf 114912455598217) (lf 7852564517))) (node (node (node (lf 13221666949) (lf 110016824868412175078228012) (lf 13221666949) (lf 13221666949)) (node (lf 972878684850667668) (lf 3375385) (lf 972878684850667668) (lf 972878684850667668)) (lf 3825655847) (lf 8781587041621250719886)) (node (node (lf 7379454317793767399558) (lf 68727329300565) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1351717) (lf 3473717) (lf 1351717) (lf 1351717)) (lf 1532077) (lf 66526963769417)) (node (node (lf 25839664226315) (lf 69827377979451) (lf 25839664226315) (lf 25839664226315)) (node (lf 92919941079177) (lf 3490133) (lf 92919941079177) (lf 92919941079177)) (lf 11953940565910847266820) (lf 17114603743)) (node (node (lf 46731190542357) (lf 141304224751841) (lf 46731190542357) (lf 46731190542357)) (node (lf 131403519221931) (lf 3252619) (lf 131403519221931) (lf 131403519221931)) (lf 1486246156249423882) (lf 7986798631))) (node (node (node (lf 11208302727) (lf 61029808201775) (lf 11208302727) (lf 11208302727)) (node (lf 102815008776331) (lf 3522845) (lf 102815008776331) (lf 102815008776331)) (lf 16577454263) (lf 114912724066449)) (node (node (lf 11476770955) (lf 69827109511255) (lf 11476770955) (lf 11476770955)) (node (lf 95119098552453) (lf 3277119) (lf 95119098552453) (lf 95119098552453)) (lf 1135009372759752860) (lf 2056413)) (node (node (lf 81605370723245044522893318) (lf 68727329366109) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 32438747488267) (lf 3375457) (lf 32438747488267) (lf 32438747488267)) (lf 47834057990151) (lf 193520556818520)) (node (node (lf 98966516703364) (lf 3260675) (lf 98966516703364) (lf 98966516703364)) (node (lf 8781505959233624260750) (lf 3277179) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 59928551661581) (lf 62129454227529))) (node (node (node (lf 13745036271621) (lf 140203773452495) (lf 13745036271621) (lf 13745036271621)) (node (lf 121506572230805) (lf 3309863) (lf 121506572230805) (lf 121506572230805)) (lf 12416639145) (lf 7852466261)) (node (node (lf 24740152582149) (lf 136356019617974) (lf 24740152582149) (lf 24740152582149)) (node (lf 30239724199943) (lf 3342663) (lf 30239724199943) (lf 30239724199943)) (lf 17114325175) (lf 68725718556749)) (node (node (lf 113811198828687) (lf 69827243663455) (lf 113811198828687) (lf 113811198828687)) (node (lf 59926403964965) (lf 3359079) (lf 59926403964965) (lf 59926403964965)) (lf 48933166964745) (lf 876645)) (node (node (lf 100615582834823) (lf 3358983) (lf 100615582834823) (lf 100615582834823)) (node (lf 11879653521) (lf 3539327) (lf 11879653521) (lf 11879653521)) (lf 990906280989769868) (lf 7315742763))))) (node (node (node (node (node (lf 90117) (lf 8255266859) (lf 90117) (lf 90117)) (node (lf 100066162565254) (lf 3178761) (lf 100066162565254) (lf 100066162565254)) (node (lf 450613) (lf 1376296) (lf 450613) (lf 450613)) (lf 61028197556295)) (node (node (lf 40134925950981) (lf 9372026984762366017710) (lf 40134925950981) (lf 40134925950981)) (node (lf 14832345237) (lf 3457321) (lf 14832345237) (lf 14832345237)) (lf 136901614297241) (lf 7852433477)) (node (node (lf 24740957888517) (lf 66528440393785) (lf 24740957888517) (lf 24740957888517)) (node (lf 10847144912193109417990) (lf 3490121) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 140200551866543) (lf 12839366271999003951132)) (node (node (lf 7600842271574581174406) (lf 69826438225983) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11068532857727317475340) (lf 3178857) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 12101460469257547055112) (lf 1925351))) (node (node (node (lf 4630683653) (lf 68727060930661) (lf 4630683653) (lf 4630683653)) (node (lf 10330573028832560988168) (lf 3178773) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1515701) (lf 131405666967695)) (node (node (lf 92919001325701) (lf 140753663541424) (lf 92919001325701) (lf 92919001325701)) (node (lf 87421577519247) (lf 3457327) (lf 87421577519247) (lf 87421577519247)) (lf 3959775259) (lf 66526963769431)) (node (node (lf 112710479126669) (lf 136905775325369) (lf 112710479126669) (lf 112710479126669)) (node (lf 57728185999399) (lf 3490127) (lf 57728185999399) (lf 57728185999399)) (lf 55530505183301) (lf 53332690001951)) (node (node (lf 114908697043081) (lf 141304359002361) (lf 114908697043081) (lf 114908697043081)) (node (lf 61027123585063) (lf 3506545) (lf 61027123585063) (lf 61027123585063)) (lf 936859236700815496) (lf 15369543845))) (node (node (node (lf 1543577607) (lf 69826572574823) (lf 1543577607) (lf 1543577607)) (node (lf 17044376608779) (lf 3522841) (lf 17044376608779) (lf 17044376608779)) (lf 7986470967) (lf 123709085573325)) (node (node (lf 2885787659) (lf 13724918087123332661300) (lf 2885787659) (lf 2885787659)) (node (lf 55528894308389) (lf 3506487) (lf 55528894308389) (lf 55528894308389)) (lf 16980074653) (lf 103972048106303450790821912)) (node (node (lf 25840603766799) (lf 1702429936633856058) (lf 25840603766799) (lf 25840603766799)) (node (lf 792726454291169416) (lf 3490135) (lf 792726454291169416) (lf 792726454291169416)) (lf 125907840311429) (lf 17114587343)) (node (node (lf 46731190509573) (lf 141303956250849) (lf 46731190509573) (lf 46731190509573)) (node (lf 96218744414351) (lf 3408249) (lf 96218744414351) (lf 96218744414351)) (lf 15772262603) (lf 16040911015))) (node (node (node (lf 11208417415) (lf 132507192090831) (lf 11208417415) (lf 11208417415)) (node (lf 51129237069845) (lf 3490079) (lf 51129237069845) (lf 51129237069845)) (lf 1515577) (lf 123709085524113)) (node (node (lf 11476885643) (lf 69826975162455) (lf 11476885643) (lf 11476885643)) (node (lf 125905692565637) (lf 3178821) (lf 125905692565637) (lf 125905692565637)) (lf 34638307647519) (lf 2056395)) (node (node (lf 96216999387271) (lf 14020088513050675347548) (lf 96216999387271) (lf 96216999387271)) (node (lf 10994736881380318601226) (lf 3514795) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 12027736550504451858438) (lf 123709890961617)) (node (node (lf 30238247673863) (lf 3350935) (lf 30238247673863) (lf 30238247673863)) (node (lf 11879702697) (lf 3416479) (lf 11879702697) (lf 11879702697)) (lf 100344827939107644646129676) (lf 66528037642313)))) (node (node (node (node (lf 1138821) (lf 16040943819) (lf 1138821) (lf 1138821)) (node (lf 48929945346069) (lf 3490059) (lf 48929945346069) (lf 48929945346069)) (node (lf 1499317) (lf 1671244) (lf 1499317) (lf 1499317)) (lf 61028197556239)) (node (node (lf 40134926082057) (lf 9372022478413690945710) (lf 40134926082057) (lf 40134926082057)) (node (lf 34636696870935) (lf 3260715) (lf 34636696870935) (lf 34636696870935)) (lf 101716973658265) (lf 6376071255)) (node (node (lf 81000833945388945089052676) (lf 66528306077785) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100616656707719) (lf 3244363) (lf 100616656707719) (lf 100616656707719)) (lf 140200551833759) (lf 16980386013)) (node (node (lf 1224988445433233416) (lf 14093884496544365527102) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11611234469) (lf 3457387) (lf 11611234469) (lf 11611234469)) (lf 12101532535098123517960) (lf 7852597349))) (node (node (node (lf 10000343173) (lf 68727060930605) (lf 10000343173) (lf 10000343173)) (node (lf 101715094462601) (lf 3293461) (lf 101715094462601) (lf 101715094462601)) (lf 1482901) (lf 131405532717199)) (node (node (lf 110511187435657) (lf 140753663295664) (lf 110511187435657) (lf 110511187435657)) (node (lf 122608365592727) (lf 3195187) (lf 122608365592727) (lf 122608365592727)) (lf 1564859) (lf 66526426882073)) (node (node (lf 112711552966797) (lf 1153058410315284664) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727112224777) (lf 3227987) (lf 57727112224777) (lf 57727112224777)) (lf 55530236715013) (lf 69825364418639)) (node (node (lf 7674638247921714299016) (lf 141304358969585) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11142328850567594852390) (lf 3228021) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1663051) (lf 7986815079))) (node (node (node (lf 4764852231) (lf 69826572574767) (lf 4764852231) (lf 4764852231)) (node (lf 1270046982634954762) (lf 3293467) (lf 1270046982634954762) (lf 1270046982634954762)) (lf 93696104730989123407757334) (lf 132505178595529)) (node (node (lf 5033287691) (lf 136905641205941) (lf 5033287691) (lf 5033287691)) (node (lf 55528357404677) (lf 3309881) (lf 55528357404677) (lf 55528357404677)) (lf 1417373) (lf 136903761928345)) (node (node (lf 43432789794827) (lf 17114816747) (lf 43432789794827) (lf 43432789794827)) (node (lf 1400875) (lf 3244381) (lf 1400875) (lf 1400875)) (lf 47834058006599) (lf 1144037465621381278)) (node (node (lf 10182981059645284720644) (lf 9482770506747171700960) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 131404458746023) (lf 3506553) (lf 131404458746023) (lf 131404458746023)) (lf 1679437) (lf 66528037642343))) (node (node (node (lf 1122313) (lf 132507192058031) (lf 1122313) (lf 1122313)) (node (lf 10478164980977407000588) (lf 3260709) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 31339638497305) (lf 8265082710607389065360)) (node (node (lf 15944059559947) (lf 13798705064517816729654) (lf 15944059559947) (lf 15944059559947)) (node (lf 1368103) (lf 3293509) (lf 1368103) (lf 1368103)) (lf 11732696719070832541742) (lf 1810525)) (node (node (lf 113811198713999) (lf 17249050845) (lf 113811198713999) (lf 113811198713999)) (node (lf 102815948431499) (lf 3228003) (lf 102815948431499) (lf 102815948431499)) (lf 127007083520135) (lf 9445746397716005191888)) (node (node (lf 47830836371463) (lf 3449251) (lf 47830836371463) (lf 47830836371463)) (node (lf 16174686383) (lf 3539325) (lf 16174686383) (lf 16174686383)) (lf 121509793849541) (lf 108807751488355205487820840)))) (node (node (node (node (lf 872488965) (lf 15772246187) (lf 872488965) (lf 872488965)) (node (lf 31337759285257) (lf 3211535) (lf 31337759285257) (lf 31337759285257)) (node (lf 1482805) (lf 2031736) (lf 1482805) (lf 1482805)) (lf 12322848423038629232654)) (node (node (lf 92918464454791) (lf 1657386792662171752) (lf 92918464454791) (lf 92918464454791)) (node (lf 34636696838159) (lf 3391789) (lf 34636696838159) (lf 34636696838159)) (lf 16711622825) (lf 6376054855)) (node (node (lf 95117487743115) (lf 13872496543863466164280) (lf 95117487743115) (lf 95117487743115)) (node (lf 1035923583082487942) (lf 3375437) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 2105535) (lf 139103322218701)) (node (node (lf 149534722342920) (lf 140204310388927) (lf 149534722342920) (lf 149534722342920)) (node (lf 792728653582860428) (lf 3260783) (lf 792728653582860428) (lf 792728653582860428)) (lf 114912455614601) (lf 7315693637))) (node (node (node (lf 11074117765) (lf 59930162339885) (lf 11074117765) (lf 11074117765)) (node (lf 119309428007061) (lf 3277079) (lf 119309428007061) (lf 119309428007061)) (lf 16443154581) (lf 131406606491791)) (node (node (lf 7379382255801213173892) (lf 68727597867061) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 999903581552459918) (lf 3326259) (lf 999903581552459918) (lf 999903581552459918)) (lf 16845889723) (lf 66526426865737)) (node (node (lf 7527046286980976582788) (lf 1153058410180837560) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 10920940888539839889416) (lf 3391829) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 11953940565911115726917) (lf 12913288357932668993614)) (node (node (lf 1220629) (lf 17249067249) (lf 1220629) (lf 1220629)) (node (lf 91277957943849737030778894) (lf 3162487) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 58829174300683) (lf 7449927751))) (node (node (node (lf 79187223900077411688054791) (lf 61030076637231) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10671595675) (lf 3440925) (lf 10671595675) (lf 10671595675)) (lf 16577405111) (lf 132505178595473)) (node (node (lf 80396297311661228071944203) (lf 138554908639412) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 10773348927599102173188) (lf 3506491) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 16980025517) (lf 136354006106264)) (node (node (lf 43433863536647) (lf 68727732084845) (lf 43433863536647) (lf 43433863536647)) (node (lf 32438613270539) (lf 3244383) (lf 32438613270539) (lf 32438613270539)) (lf 47833655336967) (lf 1585320401457348696)) (node (node (lf 99516071190661) (lf 3219847) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781442908838841073806) (lf 3195259) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 51132458688525) (lf 66527500754985))) (node (node (node (lf 22541666164743) (lf 140203773485263) (lf 22541666164743) (lf 22541666164743)) (node (lf 1279072873654419468) (lf 3211559) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 11511025036863824265240) (lf 22683500628)) (node (node (lf 42333143932939) (lf 136905775440055) (lf 42333143932939) (lf 42333143932939)) (node (lf 30239321546759) (lf 3227975) (lf 30239321546759) (lf 30239321546759)) (lf 17114325179) (lf 68725987057741)) (node (node (lf 96217938911367) (lf 69827243729007) (lf 96217938911367) (lf 96217938911367)) (node (lf 1053944579064422538) (lf 3391845) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 48933166964805) (lf 1153045214564909264)) (node (node (lf 10256777044239291965446) (lf 3514795) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11879686289) (lf 3441023) (lf 11879686289) (lf 11879686289)) (lf 990906280989769924) (lf 7449976939)))) (node (node (node (node (lf 1409392645) (lf 62129722712109) (lf 1409392645) (lf 1409392645)) (node (lf 10330428896601853558792) (lf 3440913) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3557072917) (lf 100949364644899552838074382)) (node (node (lf 110512261111943) (lf 141303419363537) (lf 110512261111943) (lf 110512261111943)) (node (lf 10551960982613777399830) (lf 3522861) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1531963) (lf 7986667543)) (node (node (lf 86321394720901) (lf 13872496542763149099064) (lf 86321394720901) (lf 86321394720901)) (node (lf 31338833174565) (lf 3539277) (lf 31338833174565) (lf 31338833174565)) (lf 2105521) (lf 1135030266232406172)) (node (node (lf 97316511015049) (lf 9445881521099733975230) (lf 97316511015049) (lf 97316511015049)) (node (lf 34637770743823) (lf 3408241) (lf 34637770743823) (lf 34637770743823)) (lf 119310502109321) (lf 6778560549))) (node (node (node (lf 13221798021) (lf 1957999) (lf 13221798021) (lf 13221798021)) (node (lf 7969822186296669536392) (lf 3408153) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825655831) (lf 8781650092566125297806)) (node (node (lf 7379454317793767399556) (lf 68727329300533) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 29140078370853) (lf 3506485) (lf 29140078370853) (lf 29140078370853)) (lf 1532061) (lf 53332287234073)) (node (node (lf 43431850270731) (lf 69827243630651) (lf 43431850270731) (lf 43431850270731)) (node (lf 97318121824393) (lf 3539285) (lf 97318121824393) (lf 97318121824393)) (lf 11953940565911115702276) (lf 15101321375)) (node (node (lf 29138736029701) (lf 17249050873) (lf 29138736029701) (lf 29138736029701)) (node (lf 97318524477583) (lf 3277175) (lf 97318524477583) (lf 97318524477583)) (lf 1486246156383641610) (lf 6912794663))) (node (node (node (lf 13355786375) (lf 69826438094895) (lf 13355786375) (lf 13355786375)) (node (lf 10671579275) (lf 3359007) (lf 10671579275) (lf 10671579275)) (lf 12282290327) (lf 132506252353741)) (node (node (lf 13624254603) (lf 69827109511223) (lf 13624254603) (lf 13624254603)) (node (lf 125905692598437) (lf 3309887) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 1810587)) (node (node (lf 87420906365067) (lf 14020088513050675347548) (lf 87420906365067) (lf 87420906365067)) (node (lf 58827831894059) (lf 3408225) (lf 58827831894059) (lf 58827831894059)) (lf 56630151012359) (lf 193520556802136)) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 3309947) (lf 97318524526761) (lf 97318524526761)) (lf 12249124504285601153092) (lf 62129454227497))) (node (node (node (lf 22541129293829) (lf 140203773452463) (lf 22541129293829) (lf 22541129293829)) (node (lf 10537361549) (lf 3326247) (lf 10537361549) (lf 10537361549)) (lf 12416639129) (lf 5973385237)) (node (node (lf 42332338626565) (lf 139654554501302) (lf 42332338626565) (lf 42332338626565)) (node (lf 56628540203047) (lf 3375433) (lf 56628540203047) (lf 56628540203047)) (lf 12819226783) (lf 51132995575837)) (node (node (lf 6420178585566483398790) (lf 69827243663423) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 59926403964941) (lf 3424615) (lf 59926403964941) (lf 59926403964941)) (lf 57729259986953) (lf 876647)) (node (node (lf 100615985488007) (lf 3383707) (lf 100615985488007) (lf 100615985488007)) (node (lf 16174686377) (lf 1179664) (lf 16174686377) (lf 16174686377)) (lf 990904631520952460) (lf 8255299691))))) (node (node (node (node (node (lf 90119) (lf 7181262891) (lf 90119) (lf 90119)) (node (lf 1253401) (lf 3211529) (lf 1253401) (lf 1253401)) (node (lf 483381) (lf 1409068) (lf 483381) (lf 483381)) (lf 43435743043599)) (node (node (lf 22541666230281) (lf 8855513644349823500462) (lf 22541666230281) (lf 22541666230281)) (node (lf 990878240020267148) (lf 3506473) (lf 990878240020267148) (lf 990878240020267148)) (lf 12416622761) (lf 5704818709)) (node (node (lf 42333143932933) (lf 66528440295513) (lf 42333143932933) (lf 42333143932933)) (node (lf 100617059377319) (lf 3539273) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 12839492374438441811996)) (node (node (lf 7600842271574514024582) (lf 14093884496544902529118) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1351139264859291660) (lf 3211625) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 12101532526851584983048) (lf 15705358564))) (node (node (node (lf 4630814725) (lf 62129722662989) (lf 4630814725) (lf 4630814725)) (node (lf 10330573028832560971784) (lf 3195157) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12416622757) (lf 131405532717255)) (node (node (lf 110511187370117) (lf 132507124760752) (lf 110511187370117) (lf 110511187370117)) (node (lf 122606218076311) (lf 3506479) (lf 122606218076311) (lf 122606218076311)) (lf 8254873643) (lf 53332287348761)) (node (node (lf 112711552868493) (lf 141303956283609) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727112241161) (lf 3539279) (lf 57727112241161) (lf 57727112241161)) (lf 42336097181701) (lf 69825498701903)) (node (node (lf 114910844559497) (lf 141304359002353) (lf 114910844559497) (lf 114910844559497)) (node (lf 61026049777679) (lf 3539313) (lf 61026049777679) (lf 61026049777679)) (lf 972888033719779464) (lf 134155788124324))) (node (node (node (lf 2617319431) (lf 62129856897103) (lf 2617319431) (lf 2617319431)) (node (lf 32437673631771) (lf 3162395) (lf 32437673631771) (lf 32437673631771)) (lf 3691307031) (lf 132505178595533)) (node (node (lf 5033271307) (lf 13724936101521842143284) (lf 5033271307) (lf 5033271307)) (node (lf 55528088969221) (lf 3522871) (lf 55528088969221) (lf 55528088969221)) (lf 1482925) (lf 136904298930377)) (node (node (lf 43432789811215) (lf 140204713140459) (lf 43432789811215) (lf 43432789811215)) (node (lf 828755251310133384) (lf 3539287) (lf 828755251310133384) (lf 828755251310133384)) (lf 125357748953220) (lf 14966972575)) (node (node (lf 46732801187861) (lf 17249018097) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403384971431) (lf 3424633) (lf 131403384971431) (lf 131403384971431)) (lf 13758980235) (lf 16577781959))) (node (node (node (lf 13355901063) (lf 132507192090799) (lf 13355901063) (lf 13355901063)) (node (lf 51129237069837) (lf 3522847) (lf 51129237069837) (lf 51129237069837)) (lf 31339772715033) (lf 132505178546321)) (node (node (lf 13624500363) (lf 69826975162423) (lf 13624500363) (lf 13624500363)) (node (lf 125906229436549) (lf 3195205) (lf 125906229436549) (lf 125906229436549)) (lf 69823216672815) (lf 1663131)) (node (node (lf 113809185431687) (lf 1711436585663037532) (lf 113809185431687) (lf 113809185431687)) (node (lf 102816082665643) (lf 3539297) (lf 102816082665643) (lf 102816082665643)) (lf 12027736550504854511622) (lf 141302345474265)) (node (node (lf 47830433718279) (lf 3391749) (lf 47830433718279) (lf 47830433718279)) (node (lf 97318524493969) (lf 3441021) (lf 97318524493969) (lf 97318524493969)) (lf 12249124504285601103884) (lf 66528037642281)))) (node (node (node (node (lf 1138823) (lf 16040943787) (lf 1138823) (lf 1138823)) (node (lf 31337759301641) (lf 3178765) (lf 31337759301641) (lf 31337759301641)) (node (lf 1532085) (lf 1687630) (lf 1532085) (lf 1532085)) (lf 61029271330887)) (node (node (lf 79791760533807327459983364) (lf 1974385) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 52228882915351) (lf 3309867) (lf 52228882915351) (lf 52228882915351)) (lf 136901614280873) (lf 5973401671)) (node (node (lf 81000834017446539126980612) (lf 66528306077753) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005875314855) (lf 3260747) (lf 127005875314855) (lf 127005875314855)) (lf 140200551768223) (lf 15101304989)) (node (node (lf 1224988445433233416) (lf 14093884494345342271550) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 95119232770189) (lf 3506539) (lf 95119232770189) (lf 95119232770189)) (lf 114912455614661) (lf 7047258181))) (node (node (node (lf 11074084997) (lf 62129722466349) (lf 11074084997) (lf 11074084997)) (node (lf 119307280507017) (lf 3326229) (lf 119307280507017) (lf 119307280507017)) (lf 2007221) (lf 131406606491847)) (node (node (lf 110512261177481) (lf 2007157) (lf 110512261177481) (lf 110512261177481)) (node (lf 855771350710796430) (lf 3227955) (lf 855771350710796430) (lf 855771350710796430)) (lf 1532075) (lf 53332287332425)) (node (node (lf 6346382602072256233604) (lf 9445854497302812229816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 57728185999369) (lf 3277139) (lf 57728185999369) (lf 57728185999369)) (lf 46734412128261) (lf 52232641437727)) (node (node (lf 936845489248256140) (lf 141304358969569) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11142328842320922066958) (lf 3277173) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 58829174317131) (lf 7047274567))) (node (node (node (lf 2617434119) (lf 62129856700463) (lf 2617434119) (lf 2617434119)) (node (lf 1270046982769172490) (lf 3326235) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 12819308727) (lf 114912858284177)) (node (node (lf 2885902347) (lf 139104664461493) (lf 2885902347) (lf 2885902347)) (node (lf 55528894275589) (lf 3326265) (lf 55528894275589) (lf 55528894275589)) (lf 2072749) (lf 136354476007624)) (node (node (lf 43433863536651) (lf 17114816699) (lf 43433863536651) (lf 43433863536651)) (node (lf 32438747504683) (lf 3277149) (lf 32438747504683) (lf 32438747504683)) (lf 56630151028807) (lf 1843297)) (node (node (lf 10182981059645553156100) (lf 3162371) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 131403384938639) (lf 3539321) (lf 131403384938639) (lf 131403384938639)) (lf 51132458688581) (lf 62129454243913))) (node (node (node (lf 13745036271623) (lf 140203907735759) (lf 13745036271623) (lf 13745036271623)) (node (lf 1279072873654468628) (lf 3309861) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 66524279119913) (lf 8855378520966094717072)) (node (node (lf 24740152582155) (lf 13798732086115580952630) (lf 24740152582155) (lf 24740152582155)) (node (lf 30239724216359) (lf 3342661) (lf 30239724216359) (lf 30239724216359)) (lf 11732696719070832541726) (lf 53332555767885)) (node (node (lf 96217938911371) (lf 16980549853) (lf 96217938911371) (lf 96217938911371)) (node (lf 129205167038635) (lf 3260771) (lf 129205167038635) (lf 129205167038635)) (lf 126457260597382) (lf 1013431976714764496)) (node (node (lf 47832447049751) (lf 3457285) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686313) (lf 3359103) (lf 11879686313) (lf 11879686313)) (lf 112713566560397) (lf 108807456308923179341512744)))) (node (node (node (node (lf 1409359877) (lf 1126030764498567338) (lf 1409359877) (lf 1409359877)) (node (lf 48929945329673) (lf 3244303) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825639461) (lf 2064508) (lf 3825639461) (lf 3825639461)) (lf 12322920480632667160590)) (node (node (lf 110510650499207) (lf 202317723713644) (lf 110510650499207) (lf 110510650499207)) (node (lf 52228882882575) (lf 3440941) (lf 52228882882575) (lf 52228882882575)) (lf 16711622809) (lf 6376054807)) (node (node (lf 112709673787531) (lf 13872496543863466033208) (lf 112709673787531) (lf 112709673787531)) (node (lf 1035927981128999046) (lf 3391821) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 17248542897) (lf 123709890863261)) (node (node (lf 149534722326536) (lf 140204310257855) (lf 149534722326536) (lf 149534722326536)) (node (lf 1433647) (lf 3285391) (lf 1433647) (lf 1433647)) (lf 119310502125705) (lf 7315693605))) (node (node (node (lf 13221601413) (lf 68726792233005) (lf 13221601413) (lf 13221601413)) (node (lf 828746454143238280) (lf 3293463) (lf 828746454143238280) (lf 828746454143238280)) (lf 1499191) (lf 8781650092566125297862)) (node (node (lf 7379454313395251101828) (lf 66528306045013) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 999903581552427150) (lf 3391797) (lf 999903581552427150) (lf 999903581552427150)) (lf 12550758555) (lf 48933972287513)) (node (node (lf 1171471) (lf 2056315) (lf 1171471) (lf 1171471)) (node (lf 10920940896786378440712) (lf 3424597) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 11953868503918762827780) (lf 12913288357382309134366)) (node (node (lf 15944596496389) (lf 17249067233) (lf 15944596496389) (lf 15944596496389)) (node (lf 97318524510375) (lf 3211639) (lf 97318524510375) (lf 97318524510375)) (lf 1486246156383649867) (lf 7449927719))) (node (node (node (lf 9597689991) (lf 69826438291535) (lf 9597689991) (lf 9597689991)) (node (lf 10537361547) (lf 3473693) (lf 10537361547) (lf 10537361547)) (lf 12819292327) (lf 123709085556937)) (node (node (lf 9597722763) (lf 2023543) (lf 9597722763) (lf 9597722763)) (node (lf 10773348927599370608644) (lf 3211583) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 16980025501) (lf 1827037)) (node (node (lf 43433863667727) (lf 68727732084829) (lf 43433863667727) (lf 43433863667727)) (node (lf 58827831877675) (lf 3293535) (lf 58827831877675) (lf 58827831877675)) (lf 56629748359175) (lf 1585320401457348696)) (node (node (lf 98966516727957) (lf 3227907) (lf 98966516727957) (lf 98966516727957)) (node (lf 8781505959783715651726) (lf 3219847) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 59928551710733) (lf 57731273269289))) (node (node (node (lf 40133852209159) (lf 140203773485231) (lf 40133852209159) (lf 40133852209159)) (node (lf 86322065875085) (lf 3227943) (lf 86322065875085) (lf 86322065875085)) (lf 11511308765289750364200) (lf 6241853525)) (node (node (lf 42334217674763) (lf 140204310323383) (lf 42334217674763) (lf 42334217674763)) (node (lf 56628540153895) (lf 3260743) (lf 56628540153895) (lf 56628540153895)) (lf 12819292335) (lf 53332555702301)) (node (node (lf 113810124955783) (lf 69827243728991) (lf 113810124955783) (lf 113810124955783)) (node (lf 1417261) (lf 3424613) (lf 1417261) (lf 1417261)) (lf 40136939708425) (lf 1153045214430691536)) (node (node (lf 87421443301511) (lf 3522821) (lf 87421443301511) (lf 87421443301511)) (node (lf 16174686381) (lf 3473791) (lf 16174686381) (lf 16174686381)) (lf 8117504253868195217548) (lf 8255283307)))) (node (node (node (node (lf 2483134469) (lf 68726792478797) (lf 2483134469) (lf 2483134469)) (node (lf 10330573011789929414664) (lf 3457297) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 7852171301) (lf 114912858300559)) (node (node (lf 84122371432581) (lf 141303419363505) (lf 84122371432581) (lf 84122371432581)) (node (lf 10551960982613777399822) (lf 3359023) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 4228341803) (lf 103367511432038939215052822)) (node (node (lf 95117487743109) (lf 136905775554777) (lf 95117487743109) (lf 95117487743109)) (node (lf 22542605918217) (lf 3359055) (lf 22542605918217) (lf 22542605918217)) (lf 140750240546992) (lf 1826911)) (node (node (lf 114908697059465) (lf 9445881521099197104318) (lf 114908697059465) (lf 114908697059465)) (node (lf 61027123585067) (lf 3441009) (lf 61027123585067) (lf 61027123585067)) (lf 119311039013001) (lf 107598678076773038304034852))) (node (node (node (lf 7231862348606289805445) (lf 69826572574827) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 972878684850667656) (lf 3424537) (lf 972878684850667656) (lf 972878684850667656)) (lf 7986421815) (lf 8781650092566125265038)) (node (node (lf 1138699) (lf 68727329169461) (lf 1138699) (lf 1138699)) (node (lf 24741763391493) (lf 3522869) (lf 24741763391493) (lf 24741763391493)) (lf 2072763) (lf 66526963769369)) (node (node (lf 17043571204103) (lf 1702429936701104234) (lf 17043571204103) (lf 17043571204103)) (node (lf 101716168335497) (lf 3359063) (lf 101716168335497) (lf 101716168335497)) (lf 125907840344261) (lf 140202833862863)) (node (node (lf 46730922074117) (lf 141304224686305) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015240155279) (lf 3309943) (lf 105015240155279) (lf 105015240155279)) (lf 13893214411) (lf 108203214782563847118569510))) (node (node (node (lf 10134610055) (lf 110621361578709332567834702) (lf 10134610055) (lf 10134610055)) (node (lf 12550660251) (lf 3408159) (lf 12550660251) (lf 12550660251)) (lf 16577388711) (lf 123709085556881)) (node (node (lf 10403045515) (lf 66528440279127) (lf 10403045515) (lf 10403045515)) (node (lf 99517145063557) (lf 3326271) (lf 99517145063557) (lf 99517145063557)) (lf 34638576082975) (lf 1827019)) (node (node (lf 96216999387275) (lf 1711436586065756268) (lf 96216999387275) (lf 96216999387275)) (node (lf 58827026554891) (lf 3440993) (lf 58827026554891) (lf 58827026554891)) (lf 56630687883271) (lf 123710025179345)) (node (node (lf 17044108140551) (lf 3293443) (lf 17044108140551) (lf 17044108140551)) (node (lf 11879702701) (lf 3342715) (lf 11879702701) (lf 11879702701)) (lf 12249052438445024641036) (lf 66527500738633))) (node (node (node (lf 40133315338245) (lf 131407143362735) (lf 40133315338245) (lf 40133315338245)) (node (lf 14832345243) (lf 3375401) (lf 14832345243) (lf 14832345243)) (lf 16711622839) (lf 6241820741)) (node (node (lf 24740957921293) (lf 2039929) (lf 24740957921293) (lf 24740957921293)) (node (lf 56628003266567) (lf 3408201) (lf 56628003266567) (lf 56628003266567)) (lf 17114325167) (lf 68725718556701)) (node (node (lf 7600770206283894702214) (lf 69827243532351) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 59926403915789) (lf 3457383) (lf 59926403915789) (lf 59926403915789)) (lf 57730333745221) (lf 194620672491620)) (node (node (lf 86871620378758) (lf 3424519) (lf 86871620378758) (lf 86871620378758)) (node (lf 132503030800529) (lf 1245208) (lf 132503030800529) (lf 132503030800529)) (lf 990906280989720716) (lf 7449960523))))) (node (node (node (node (node (lf 141837671120900) (lf 109412288176133265261412394) (lf 141837671120900) (lf 141837671120900)) (node (lf 13745439023113) (lf 3358987) (lf 13745439023113) (lf 13745439023113)) (node (lf 483383) (lf 1425454) (lf 483383) (lf 483383)) (lf 61029271330891)) (node (node (lf 40133852274697) (lf 9372026984762365821102) (lf 40133852274697) (lf 40133852274697)) (node (lf 1302559) (lf 3522857) (lf 1302559) (lf 1302559)) (lf 12416622745) (lf 7852433429)) (node (node (lf 42334217674757) (lf 66528440295481) (lf 42334217674757) (lf 42334217674757)) (node (lf 96218610196615) (lf 3162443) (lf 96218610196615) (lf 96218610196615)) (lf 105015642808479) (lf 12839492372788570325020)) (node (node (lf 1187857) (lf 14093884496544902529086) (lf 1187857) (lf 1187857)) (node (lf 11068532857727317475340) (lf 3359083) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 99135754527523827993837576) (lf 1876069))) (node (node (node (lf 78582687194285503361908741) (lf 62129722662957) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 84122774184073) (lf 3227925) (lf 84122774184073) (lf 84122774184073)) (lf 16443187381) (lf 113813078204559)) (node (node (lf 110512261111941) (lf 1153054011731607728) (lf 110512261111941) (lf 110512261111941)) (node (lf 105014031999119) (lf 3522863) (lf 105014031999119) (lf 105014031999119)) (lf 8254873627) (lf 66526426882121)) (node (node (lf 112710479093893) (lf 141303956054201) (lf 112710479093893) (lf 112710479093893)) (node (lf 31338833158153) (lf 3162451) (lf 31338833158153) (lf 31338833158153)) (lf 55531042054213) (lf 53332689936415)) (node (node (lf 792713258540826760) (lf 141304359002337) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 61027123585039) (lf 3178869) (lf 61027123585039) (lf 61027123585039)) (lf 972891882211819656) (lf 1892455))) (node (node (node (lf 4764803079) (lf 62129856897071) (lf 4764803079) (lf 4764803079)) (node (lf 32437539397643) (lf 3244315) (lf 32437539397643) (lf 32437539397643)) (lf 7986405415) (lf 114912858316945)) (node (node (lf 1812062219) (lf 139104933028069) (lf 1812062219) (lf 1812062219)) (node (lf 29140078338053) (lf 3211577) (lf 29140078338053) (lf 29140078338053)) (lf 1482909) (lf 123709622395033)) (node (node (lf 43433863553039) (lf 17114833147) (lf 43433863553039) (lf 43433863553039)) (node (lf 828759099802173576) (lf 3211609) (lf 828759099802173576) (lf 828759099802173576)) (lf 125358017388676) (lf 17114587295)) (node (node (lf 46732801122309) (lf 17249018081) (lf 46732801122309) (lf 46732801122309)) (node (lf 131404458746027) (lf 3449251) (lf 131404458746027) (lf 131404458746027)) (lf 15772278987) (lf 16577781927))) (node (node (node (lf 13356032135) (lf 140203907735783) (lf 13356032135) (lf 13356032135)) (node (lf 51129237020685) (lf 3178789) (lf 51129237020685) (lf 51129237020685)) (lf 66524279136297) (lf 132506252353681)) (node (node (lf 7453250302387237781643) (lf 69826975031351) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1026919682362613892) (lf 3227973) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 69823216672799) (lf 2056347)) (node (node (lf 96217938927759) (lf 16980599029) (lf 96217938927759) (lf 96217938927759)) (node (lf 96218878664843) (lf 3162467) (lf 96218878664843) (lf 96218878664843)) (lf 127007486189767) (lf 141302345474257)) (node (node (lf 47832447000599) (lf 3416479) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849705) (lf 3473789) (lf 132503030849705) (lf 132503030849705)) (lf 114912724082885) (lf 62129453998121)))) (node (node (node (node (lf 9262121092) (lf 16846250187) (lf 9262121092) (lf 9262121092)) (node (lf 48929945346057) (lf 3244301) (lf 48929945346057) (lf 48929945346057)) (node (lf 1532087) (lf 1835104) (lf 1532087) (lf 1532087)) (lf 52232104501263)) (node (node (lf 79791760605869319544422404) (lf 1657386792662171752) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 52228882915343) (lf 3326251) (lf 52228882915343) (lf 52228882915343)) (lf 136901614280857) (lf 7986683991)) (node (node (lf 81000834017453136196747268) (lf 66528305946681) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 100617059360903) (lf 3293515) (lf 100617059360903) (lf 100617059360903)) (lf 9371806279240076607646) (lf 16980353229)) (node (node (lf 1224988445433233416) (lf 141304358887647) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11611234445) (lf 3244397) (lf 11611234445) (lf 11611234445)) (lf 119310502125765) (lf 7047258149))) (node (node (node (lf 13221568645) (lf 68726792429645) (lf 13221568645) (lf 13221568645)) (node (lf 119309428007063) (lf 3211543) (lf 119309428007063) (lf 119309428007063)) (lf 12148056213) (lf 122609439662223)) (node (node (lf 110512261243017) (lf 68727597867109) (lf 110512261243017) (lf 110512261243017)) (node (lf 999886538786652302) (lf 3277107) (lf 999886538786652302) (lf 999886538786652302)) (lf 1532059) (lf 66526963769429)) (node (node (lf 7527046286980976582794) (lf 1121531563521802424) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10920724715757726105608) (lf 3293523) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55530505150469) (lf 69825364418591)) (node (node (lf 936845489248256136) (lf 17249067257) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11142328850567594852366) (lf 3309941) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 43435877294091) (lf 7047274535))) (node (node (node (lf 4764917767) (lf 69826438324303) (lf 4764917767) (lf 4764917767)) (node (lf 87421711769739) (lf 3375389) (lf 87421711769739) (lf 87421711769739)) (lf 12416639143) (lf 132506252353743)) (node (node (lf 5033385995) (lf 138555110105268) (lf 5033385995) (lf 5033385995)) (node (lf 10773132750418941878276) (lf 3359035) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 2072733) (lf 123159866572952)) (node (node (lf 25840603750407) (lf 1144052860663447738) (lf 25840603750407) (lf 25840603750407)) (node (lf 25841543503883) (lf 3342685) (lf 25841543503883) (lf 25841543503883)) (lf 43435608825863) (lf 53332690051161)) (node (node (lf 86321931657349) (lf 3187075) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010555477762724118670) (lf 3162491) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 42336231399437) (lf 62129454243881))) (node (node (node (lf 22541129293831) (lf 140203907735727) (lf 22541129293831) (lf 22541129293831)) (node (lf 1279072873654468620) (lf 3326245) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 66524279119897) (lf 8855446076609906933904)) (node (node (lf 42332338626571) (lf 140204444672231) (lf 42332338626571) (lf 42332338626571)) (node (lf 25841275035655) (lf 3162439) (lf 25841275035655) (lf 25841275035655)) (lf 12819325103) (lf 68725987057749)) (node (node (lf 113810124955787) (lf 1153060609606975708) (lf 113810124955787) (lf 113810124955787)) (node (lf 1053944579064430763) (lf 3309923) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 126457663250566) (lf 1153045214564942040)) (node (node (lf 47832446984199) (lf 3482023) (lf 47832446984199) (lf 47832446984199)) (node (lf 97318390276241) (lf 3383707) (lf 97318390276241) (lf 97318390276241)) (lf 121509793849485) (lf 108807751456828358694338600)))) (node (node (node (node (lf 2483101701) (lf 68727060930667) (lf 2483101701) (lf 2483101701)) (node (lf 48932092846101) (lf 3375377) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825639445) (lf 2080894) (lf 3825639445) (lf 3825639445)) (lf 12322920488879339945998)) (node (node (lf 92919001325703) (lf 202317723713640) (lf 92919001325703) (lf 92919001325703)) (node (lf 10551816850382935736334) (lf 3457325) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 136901614182553) (lf 7986667591)) (node (node (lf 112710479093899) (lf 113643491687329514818043960) (lf 112710479093899) (lf 112710479093899)) (node (lf 1035927981531652230) (lf 3457357) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1515697) (lf 139103322218653)) (node (node (lf 97316511015053) (lf 9445881521099734106334) (lf 97316511015053) (lf 97316511015053)) (node (lf 34637770743847) (lf 3309935) (lf 34637770743847) (lf 34637770743847)) (lf 119311039013061) (lf 7852564549))) (node (node (node (lf 11074183301) (lf 110016382146554406048989228) (lf 11074183301) (lf 11074183301)) (node (lf 972861642219094152) (lf 3326231) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228325431) (lf 8191291231262545068174)) (node (node (lf 7379454317793297612932) (lf 66528305913909) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8191210140077751713934) (lf 3424565) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 16845856939) (lf 66526426865689)) (node (node (lf 17043571204107) (lf 69827377979499) (lf 17043571204107) (lf 17043571204107)) (node (lf 10920940896786378424328) (lf 3473749) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 11953940561512800755716) (lf 15101321423)) (node (node (lf 29139004497941) (lf 141304224751857) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524510351) (lf 3228023) (lf 97318524510351) (lf 97318524510351)) (lf 1486230763086635018) (lf 7986798663))) (node (node (node (lf 10134560903) (lf 69826438291503) (lf 10134560903) (lf 10134560903)) (node (lf 12550643867) (lf 3490077) (lf 12550643867) (lf 12550643867)) (lf 12819292311) (lf 132505178579145)) (node (node (lf 10403029131) (lf 69827109511271) (lf 10403029131) (lf 10403029131)) (node (lf 99517413531813) (lf 3244351) (lf 99517413531813) (lf 99517413531813)) (lf 16979959965) (lf 1810635)) (node (node (lf 81605370651179753903570950) (lf 68727732019293) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 58826892337163) (lf 3318163) (lf 58826892337163) (lf 58826892337163)) (lf 56630687948871) (lf 193520556818524)) (node (node (lf 98966248267908) (lf 3252619) (lf 98966248267908) (lf 98966248267908)) (node (lf 8781505959783715618958) (lf 3244411) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 59929625468997) (lf 66528037642341))) (node (node (node (lf 40134925950983) (lf 131407411798191) (lf 40134925950983) (lf 40134925950983)) (node (lf 10537361557) (lf 3260711) (lf 10537361557) (lf 10537361557)) (lf 11511308765289750364184) (lf 5973385285)) (node (node (lf 15944059559941) (lf 139654621749478) (lf 15944059559941) (lf 15944059559941)) (node (lf 56627600613383) (lf 3293511) (lf 56627600613383) (lf 56627600613383)) (lf 12819292319) (lf 68725987057693)) (node (node (lf 113811198697607) (lf 69827243728959) (lf 113811198697607) (lf 113811198697607)) (node (lf 24741897609229) (lf 3506533) (lf 24741897609229) (lf 24741897609229)) (lf 57730333745223) (lf 843877)) (node (node (lf 100615985504407) (lf 3547567) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833297) (lf 3506559) (lf 132503030833297) (lf 132503030833297)) (lf 936861435992506508) (lf 7315742795)))) (node (node (node (node (lf 4630618117) (lf 68726792478765) (lf 4630618117) (lf 4630618117)) (node (lf 10330573028832560988180) (lf 3490065) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 7852171285) (lf 131405666967751)) (node (node (lf 92918464454789) (lf 132507191877809) (lf 92918464454789) (lf 92918464454789)) (node (lf 10551960982613777367054) (lf 3408175) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 4228341787) (lf 1777753)) (node (node (lf 112709673787525) (lf 136905775554745) (lf 112709673787525) (lf 112709673787525)) (node (lf 57727112241189) (lf 3408207) (lf 57727112241189) (lf 57727112241189)) (lf 1613893) (lf 53332690001999)) (node (node (lf 114910844559503) (lf 9445881518900173848766) (lf 114910844559503) (lf 114910844559503)) (node (lf 61026049810447) (lf 3457393) (lf 61026049810447) (lf 61026049810447)) (lf 972891882211819716) (lf 16443547845))) (node (node (node (lf 1105927) (lf 62129856929871) (lf 1105927) (lf 1105927)) (node (lf 972878684850651272) (lf 3473689) (lf 972878684850651272) (lf 972878684850651272)) (lf 4228309031) (lf 8781650092016033906830)) (node (node (lf 1006739467) (lf 64328208916533) (lf 1006739467) (lf 1006739467)) (node (lf 55528357437477) (lf 3424567) (lf 55528357437477) (lf 55528357437477)) (lf 12550774941) (lf 66526426767385)) (node (node (lf 25839664226311) (lf 1702429936701104186) (lf 25839664226311) (lf 25839664226311)) (node (lf 6789194545579406164104) (lf 3408215) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 112713432342661) (lf 123710025097375)) (node (node (lf 46732801155093) (lf 17249050865) (lf 46732801155093) (lf 46732801155093)) (node (lf 131404458762415) (lf 3342711) (lf 131404458762415) (lf 131404458762415)) (lf 129206509478091) (lf 16577847527))) (node (node (node (lf 11208351879) (lf 110621361574202983892762670) (lf 11208351879) (lf 11208351879)) (node (lf 1286173) (lf 3440927) (lf 1286173) (lf 1286173)) (lf 16577388695) (lf 132505178579089)) (node (node (lf 11476787339) (lf 66528440279095) (lf 11476787339) (lf 11476787339)) (node (lf 125906229469349) (lf 3350935) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705583) (lf 2056415)) (node (node (lf 113809185431691) (lf 1711436586065756252) (lf 113809185431691) (lf 113809185431691)) (node (lf 10994736874783114616842) (lf 3473761) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 12027736550504854519879) (lf 141302345490649)) (node (node (lf 30238650343447) (lf 3318163) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318524526737) (lf 3375485) (lf 97318524526737) (lf 97318524526737)) (lf 12249124496039062568972) (lf 66527500738601))) (node (node (node (lf 22541666164741) (lf 140203773255855) (lf 22541666164741) (lf 22541666164741)) (node (lf 10537312397) (lf 3408169) (lf 10537312397) (lf 10537312397)) (lf 101717107875993) (lf 7852499029)) (node (node (lf 42333143965709) (lf 66528440393833) (lf 42333143965709) (lf 42333143965709)) (node (lf 56628540137479) (lf 3424585) (lf 56628540137479) (lf 56628540137479)) (lf 17114325151) (lf 68725718491165)) (node (node (lf 7600842263877932630150) (lf 69826975227999) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1351104630041640972) (lf 3506535) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 48933166948361) (lf 1892581)) (node (node (lf 100066162573463) (lf 3490055) (lf 100066162573463) (lf 100066162573463)) (node (lf 16174686353) (lf 1277980) (lf 16174686353) (lf 16174686353)) (lf 1695823) (lf 7449960491))))))
set_option maxRecDepth 524288 in
private def p688616 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x3476437850307a1346e1c583409a332c745f78afa9a2f302c6068d158b7a17e2430c86710c133fe67f824b1a272cac688cbb9148d2f3e5e88bce9a1f283408546658cca3022554caa90811343660486651155342e3ad8ce998822592054c26117fe09040d980e9050a02a42658c05020233a2684c41f0d0e2c9c0e64d0794523416624800694c727cc5314b278ce6288c5e88b269a0708dc228823e9a0321ac4328784948b2f4452240af815e300a67fc6a50d6219ca67ec1db044533e63ad8cf7832633465af8cb397422872054c26101d22fec060801b015232ca651c07305de088c650c335150728fc0e4cba1150502a65ff81b30482132c60284cf182a0a143758c0f0e22302c41a80a90a3233e460981c90d7a1d6c5ad89e717c225844b284a7116632820e4ccf9182606cc5fe8cd10eb62d6c4f38be112c2259425388b3039102a60d98bff0482133c60a84cb180a0a143888c0b106a1b6436a84bb098e10443758c0f01522ff467f8cf718261b4446786bd19fa1d6c64c8b5b182e279c5f08ca299ef33fc60a86eb08fa14741ff8c1119ee1a7c3ad8b5b16be279c4f78be1173e328c44a8c171076267267bccff08fa3054375893119fa23c44568c1712ca1ca467b4cff982a1bac22684f908b2305c3948ca317c2279c5ad87550d3e1af411ac931182502a65ff81b304820a143888c0b0db21b5425d84c70822303c23d80a90e52305c27c899b08be23c411c823501561b3267cc9af182e1ca467c4cfd8dd614741ff83f91822300c4998c130d7a33ee3f28cc199c61d6a4e7c9cf164e19ca659c0e904c22fec060801b1966042c0d98bff0482133c60a84cb180a20d414284bb098e10446008cb717fa13dc21a86eb181e1b5412482b1148e11444eb8aad198233ec60986bd0eb62d6c4f38be112c2259425388b3081133ee12089af182e32e467ccca319ef31043ab4c5d96c231744b04cc19982305267ac82d19e72254662875690c321843c24cf196b233be5f78a9c99db027c0074ceb893e092a674c7111815339e5238bb9155932965ad8756839307246528a22996728344e78cb299cb1d5c671ccc5113133865d08b9e99bf088c66ecccf16b91346606886d182112fe26884bf0821336e15882b302c2080266cc41f12c9335e11c823f00ae080a4d5c9ab1825334e5b18b60999f2f1c51e4217842e1d52664cba5066a2a1e4fb8a8697bf25844c58bdf197b2fbc5f640a983662ffc12082850dd6133c60a84cb180a131c25d8411181e332423d80a9047208d434f80ab197a1b3460b88f1199d02a60d98bff04820a1437584cf182a132c60284c7097610446078cc9106a11ec22f8ccf18263344669851d015208fc0d886cd0cca1d4436a86d91822272c5af89a119ab27bc41d8b9f112902a641a80ab015230246018cbd182e1d444d98b5f182227bc5cf8c9c99a70ffc1fc8c1118061f946634cd18d3e1ae411f80ab1811333e6078c150dd6333c34f86d50db232f460b89af1335333e60a88350dd606cc11f8931015602a44e289af1812300c6088c17193a328c666cb9b19972f8c5f04cc988f606cc22b84f90472305c34f8cbd906a32f2050c0a11811330627b86eb048214741f483ff180e304441586d50562117c6604cc791321d44662cb9f19872e845af4cc184820acc0b48c0d109a22545cd89e717c225846518935197f266c60b4c4198822f8265ecca317c2279c65dcb5b0ea132e638e8725056605a46064cb789ee07dc36a82b0996b02740074cb3948a0922658c98913161ec44754caf8e1a0a12656c44d082132ae0548c029953257c4b087911185329e2a78612994b273c522824a994725844b28939083e3286343824b039a327e5228bd1144532763f38898993714fc2d44c9988a611344cd4c978e76325638587709927047408f8c05105a302a63cc83b109231e41ea4c7f840e082c2c545038a0631fa26ac94709a9324633186c50b4d323e39e8c8d90fe2672645c8c710f6135639c899c8987135426184109913076c0d98207190f08d45fe4c85918e24aa641c75d128e266a640c997133e252463fc509082131f60da81b91895095612a828498f714942908c4b800e312c3394c7982d6303263bc7390ee131d60b1815d001d31ce1ac8149075d31c60428c0318df0fc445543fd87fa22aa43dc87510f61e12454c86f115131b6457891a98d7295454bcba1152d31a62d485a70a7a14fc3c2856b001d319e4b2891b17c22f8c5e144fd89fa301a632c75318c71794630cb5b18bf2f8c58a4c5d96c62fa2453c8a71821316e1a5838498b3206c62bcb6f0ef931561a683ae986b1bdc61a8c2d164e2f445d34c538f221e641c44c51800e277c4ee4c4f8eb21d6c39386f5181a191c6054c4d986a001c625cb2d18932e544ec4c47932e305a242c479090a1042622c26d188730f43ad4c4197c62d6a61fc865180d30f65ad8c3b97c6294261cc75914b62fbc5ac4c37926624c446488f3082112062468481082130d6378867298671bdc3ad4c318cae192c60585af181930be36286c918122ff40458224985b19fc4624c2b8d8a26e43ba4c298b7e17e2613c45f11f130963f186b912210c266018309180d308e320853f0c6a30862e0800e868b0d146014c1f8fc61ae42c04c1d8cb214f42fe4c1b9236244421e88ec9833162c2c080470ac9) (ReplayFast.packedGroup 6 0xba2747c0851d1b1af467b4e8b870a0e241a6835105760afc6e04e898be6164431c4e879b2e06526f8c47b1be13a161568c009c4b38946034e839c9e12e42424e659cca1472740c9f7148539fe23e8dfe9cfb09141218c489cf707845964bb397a22eca73ccb0312c10abe1578c009cef0ac46004e7593921dca057c0af17f939ce0f086ab044537ee4178dfa995f32bc6004e719c7e0652688cd11049939be4af8973122939760058e5c9cdb2c5c5d08be6960724dc6df49f393e62c0a735c90d121e162a673c40919ce0932734cdeb1bfd399e3278c6e9bd711e46f54e6589ee37fa731c54d0fa21622730c82f1cbf148c2f24e5d801a02ca596c673165a2e540ee89d9000d396e30c8d190b1139662a6854b1c4e384c58f8c5f0bc1395e1218c7a9cab148c4ef85e51ca7317c57e4e278c2e389c30c45fd824a17f2728c9e717c22592725ce4b1c9f14742628d389c9b152c6254e4b88f637fa724cab116ae2cba723c05502f939162a586910b11390e2fe8c0a9b871f042cf43d787ae301a4e6c9cd000d02de005800d016d1406005800d0169123e60385011b85120e241848f082139060c78e3f93ee2882283c507180d38f6053809b001d0f4e1e98c069c7724cc60943d987b2301a71cc2eb11aa1182699c29f1a660a72688cd11000d38de0ef81dd189137ee457896493371d044d8899a93b7276c6fd40bb9b220a7205cc0bb001202e271ac1f31c6719cc5178e3197aa2ca25b7c77d16de001a53dc1450e622c724efc6bf0fba162a4eec9df0b062774292800693c7278c53d4e2f95562f545174e2d9316263449b8e2b91b2235c6df4b1d831a285c4fd8b1d1c53186430b854d1c4f152c7094e2586ca0f3a711c9ef1791388630b8e1f831e352e6a58b1c87c30f846084e1d8606386e2048a7317aa2aaa11cc239047e015c70cc029001d385e04b80a3001d385611c8bfc9c2716b46dfc6730efa36fc5964e118e822672707c84d1125383638e87311c17267460b4e098f761ebc2c44e07906a0e22702c2ed09ca0ec2701c34d09be0eba700c34f075d37fe25c84c5082137f626484bd082212146f54dfb96da1df26fcc4f708fa14726fbcb6b0ef91cfe39f8c0c9beb304c21689329be7152c30c4df1890e10426f7c4f104a20ac26f6c5af18f537ae27b851c9bd306b40d8815b19d9379e44a889912ca25843d487fb0f1635c26f2c099014a003a6f1c9df145537862b2800715e22f544e84d158c8234526efc089032534ee0a38c0707c234ea559cab30ce6278c5984ddd955e10226ecc53b039a3764574486587e221926edc3e71a75289e5dc8a268c8b30343228c209bb3276c5144c218bfa17e40178c209baf05042a781930b06375657f8a1a933f267c60b4c499892102226bc4d71829374e1f28da69ba30e7c44a4d6b82b635aa6e7c877180d37364fb8a6493c3001c4f189e09b97160c2c4878d0a75372610082ac90f321e460b49d393a62bc26e3c5490b0537163e187849b87141c2084dc188121df45578dbf972a2db26decd7f021536ee29d858a93df27bc58049d78812275c5564b9393b62e4a6b8c8c30efa35c45d34db98a1a1d2415a4c49800e312455743d587aa301a6dbc8c312c936d612782849b67225c48887b1183536c642688969333266460b4daf8c8e36a25b7c9dd16ae2dba614cc2918150ff61fe8c029abf357c60b4dad94c236ae5d08b209b1336243ad4da982d206a26d3c167034d275e4eb8bd7128536964af8d3512c92bfe5e38afe9b470f6c1eb83d5060a0d942084d7d800e35f45714da180e2367e0a081929b3b19146064d8d8e4a2632432c86b10ca1e1416d8d8d0681366e03885890096064a6ccc1931b2f33443ab4d958f9e225a683cd070395364e32285bf0bed36466a68a169b1f10244f18ab29b1b0f141c94d8b8cf61a8c6c34c8d8e4e305c6038c8d1819362633d86a11b0f2c9c0e54d858c2e360e5ac8d8197de2c726bfc007141a35f65e889cc926308e466b845f126135ee3ad8d79998a22526bbc8971aeb33143ad4b9f93de2e7c44c4d739092225a657ccaf012206c21b4c369180d35c65e88b669adf18dc6064cb5812232d26b6c84b112935ae0b0800e99db024c6764d69997a2d626b3c4a50701309e4cd899d0f7e309a6b2c3b1112a2a7654e8bef173132be0d681b102b632d2130c1b301d209041308bff195e02a26b1c3e907fe0fe46038c111806212c3f288909ac316f460644bf897e30126afc4b109562662614cc29181935760c983af1ab733bc50b48a1914230426accb2d0ce534c60368d309aaf2f2c520cb631481292e5ab8a4a9aab05140c946618cc230226a9c4ab0821354634f86bf0ee6198c6044cad884612ac6564d4f93ce2f844b04d4d97de296a6a5c9fb142d35265da88ea9a27092c68986729a8f11846a2cc03060a301a6a1c75316b22d744fd89eb14b628f4693486d907621b430b8c0c9a830bbc1d44d3f925a259c4cc4d3d88be08024eac9d5000d34ee43788a29a7313cc27c8410915726fc4554d378b16160c3d685649a6b1fd44a14d3383ba34c6003824b1a2334444ea4d2f93aa00fc0034d2d90c621a43c24d2b9156304267bccf70eb134a625d84c7082129364f18a4c9a4f077c14f8437044534965a587069a472ee45954d2183ca088a66fccdf0eb5347e0e684170445)) (q (ReplayFast.packedGroup 6 0xe5418b430d861a300a185c30b18050c3e1878c0686270e5418c831286770cec601450f872a0a1c4b8850e91f323f447c4203850e080a0ffc205050e07fa100c20504010756102825f03a9136612f895106ea1362281cc170a06301a467c95111fa233a24cc8fd0632081424c44c1982a130460244b9897230121b2cc0706ca301225ec4bd182925364a68c1684af095c5ff425d84ba300227cc4f9182d13ce2798c16877b0ef460344ef89de301a27ac4f5180d0aae1558c00854f0a9c600450d982e30042868c068a0f141c6004505982e141460044ff980213fc60b44fd89fa305a27dcc0109f6301a27bc4f7180113c62788c008c6b18d4606463d8c7a303231fc63f1819150e2a18c0a8a7b302c29e8c089847302c6068c23181116362c68c088be317c4605453f981614fc60445418a8230222ccc5991811272e4a888fd0e9a25c444689ca98f32fec63c8c0686930d24601492d925a304a11fc23f17f908ee11d8bfc847b08f45fe492f925e304a495c92b182524a64948c128b4b16946044c37982630dc60a45a38b4630222d4c5a91811169e2d38c089923304c6048bfb1922303a2cfc59f181119b62ff888d0ae2172c0c3866c8cd31d342ff85cb111a15c4334466f8e9a061c2ff888d0ae219ba335c74d030e172c2b885ff0cd50e4e1c98c048b231644604409b9812026c60140ad98122fec0568c028347068c5fd419d833a2fea052cc09014a2ff2116c22d17f902ae6048bfb01562ff2050c0a117f502765fd809d17f9029e60480a71805028e60180a317f906860d08bfa815f02bc604409f9806027c5fd409397f6024c60141a5834a2fea058c319040a061c05840b9863208140c38571017102ce0c382050ae202ca200c395111a061c18c837508010b9e18c82e6985f303c6178c128bd717ac60545ed8bda302a2f4c5e91815187630e8c0c8b8b171460545c38b86302a2e4c5c91819170660585c11819179e2f38c0a816b061c2b88319016907f6102828703f904c61ba825f0b9604c2096c25f06ea061c096417d8bfe061c143817c82f70e54143818702f505fe1ca85ff030e05fa0c0c395050e061c2ff8180834f069c5fd42b38566300215bc2b718010ad615a8c00835306a45fd41af835e2fea31dc63b1819151e2e5854683b3097c0ec41d7840a075a2a2c5710a89132e60284cb17fd135e5ff84d71809133660a84cd180904860908bfe824b302c5fd812518090e3e1c78c0487df301460183ef17f50f6e6038c0507b6300a1facc0507ea30421f9cbfb07e630121eecc0507ba301a094cc050252302a08ecbfb023a30121efcc0517f60f7c6034185872a17fc143818483070e5414385ff030e060a0d6c1ad17f506ae0d58bfa836306c45fd41279816049c5ff464798162fec3238c0c8c87302c607864318190466605811918090456605811517f5047e605811f17f519666048bfb0cb2302a32ecc0b181e19745fd46579822302432b8c0a8cb7302c608865b181d197e6088bfb0cbe302a38cc71917fd17be2f78c0a8e2f2ffc60a8717181d1c2e60a870b181d1d8e3b18c0e8e1f302c3878c148e13302c3848c0e8ecf1d9c60747139816303c3898c148e23302c3888bfe8e2b302c5ff8715181d1c6e4a8825f0e9a172c38d496b92d6305239ccc170e72303a3aec75d181d1d2e2ff874d12e20a1c3a5474598021d146064749981a305c3a48c008e8f305c3a38c0085530aa46004741981e305c3a08c008e7f303c39f8c008e77300439d8c0e8eeb1dd4607476d8eda303a3b5c76b181d1dce3b98c0e914b229460848a39146304264bcc01182a325c60743eb980e0fac60843e997f60fa460349af982626bc60b49c79826271c60743fb98220fec60143ff98220ffc5fd487790ee21f43c242ad856a1b84156412197f604846024933934623244994ee992ca25844598ee792721022772c919178b2d744cecbc71789265e4ce8459132d3b8e415882d0e33305438c8c0a9dc31ca43ac4edf832a0644042814307c50ac6158823d056a03746f24edd832a0644042814707c7300c1f18c069db702240428c090d8f1b1c5fe4ed9810e06524a2c94510e6267276bc6490d8a1dca76ac6490d8e3b4e38587748b7b1d0c2de863a9da3106c0e54ecf8d8a1b24604808717f934fe25e84c9082223c469f4ecd8e261b1c3ba4ecb828a0642764c1471c05387e70f86189d8f122423e84109c63236446b85630ce638c4578430583ee0c1423f84609d8b122c0e8823e9d8722c44578e2a992b26f464a4eb9826e3ae2760c8b103721adc75d4ebf84da086c75eca5117c628ea75dc2251aae246a75cc0eb0486062c0698a1717de281a75bc51b07253ad617882ef16dd18de2e08636954f22444f38ba51c0a27de4fb8aa69d6706e41394eb1828a1cc414f4eaf8b7e18da11bc23717f93ab644b8eab83223aa65d18a1f96c6287a753cea11226244423786b71565279e4488b9b13ce2f84752c96112ca3a8e49c8ea1916222cc5594e499c92102270cc0d51c313a7e32a87090ee13a766e4806305593a6e0d8811f1ad606ba559cab308113a6635e875894b7050c2748d5c947b1bcc3ab49fb82861ca467b49eb86ca13bc1e840a996b22d744fd89eb14b628f414c80a904393a5e182840b1b460f4474ac05501be003a749c06b068d3a461a38341005a) (ReplayFast.packedGroup 6 0x9e613c8bfe9327264c60b49919322305a47ac8f5182d23ce4798c1291df305c4778c1284a32ffc1288c0084a72ffc1298c00923b2474609491f923e304a465c8cb182523364668c14918f304c4638c1492cf259c60a42a385463002152c2a518010f3e1e78c0691e3304c4788c1683f707ec60048c99826232460a44c7898e2ffa0e7cbfd039e2ffa0e8cbff03a22ff20e9c1d317f907d65fe81f51801089e1138bfc83ef2ff40fb8c0088ff300c23f8bfc8c6318c4606462d8c5a303230fc61f1819159e6048567181931de60b8c151826303c6458c06928f305c4a38c1490ff3034603887f182d26564ca8c169293305c4a48c148a17305c2858c008a13305c2848c069247248c609447b88f62ff2248cbfd0922300a246cc13091a300a243c48717f9122e5fe848b1805125e6098c03092e2ff2115c22b17f912262448c1288fb11f4609422f845e2ff224acc13092a2ff2269cc1509a63012262c4c5180913262648c1489872ffc2618c14899f30542678bfe92d325a460a496d92da305213ec27d17fd12ee25d8bfe986330246188c108d97302460986cb17f90b8e1718c0485b7301416d8c0285c30b8460142df85be300a1c5c38b180916862d08c0898eb30546428c1286830d0460143438686300a19fc33f18050b5e60182d718090b6660282d918050d1e1a38c0285bb0b74601447988f2300a242c4851805120660984811805313e5fe8cab17f5124e609849318050ff660883fd17f517de2fb8c0a8bf717ec60541f983f22ff22b5c56b18110256604809517f50266604809917f9025e5fe8097180502465fe809117f5096612c8c0084b7096c600424f97fe093c60043c18782301a313c627181918be3178c0c8c6718cc606415d980e05745fd4163980e058c5fd4165981a05945fd415f981a057c5fd46238c4630320bbcc0d02ee301a0b8cc0702e230320adcbfb02b630020b6cc0702da30020b9cc0702e630020b0cbfb02c230020bacc0d02ea30020b7cc0102de30320b3cc01180e059c5fd473d981e305c39e8c0c8b8f171c60645bf981a16fc60546258c4a3032314c629181918ae3158c0c8ad330242b48c0c82d73034603816b17f521a66068869182113462688c1690e330346088871180d05e66068c0702f230020b4cc0d17f605a4600486f982e301c4378c10833f067c5fd43bf877e301a0cdc19b17f50f966038c0307ca2fea1fbcc0517f60fdc60843ed980a0fb460143e1980a0f8460343e7980e30441f38c02913b227460843f997f60fe460143f1980a30441f88c028e1b303c3868bfe985735846054743982e1d0c6064737981a1cdc607425584aa2ffa2fcc5f9181517ce2f98c0a8beb17d46054c1d98122fec60e8c0a9393303c6098c09185630524e2cc1718ee303a3b7c76f181d1dc63b88c0e846708cc5fe423184622ff2363cc090d8e303a114c22917f9165e2cb8c088b3b1674604459b8b3630222cac59518111b266098c0f0d922ff22c7c58f18111b166048c0f0d8a304a367c74d040a15c436746d1840a1d3447e86d08d9b1d342b888fd0d9924964928c12924324846094927924e304a095cbff181604ac602412397fe302c0918bfa833306645fd438d871a301213fc27f17fd0e461c88c0484f709ec5ff4113980a044c5fd428185022ffa13ac27517fd046e5ff811b17f5065e0cb8bfa82232ffc0888bfa822f302c08b8bfe913f227c608464d98122fec3268c0c8c93303c60686491811164e2c98c088c4318846064641981630243208c0c8cab302c60786551811198e6078c090cc62fea330cc0f0cc230424e1cc4f17f5192e6088c090c9630324e0cc111b3a302a327cc11181e193c60646679822303c3338bfa8ca3303c606865117f51996608866517f5194e6088bfb0ca630323afc75f181d1d863b08c0e8ed31da4607489b913630423b2c765181d263e4c78c16935730444d58c16935b304c60789ad182d26e66098c151372303a4d3cc17181e269c60a49bf9826271460849bd9822304c4e18c0e936f304460989b71829268e60b8c13134630524ddcc13137630524d4cc17135230524d2cc11182e269460a49b5982226fc60a49b3982226cc60b49b19822305c4d88c0e92e3304460789bd1829254660a89c1181d23de60789c918211b4e60789b5182d172e47e897111ed0ba647e8571040a1b4a12fc37505d104ce1ba825f030e172c09948fb980e31d45fd412f84be0dd42e58187025d22366498bfa910317fc4468971110122164b888fa8adb15c42b6456f8bfe15ba1cac395111a17fc4424889872a17fc4b8888d1111220e1ca888d12e2220a43dcc1710f6301a469c95111a5234647e88d08c7318e460644d5982a305c26a8c0e87a30f446034c69981231a4605488b872a17fc4b8888a910f0e542ff8971111a221a4a7c95112e2253a4d0c9a1182d323e60b8c07181a323c6074c81982a305c6408c069907305460b8c83181d0a161428bfe86e30dd41b8436f872a0dd41b7436d86da30121b4c36918090f261e48c0687730ee460343c7878e301a1dbc3b7180d0d9e6028367180d0dae1b58c0486e70e541b9496f92de30521e6c3cd180d0f2e1e58c0687870f0c60343c5878a301a19cc33918050cf619e8c02876b0ed46034307980e0c1c601431586320c521ddc3bb180d0c461888c06862f))) (q (q (ReplayFast.packedGroup 6 0x13242084f998d9e08d27cbc4f708213e562f085e51c260afc7c9c78d066d3e4639484e902860a727c7c2bb07113e364cc88c91a393e2e32b8d2a9f13204425b836e95032f1c5404f87928e25ba7c2c5a70b521f043d187849f071e8c2a24f81895a0dca551cba115453dfe30b8f7d8b5617e27bdc2771ced3de6366823c9d8b26ac7624f778b7e20527bac9a51d893dce035808708fe0d1a7b8c7210eb13dbe2668f6d8dee132a7abc6f30dee04aa1e3c30706ca0f1c242834105ae0b6c2088f570f093dae21887a104bd3d9e2778f669ed318f436e86389ecf13d42084f6589fa0f5a7b1c8d91565386602a8e189ec30dd43d0834095bb2b7c56e4f5f83b2321a719ce3303e13d7623c8d029eb735146814f5989ea340a74ac3d11d2a0f5a7abc7bf068e015c2304f5591a624ba7a9c4c7097612141ba4f51828a185a7a7c089010a3d36365823c9e9701ac04480850c963d1a7a4c6431c6f20a444a4a1d8316286450e8be317422944530827304de0a7c0db81b5048638da724c29d053e098c12281e1044a19cc2358e489e8f1b2c2d343d98a1a0f627a2c2d709160d127a1c7c306293d0604287e51e7f065479ecea9112d3cee24488c9137638ea79cc67305aa2cbc79bcb5714d931e64258c789e6b0bac0344f338ad230ac798c7451add3cbe3e782f506693cb6523824c9e5720bc794c79712c93c9e43888a49e4b26ac6954f2392ea257a790c6bd01161fa411182251232112434d81b91c69151e2a385a29e3f0c1c2124f1d89a218f278dc6d10b4d3c662f685a29e2f1d2431e4f158e9218ea697cbb91a5d3c4e04587e7066e225c5408bc717393c465ad8f0f97c62a4a786c34f1d693c2e34f86b90b513c263648e3a9e0f147c2f24f0584820a72781c127001d3c0628f85f29987287466187589dff04d40bc87251b313bf65708a2103213bee16b83409df327dc5fc4ef78d721af40574ef5828e0642779ccb303213bc61a48eef80b20c5a776c64b1a553bae211842906813b8e213843106813b6e38e87250e5205a431d4ed78d3e1ae42d34ed58e3a1c9431e4ed388460d22767c1110236003a766c42906913b1e0e88c869d8b21844514eb7849e0aca757c6cf1c7510961a18425068d3a7e14c8263043d3a7608e88fa9d3737f41a44b6b8efa2e3c5dc8b6a96fb2e845be87bc980f17942908c069d2f15242c44e9383b601a2748c819111e1ff42f04e89900e2e6c5f18b889d07295458bcba1162d39fe668818c9ceb0474676800f060e0d0a734c7d1123138be07481a6982f231448a4aab97aa2aac2044c1583e238bc2044c1384823a12606c75b181330f41394c078bca17842918e1298031efc4424bff840a228243bcc0d10ee301a156c2ad180124ce6098c151266305a4cbc997182d2ff67718bfe856330245fe82b11801303e76d8c0e928b303460a8945182d399e6078c13181a3b5c6044e6597fa30546048c0f1daa3032605cc151da6303a2decc0b182e16f46064e5d98263b3c6074d3f982a305c69f8c129c9f302c60a8c0f17fa3b346044c039d8e304a182cbfd1806301c1828c00992b2ffc5fe8ec5180530466088c0f192a3052602ceb7180918de605863718191d366028e7f182502a63a680a89a0330446808c0689072ff42418c129bf3304c6fc8c009c7b304473a8c0e9bfb302471e8c029bdf300c60a8dfd180134b65ff8def180115c66048c0b1d123032102cc0d1a5a30420c3c205030e15c472e4861982e2184608423984722ff24cdcc17181e30444cd8c009b9308146e48c009c97081474e8c00891f123c60049eb980e27ac6024e259c4a3012723cc03180e3a5c6024dff9bfe301270bce931805384660b8c031d0630126f8cc05180239a46014c6f9822300c6378c0497f730446028c03181a399c60745fd98162fec2fe8c049bd730147278c169bd330046078e11182d37966028e651801376e6008deb1805374e6048de517f90dd61ba8e911805373e6008c0b1d362fea6e1cdf117f936e65fe8e17180536d66028c171c962ff22ffcc0b1d5e303218ccdc3181102de18c8571040a02da280c3190ae2061c2804287830e0a1c2ff8e469b5f302c6078e9f181121966028c07182221946014da3980a301c6d18c029a77304460b8d3b180936a66068c17180e36e46004c21981a30846054645981619146084ced97f633b46014cb597f632d45fe4d159816302468a8c0c9b4f30046da8bfe984f2fec6018de9180123f660b88fd184d364e6068c111b26302a657cbfd195e2fea69ec2051a7936766088c07182e376c6014d0d982234345fd4d6b97f630046d48c0c9ac7300c6038bfb1ba630026b0cbfb180e369c6004d51981630345fd8daf180124c6609828712622ff269ccd6317f534a65fd8d6b1801335e5fe828719ad32de6008cb717f9346e6028d1b1805326e6058c9b1811347669c8c169a0734a45ff4cdb97f63544607486d982e21b460848a9982e301c4548c109973340c5fe44bf897e2ffa455cc1111563052655cbfb040a336c6004c999932305a649cbfb19723002645cc11180e347460b4c71982231c4602487990f2303243ecc0d10fa301a433cc1110ce305a435cc1110d6301a642cdcf181921ce6068873182d21d66038875182d30fe61f8c1090c730344318c109297252c60b427784ee2ffa141c28317fd) (ReplayFast.packedGroup 6 0x4352867c9a9219d3d761f18f5ca0970fbc825503b87de40ea819c3dd2065406e1ee901a9dcf0f747734ffd87d23ff288dc9c71ff93fa64d78fe89c230fb47084c979372325a732c9511cc90c1628383049be30fb46f85119824635426d4c1791b5127ae1ee89eaa22f26b44e244d5934e13522fec65f0bf944561f38d2a9b4f04446d3511387ea22aa768c0211da1444627d83d4a21f32bc08a8cb4a20311ec27b9100a21b340c23d84f70a393ece38e87251f65442e6208ea4a2131b747e551078a32144c8808d02a20b05cc007510382ea003a781c1171e0544060fb8460a1ff03f437b9090a1fb07dc15a50fb89f605e41eb50f982de003a87bc955131143d60028564a1e7170431c50f185da38d2877c8b312b943b63858feca1d7243c19b50e985da0cd2873c7091fd9439658585b8a1c741e47d550e18e4e33da86fc2bd07052cb67398b2d044543761a68ab0a1b70f5c06f8370a1b30aec19b50d783c21c8c14f50d5a19a434e2648d1ca1a307ac14f50cf899212f468e84850a39433628e90cb897a370a864c25f0685431e35e8ee0a18b0d1c035818ca18711546814f5d9eba4172860c947188d42fe2d585e0a17b14e44a18bcf15c5428623d90a0a1771a7c35c8c0aa173229c3e085a294cb1a7c35c877294a315bc2d04a43a1621d54122824316b62d945f18ae114a229945218273053e081c84f50b788a6340a85ac69f0d7a1dd2859c07f057a2a4a858c26f053a35345274e6d8a4637ec73685e48fdb13a43aa87ed16b2235c42b8be197de2f82857c51d084613642078498a15b06d413950ab8a9e1622854c5e5214f394c2c550a58e4e3a62851cd0308f2428627c851ca02312ac808850ea13f088c11281df03ba06dc0da8c489bdb17846f685e4a13b14842c5509b92c2259449b8ec312322f345708a431ce6088c0ef8ea4a133236c48c5097990e3ba621581d897db2fbc46a8be197da26325c1cb61023e045447d8b6d996a06ba5b0c1b1035a057465a4aaf85d21dd23f6c6bd0e521bdc3aa8b5b16ca2d645b08be315c22fbc5b18be114862b1459e8bcb12ca258445788b1126e2c0c715877d03c22d9c5b6869d17a22e545c18aaf1dd211a42738e731232112c192857b0fd942563948fd0a1270d2c1c150918d72423e7ea8194a11b13f482b899907ae037c25bc4b706e1422e82e90898976370a7cdc4f509de3e6a843c1450e4e41da842c1450e4e41c2841c5b903e22c2c518cbb91461420607e86f71b2f365c7654b0797a22c1a83fc4ad06e141f635c875aa0f7022408086b9032a41e66688ee0a0ef1ae467b507582e2003a839c097060e0d1a838c6f320df1d5c836ccd1032141ae1a8893710a2262c77c83aea0d314fc2d149d38efa158c4e98b68a0cf158c1808af716ae29e2831c7ad20c541961788dc0a0c71df43f68b6717a22e0a830cfdd20bf0bc41768dc0a0bb3d6428e505b8a92168a82cc6f30eb5415e27e83d095d32e5457450559c0a3a2a510cae114423eaa829cc2b0c693f5e0a2813d1fae16ea828c0850329413e49a8960a09306bc82481b0a09b02540508d29001e044c0d6504b984e40ec824c11d1a5141068228cb5035e41040d85047823a003a822c11302be06b2597cb2f0ce52c86459896496031cf431e45cf80d6027465a80ab0eae044c35c87e916be06b45d0813511f6057c5908b0110b62c5430b85cf0b15410e0899041823a0594007503f8bc216bc2d68b6ea07b0d841d4503b835e06b40898ceca07311a481bc1df044540c68188de4a06b1d5c3ad87270d72192a819cee7206312e46e1502f916214e2816c491068d40ae47a8dfea0530634813c13507ad409607286389e6f1f7c6364c7198e2021c3304a2b9e6e28aa70bc0851c2d408e242830913d540862f085e50b5a16bc291852516dd407e3a68de49f271e6c7c9501d9bfe131447988d31255406e3a68ee78a3a13d46ff49d983be07740f0800713a227645ea8b95176a2abc7738cb09df70c2477d5019910a24aa80bc243083e341a80ac4fb0a39404e207901188161362807cc3b1431403656a84eaa01713ec7f350098c9e21c44535007810a062a802cb1b15372b8454d5003870a40067878a189fff1cbc14f4ffd9eb23f9a7fdc4891a393fe615f87e115253fde0d881af01aa04c400481849feb01540c24a9395260e227d4cfa9075d3fce3868ff18e761dc27f7c70d1fdb1cdc3b84feb8e1a1dd27f4cfe709f2340a7f3c51d1fcb11f46814fe38b5e344a7f0c6c50b513f7e3428023039933fe0678cfe9fbb0d341c24e078576381a558cab108113f6e2cf85a900b615ba7ecc7271f6216ec2968fd793c22c427eaccd10eb53f4e6fc8d029fa304047e7cd971f553f366cb8fc49e9f01ac7a74fcb84a639da7e4c8f11a053f1e0a38725031e33443a84fc5820206527e1c14719ed3f060a18cf69f7f06dc0dc88c29cb3396430c4fbd805204c258acb5b16be2f8c5d08b15160216242a6854b180d3eee27f8e0a95270cdc5498be314fd3ee623283349f6f05942b64aa997a22aa2644c06b191127365e889cc9f6b16ac3744fb389fe267a7d8c7270e463ebe2dd8d238ce6348c5854fad9ce22d927d5c14303213ea61d883511e193e9e70a81d91f4b08f40158e149f4705bc31d423b83b208ea7cbc4f11f2d3e8612086e89f3f37e47cec4bd1f37)) (q (ReplayFast.packedGroup 6 0x24442348f62a357190429e85f2a35305dc5d4c6411751469e0428fad218d4696004800d0259468e8c18e98a3430024006812d0c8e059404981aea33f047c08a800ea33b05dc18383d6940f0aec0db846b140e072419b519b91263a2c8ccca9b1749465e4dd917f10e6231c7c3517f899234748bf519592ce24aa439c87910e61e128c9cb2f177a23aa013c1b5057a009a8c8c51d097a1164208518f8eaa2d946e6918d853a0a7c121824503be31224b4c9a9099212f44b489970821462e03581b0a3130ec419a8a81154144f641382bf2279461e0b2815f001d46163ab9183998a225a8c0c85f16d22e428bfc4bd0992104447889bb0e86267a8bec681165d45ee3948756a2f31a0c29d51778c86345a8bac64120a545ce3878d14a2e313f469f516f9ab219cc6828a37026e090c0c88a171a9a0a7414c84e703e145b63ec87cd13b545ae40d9169908222528b3c493137608d479d8e3b22ba231c22e87c7062e3bbc004825f0691459604487e30d7220ac44c8ba5174638fc669916320fa1d6437787231ab1458e0ca819301da03e409e8d04a2c326bc708515f83f2340a8aecf611c75456e39b9159985635ba8abc7090ee94556017800ea2a71b546b75151835a06c40b2815f229f02840074d758d7635d4447514d835a06c40af8cec9b7711c435f8ec11b75452e0a19149912e451e7548192a28b371472148098c4a17cc01a853d1011450e36289c70ed545067508ea7165e2f34558846f036e108289fc823115e44f64488b35966a2e72404c7c10ad21e14007880901ae1ba289dc6251e3144e607b81b5031644de8078272a26b06e435b88b10d1244ce51d821c9b8b0d241a387a31b8944c63f187e7225f124c1a4512d8e6e44b461587090bf217cc06a8035001d44b60309052a25713847c15049938e1f8c44c501d98561cdc31d4f83848a24e455d4f778d563cce46c89189ceb2cbc6ac8c57058a3412727c7090bf137de29f8e429a7730ac2fb4bef823204a40074be380763e0a5eac05f068d2f4e61585f70bf214fc29e86d50db218d40308567001e1e1406f8f7697a314f42d14bc78bf21b5431d4bb98dee1aec3ad8b5b16be30ec6658ce1176f09cc4b281b717571a1c6f34ba98ad22e866158638972b00b40178b8d872617dc25c85bf06e52e063a6851c96ff2e045bf4b8b935e267c5c4c8f11bfd2e1e0bb83d700ce18f25c0c6f7105603f40ca8a191966287c6658b5f174625943ad890b11312dfe37b882b01fa065450c8cb3143e30ec6658b5f174609cc4b2875b0cf6107c6f34b7b898a368a5bcc3d516ee204c2e0837096ef1c442fc4b758efe40721e3c3dd078d2dce4d58d3a96e319047994b57822639d256fc9511c9d2b3656f8acc94232b7c5084a2d95be28b2537cadf14dd2a3e56f8a8e946f2b7c51b4b2f96ae2cba5aacb5716a92c3e5ab8b0e95ef2d5c57b4aeb96ae2baa51acb5714692c365ca8b0c95eb2e5457a4a6b972a29aa545cb95151529de5ca8a7696d32ee46fb4abf97722afa204cbb9081127565dc89d496cf2ee45db4b6397722eaa579cbb915e52b9e5dc8ae694d32ee45344a75977229d2599cbd516652af65ea8abc800f2f540034b4597aa2f4a598cbd517512c265ea8b0895cb2f545724a2597aa2892577cbd116612b865e88aee94e32f44538444b95c2112a210cae10841014e5708052804f2b840134a5995c2296234ecb630d392b3e5b18ace81a72d8c06949f996c627e24f6cb6313d92c665b18b1896472d8c5914a5796c6295a5a0cba1168127a65d089e896772f1c59d4b35978e2cd2594cbc716512b065e38ac0955b2f1c5564a01978e28024facbc713e927465e389d0900f2f8c403479d97c61e72344cbe30d1112a65f184a894172f8c50549ff97c627fa4f2cbe313c92cfe5f78b3e96732fbc59c4ad397de2b4a55ccbef157127f65f789fc93e32fbc4f848079712201a5a1cb8d100d2d065c58806967f2e1c40347bd96fe1ef259ecb810f792cee5bd87bc96732de43de479d96e61e7259bcb770f392cd65ba879c8efb2dc43be4b3396d21df2598cb670ef91a765a1869c96572d1434e4b2996821a72569cb3d0d392b4659f869c8d132ccc3444acf96721a22562cb370d112b0e59d868895832cd43444673966219ca55fcb2b0ce52af6594867289532b442544abb95a612a255ccacf0951112e562844a956f2b0c2254ab59582112a556cabf0895108655e842094172ad42104a0995761082503cab90841280655b842088132ab420440d39416034a4ffca0901a527f650380d280a7280402949f993fe014a4fac9fd00a527c64fc8052804f27d401349e593ca009a4f6c9f1004d27a64f6802693a327a4013400793a2001a0c1ccaf022632d48244181830600340c045cf8b9e313a736c82f1cd942063939080a03b407426643c7901a0f1a69fc9a31a7d44a64d1896e8ae319042b84f3382ea3cca6ebc0711bad43860a290e09d93216c7644f499e92193a7a9cf53099531de4d18c769907268c6414e7587ca39d2723c3db1c8d30be34f8c2ea24f3e6c8664fd781963f5a826d04d2091408e1ed90229df70f6c77d512593763e7a7b9c0891ee5448e0808e2e9c9f19547274c938e52324a7b0cee31ec1362e35e8d8a99b71af466d4c7389ba31ca890c95121d9447e32190e6a23b19247f750d59352) (q (ReplayFast.packedGroup 6 0x161c0b384fb035a0454092919f00b2015c1eb83cf1d0a30fc25ac4b506e1161e32f85fd23d24954092865f0bfa443c6e791e900d6495408a8ced08e21fa48cf803f02461aec2c387251d322d945af8a871d0227bc19b8335244a088c112858b1c8a0afc17681b92401161e32f91e90bfa443c6e7806b24aa03a40918e19022a33b48cf803f00b6495c1028787107611c43f486bb1e42294c54a8bf324b22f345e48a871d0227bc19a92250446463c11282ed037238d439088d90d3226342c384df23d614ea92cc4711232246c7bb88d711b61fb47458e2b165e0d4440f8baf06fe0aec4624f2188e23c8292bc4710fd21aec4538ed5136a1bdc760875516ca2d745438e81133a0cd411189191eee111c71a52559b9e443c35d8c27035a02dc09a816922aa1c9442d85f71c8616ac37586171b061d42790cccf133a3c82887d10f1b9d1fb60dc86f104e517f62fe87ed1f1726fc7c55253927226225b3cb670495494612588eb16cf2d9c52347ed8cbe1fb491b524f8e262342926c1ab193623ea79ac44503e11fb62fe91e90cbe1ca43f68d2b136a49340748123023e04548cf86f711f600fc04a8b6d0d7a1d545ad8b5d187609cc1379229036a06dc122824303c223646288ab1165210d423484e7155a15240ff8f34a49b197c2fe87ed248d492e27092499272262a901ce2b1006480a923c1b1035a490e05088fa8fdb17f48f4865f248603a4091811f022a04948cf803f012a1fb45b69247026a017442d84870d3e22ac39486f724921d52243c4870479492627487290dee2d6c5b28b591876332c4fb8dcd197a09cc14f898d03661a6c46d8c871c663a9424881c310623ea23f6d243233e00fc091812501d21af43f648d192de10b446852478cbe467c04a811f230e15a45d0924597a20812921c5fd0cbe490c05581b0a48749148f485fd2486055432f88ab0d7a13a439486f70eaa2d946e68e81053a091412181b100d602b4238909ea48b17f4921865f036206b404a818501c22dda921c65f22a14906125856315ea29222fec5fd0cbe48da91fc14b247b090c14e523b9856393a911c713244548e60f888eb146e2efa91bc8f71a5548d607080df0bee2f8c1c95233812206ba918c1b90dfa09ca734cb2f1c5639a462b522f92363b0c48c5225836a02041125221869e03c41c24a0191621bf44b245fd8cbe487432f85fd022a467c500816316da1aec910803f024603a48f487291d322d6c5ae8c3b244a48a4455522d918a14ec915caeb175d48a637b922784de09cc1218c7ca44b07842a588d91651280691085fd233e00fc091812523d2197c500921ca44725bc8db85f29403216c0aa84e90e521ae43ac8b6516be2d645ae8dcd1b5632f414e829f0c32185c4c6898b048a090c34d854d1002236c8ee85b9161628c45b48abf081207c416581b9116a11bc50052218bfa467c01f8123024a045408f80e90cbe461c90e8b6d0d723c9c3f6d1e90cbe48743f688aaa43f25bc37185f28fdb13a439486f70fda1d5440f883116b62d6461d8cbd04e609bc0da81b90486278471688570ef9480e3fa83848bfb17f432f81aca31f11bc6c9c1b704491916475898c8bfb47a432f81350c8a364c90e86b9231e057447d81b122aa480c2fe518f8e52463c3ac52199a8a0cfa8c7cb6516be2d646e68dab197a48626c9c6450cbe057c8c3816b1b2606c2684c2d90691191632f86452439290e004800b0309191632291e90cbe22ac39481350d721d645b28dcd16be36ac5ac8cbd243223ec008815d24362d744ce8b5b1996290c0ae8135036247bc8aa87e908e217dc48c85ab1302185a521ce811b9a1ae4394829d053e435c0ee81df1a121bdc122918f14863a92684c1b11a1247ba90cc85b09d2186430b898b053a15342a785ab019e20042fb85b923ba2c2c0088b690f0e1512322c65f1156197c90e815f2436461c008816b02ca04d48f48645243148764df8d2aa43732d40d8521989d21ca435c875516ca37345ae899d1d02435c90c81b1229a342603587e908e20894684891aa43313a4394875516ca373414f81df03ba435c14e87ed048a463c521cea108de06dc210837d1485191632f86eb0c8a06c290bc9b71a55485641d88a4a4273414908c6ef1ab1483e1a780c1070948363688c68a4170af41c450c9884a4322904c7e923e22462903c7410ee1481657b8bbca40700bc8fc52018a7647fe0f98a3715d947f66c78bbf11d9364e8aa802d1b263e067c08392a3f714f48fcc6d70bed47de29e8860a3eb134445251f38ff625828f8c08b04460cd422282f111d947be0d881ad02ba33b28f6c2bd066d121e11b848703b147ae5748ddca3d326cc32f8d2aa3cf20ac44a51e58da6428a8f1c6d3138947860448f3ea3bf2c3c5464e2589de38928eec9e1162216e28edcb690ab627528ecc7590eae1aec37b908aa3af3b9c8eac4791bfd474e34f86bb092a38ea8e8c4fd10f60f528e7c9af097a3e7460191cd91e208d28e5c4fd10f60f5a8e4c0870d7e46f28e3c7e51ae50f1e1eb83c7079d471636e8770a387017c02e8460a3833e7447889a9046946fe2e18c68a37b1f8c2c5515580aa45528ddc3cf07aa1f0c44051b98fc6021c79f51b7918e1512069c149069e090c06991b5954a0eb28d9c8471082315a8d8cd451f3946be3788672a35b1f8c8d14f639236) (ReplayFast.packedGroup 6 0x3a825bcc39906fd22a695b8b79136622a25bcc8ab0b0e1ae45ca80970fd2022493e8135187e4adc27d90ff25221d6438e8725056621c41288b78a56f499c5ca80970b0e22ac614c6b90fd2022493e813f027230a2900c9b5228b433476ac4f71f3930a604487e90d7243fc94880890fd21ae483e87590dd61bbc3908e430ce6147c4f0858b01f239c45824b95812e161c04487e9187e1ae407481951436333c5408aff0b12162c5ca8471066e0cd47c9822504460af40268685088a1a649004b95812e161c0448c3f172a26cc86a90ff22192e5604b87e90b0e1ae404480e9032a286c57f85890a9232cc5af8c3f172a1d64392817910e23b52609c9b309fe14725cac587012e022435c87e901d2065450d8aff0b1616246598b5f150234ac45289b3136a42443ac8fc321fe1bbc39082051e0635643c3803f15d22bd429d8565057a1eec19948378b5617da04bc097187e37c428c8587012e30fc35c9267228a4ae426588651ede1d6c5ad8c3b16ca38fc5af89ef182603ac07b8dff086a4a946d58ccb114a30a441d8187106e4adc5ca4837810e051c39286190c2e153c2a585ab13aa3a942fb8b8f0fee147c4ef8836982713147cb8dff099621942c38087031a304c0a381fb24d6061c5cacb9501654ae65f780e90b0e021c9528f570eb62d9471f818d026a4ae40a384fb060e0e3c1e752b99be2146495bc8a524d6081402c92b585b60d02959cdff03ee3de28a2cc3f0922025c8189267228a21942628f971bfe07dc15688ff1b7230a2958c1d9001205fa47fc0df01c223fc6024c29914a30a49354c13831a09bc09a8c12a28b124408c8bef1b724512957c8b3127224dc6e052ad9a0635141e783d7101a340c25d8d45079e0d1c0c38370a557127c12652a99e221d6a953cf0f07114a7e43890faa5371e043bf888aa5271bbc3394c2986920d1c3e1888b101623fe5f185f6812f499c61f858711fe03a4614806b010e1244952809716b62d9461d8e3f03224a4c94a929b1a054a4e09a8491187e161c0a39293234a22941a4834710d200cc096831701ae13dc22d8e84a5271244781914583ea3de204bc6b920fa1d6437b871d0e4a3c0c0ba8096985323fc35c858701d206546598b5f0eb230a4848871d14362bfc6678c3f1f861c8469589b521fe1bbc7818abd139e00fc0ba8a2f15e22b8c69b88a5040a1e1c29d8023012e0894234827583e6087204bc491012e07d413a8c86985330fc2c384fb222a26cc4da872521fe21c48ce8f0291ff30fc2c388ff00d6021c2489293253e4a9c83e86eb1a56451461489b2a28b451445252a78b0e2d9471f8191026a051c24888a506920d1c10287a305c20b7c2fb86290b82003c0fa830b056a13c420852a5936a37ba94fd2930b0e23fc03e8071010e30fc35c80fd01da44344f089b3136a4a7c83e875925431bbc3908672a53f30fc2c3808701fa44344da89b300fa01c407689e118a20624248806b0d722d6c5b28b5d199627dc4ce929f25422292951c9d516161c9442d85b90c2d4a8641d8e03068e0bac1d883ad09ca0dec55888b3122225dc4ae529f8fba1f4445283470efa20ec175929d86a20eb2949c58711fe021c248806b222a4a4c4da8b5b18764a5468180fd25371bdc13981b325331b3411f52959a8a3dca47fc6b90b0e23fc94a81952122286450d8cb30dd62bfc5af8d2b0bf2390c3ac89b3136a16ac28f88a50e421bbc2c5883b1ab21f743e889db16060d4440f8806a52b161c07e9295252f26cc85152958b0e03e407688ff0d724a5c93e813f1a0a4a5483e87590e4234ac6ac86ef13694a5647f85870d724a5c93e813f1f8603e40768b5f16ba27bc4ce85890b1634ac4529277136a20ec10285510f0e4a5294bc5870d723f0c07c80ed0fba1f4469588a5136a20ec102929520fa1d6437586ef0e4217e47218d590b82150c682803f001d4a5607c80ed16ca2d7c71f8193027e27544f08b0b0efa0d4440f89370b6e2d0247fc6b90b0e44544d989b521fe4a4c5b28e3f032a23fc9485293a22a26cc35c87590e4a3c9a948cb5f13de162c28f928f8e22390a946c79722f123fe07c80ed0d721f743e888a5107621c4392875919ee2d6c5ac8141199632f44f0877d103e24dc4c288ff12b94a2e4f78588a51314ec943cae91ab109d613a82aea50b0c1c0b983d6a5071c845594fc38e4a3f0a940c0ed18a130a635c907d0eb21bac3928c28a4ff360c309527d832633e450d86eb15fe390c28f858aa4f7377453582d2a4f304e4076834f2006064293bc007139a2bc457185650eee235c8bc8910a4eb162c28f9273a3f2390a938c00714e5219688a88a50a322192937c54b1b7d49b64008960a4d722941a482db040930fe2c3926724d21ae42c392671dc22d7c6d58b651c7e1ca4452883b10e230fc8438f51028a01ac04380890b56064424880e91b8a17da934c6b91dc22d946e68729028627ec274806b010e022414f849103b63de2933c9b31a55499637585f2a4c704d40c852618dde1c8c597465f81da06422fec69711d9161e2fe865f0b0e497a901c98b2406263292fcdcf012a02848cf8d29035949162b49244a4bb1bac721525b8e123fc22c3c65f0b0e48da92cc7090ee1495e0f9830324ab29dc51945878cbe161c90e51eb8e4a1d628f4c10321593c861a482d91a51161e2fe865f1b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x31d497e908122ce1a7c87052ff89d20ec2778c7a111e23bc297ec097137e4bee2498d031fce4be622a84591ec224aa63ac587012e26fc4518d2b1382051c2498fd301fa06346598b5f18261aec63a52f79a4616e263ac493137e3f0c3ad88610dee31d494ac8f11f39304e9008c130dee1c943ab5029871a0d0a507cd011145142e00f8d7e8a0b14142858410812f161c50780892052025c94a8dfe9b4b090c13740978b0e283c043808900fa01c40359029012e270435c8f6f028e133497b907d16b62d945af8b5916ba30ec6658dcd1b5632f44ce92f90e4e132c07592ed000e27546288a2f17ae37fc21a92fb048a369297dc29d053209b426e81f115621a6c459841712294be62628491099637fc1a481f705b23d7a97bc58720523dbc507807d00e2025c4e0907d16b62d945af8b591876332c6e68dab197a4bdc26592ed1bfe09bc21a8243048a27546288bd71b4b2ac44598da487230e441a452eda5da090c7c852f78b0e41f45ad8c3b141e021c044849100d640a42658dff04e607dc97ac1b3190d283e2c380971382421c50752f3a50e45e26bfcd7f021d4bc626d8d1d10b62632977c54f259117f648c85fd0b114bb60a2872710b613a47a886191316153c49b91dca4ab49540f84a0fa052283c26652eba4e20c0a974c33725cf2a0450d52e594de2bb2971c93912bd4b860078db91a114aee4d988a29b7710d46ff4a0fa052025c4e086b90b0e4aec97084fb25c64b943ac8cf716be2d7409a8141027627bc4ce92e713c227545768a0f021e4ba43f484711e6e36ea974cb7b1136475a973c0f709954b9639292caa5c71ae497084fb2062226c4d987250eb233dc5b28b5f026a050409d8a8713de2dec1eb87e909960bac2c580f7066a0ccc628846d0f3629b416a52e19ede051c67c52df801e073c64352dd84a60aca96dcdcb1baa064a96cc9e306054b561018c86a59726cc904c86f114540a69048587012e270481480fd0d724b42964d1ff0c314ade37891af1c6627841218298a53310d47ce52098b0e40a407e809713821ae49049299010e4adc3f4819508e2286c6678a8115fe08941119225066e0cd4731858b0b1206e415f8051088a4b1e181853b15d629e295ecd4507ad4ade04b89c12412161c81480fd25964a62956d1e90fda312a94cc587205203f435c92010dee30cc5ad8c3b04e606cc956806b0112124494c52ada052480487f8586a413161c04b89c120521ae407e8147032232cc5af8c33240203f40a3819114362bfc35c80871cc632cc5af8c33133a2a046678e9921223f0c38f86f1258e2cbc2388bbd241149d64599274a16f152c2a79212a053025c4e086b90b0e40a43938145216e022467b50b78b0e42dc0439029012e421c4e050b7a16e161c04b89c120521244843806b252f3d6c1a350b78b0e025c4e0902924d24a5c0449086a053025c4e086b90b0e40a404492ad256e42dc74c8b6516be2a1c74089ef1bb142de39289b310de304c85b8fb2a56f4ab427d8587205202243f4809713821ae4886889b13661c943ac8cf716ca2d7c09a814102762a1c71f89ef256e0f541eb81951cc6093c128837105d603e43f8833313c20afc3be52ad8b0e40a404487e9012e270435c81470326285c50d8cb319de333c5408aff133a2d7c6ec85890a964af2814c0970b0e40a427d92c91eba226c96a8519255a05b468184c7001e35141ba82e106814b5627d84911a0635141eb92c3868e05b46dc50298b0e025c4e0902901f203b435c8147258601ac0438071221a12444d983470e4a216c175875916ca2d7c4fb8dab075a0d4495150298d724b547ae889b13661c943ac8b651c7e13ec6818d45252a40a296bc13503194b5635c8147258606440438cb3221a2d7c8f589b2a5a7363c8d752d18e4e05148368758a59b1c743ac52cba59626d49668e99259f2d9471f8ed8a59b1c946ce52cb810e1ae437b907d16b62d945af8c3b1c7e27bc3f691e9031a050409d89e115da372c2a58672a59313ec942889b1eb94b1e0ca8a1b199e463c50b8cef14323c3c0a38cf91d1a1bc438f8b2f14f229b47ce843515620d347ee837f0f2a315c169885300024b1618083ac9bb31fa4238858b044a0cdc7c9868500460aec6ec52c39f864a5a960ce3305320a7c12284eaa57b02243f481470d72480487f910d136649f6392885b1d921d4470292931d42363c93ac46d1235313630c83ad0a960d3c62651ff9076228a61fc37f11530d444ed40978b0e30fc04b8089115249f493a84cb1a5611c43f486b9136626d4392875916ca2d7c5ae8e8113de267491282230b123ddc79b89191b76013c46d91fea4eb49f42c38097011222a495e87e9187e1ae481889b30e4a1d645af89ef24e949f67938587012e22a47b792bd2582132c695847101121fa435c89b524fa1d6c848813f02722d945ae80f7150e3a044ce89cd066e463c79b8a6705a94b062c3809711523dbc95e80890fd230fc35c9031240226cc265927d0eb6424409f813916be2d7407b89ef133a27342c4858b15c649dc33888d90a7622bc48852bf82e613ec0fa82aca57b22a42c3809701d2022495dcf6f21214ae665b8d02a56f3a14948c1f71a052dde6158b769cd307d40074b95857a1fa42c4858b0a52356457a85650ef6235c3dd833314fa07246778bc9075639a4488834d08ce) (ReplayFast.packedGroup 6 0x14f432b85f717de15a499492449d7b3af4112536f9d022b0a9b6c46d064e37741bf834f1a094dae4e991dd05e20d3c1d6536989d226329b3ceb506654d964ed936303da37729b1c9db1606377446d89889df33ea477c8e2ca6c30cdc19a935f857e3ad29aec97b1bba22cc4af535b94c62fda480ca17196632f45af87550d461abc581890113114d664598dc0a6af2aa451181caa6ab257c4bb8910920324044af53538d5e3562796c7210e521bdc50c8a171876332c677827304de4d34796885712f2276c9a8c95f116235629a7c2bd057631229a6c8af106225926b8c0fd0dee0e141c4827312ca0d4420e87990d0e35c29a5c7450c79442688480971f154d26035869f0b4d4d1e2b49158a68b1c4468a5343957e070c4ea5109812e195c695910913694a8e312870f23554a3e4f091af0eb5442604b8657114a20ec69585870a32144c9478725028e437494d910909d244ec835806b25c6064407680f92546010c0228eb126830ec499acaa314c14a8e39289e1264e2d7c6d592a2a213131c681883b0b363a3474c933500d62d7c1a48dab04be186429f905a8b37340c0fb859b1e0609fc04c8c868b37340c0fb91090b354cfe1298e848b374cf42fb8e150b36321a99ec27f050617e299ad13b00d6021497181f70322321c07482831f964cc636e85f8a51f025c32b88a5251e025c32b88a51a56144c102853d265e4cc499b84e90e52161c99a8787107603f437b81912677286450b8cb31e1e32f45af920326731abc3aa53378a7a1d14159817502de18c4315800f0b4600a42fb5335826a050c999c74505654cc625784d904f609f4721532f885a10a43d253278eae1d643519292a5c7285c6598d8116be18643ac85491dad44ee0c98cf71d1a366450b86eb1b02186430b85490b563b5c2fc80991e05437607e913a9e5b381470186f70e423a844af897d1f52000c0e08ce69ad31bdc26d8f9708263cb433886a31ad13cb637b8f2d0d5e38b45f88bf9150e4cba796c6f70eaa4c9c5ad8a81265d2de63578673032a278450b8a1b197a2de218dc4db1f2e104c18d8a53152a2f94137827325c60af40e1837f157e0d34796431b950226749978a9f17e22de44f08d05162219cc2db88b10636245446b89750efa257c1a8881f16822f9a18dc4671bba24e41a6895f07562fac18d8a9b06fd2de654082bd21ba070c1398a55152e2de41bf8467069a0d441cc8d8f0efa1f4c19950dd857a2a0455f89cf148e2b8c29989d121ba2a6454b8a5717ce09bc126840712723a944c3895f103e3b0a997cc3b1e1e332c137827321ba4b8e6828d87149222c4971824ca1bb0af40e18b7906fe2cbc23390dca65b33bc65e8fa9037a38b2947c2050a7a195c991928f2657081429e86571e0615a4994c6d10b3d4c9e5f98b5d1c5a1bbc3aa4d699c5a35a43aa4b7996f20cba992c7d3160543c615e81bd21e20cba991c2050a7a195c9228f031a75491632b8099248944ee37b906e98eb1af48474b739bfa18942d14a5b8a7a46ac721913b0b8237f204bc58714b63dbc63a80971e4a27045b989ab264602243a68dff032623c4659823516be1a7c3a987270d9e40c2991ca5b18ea025c8b053219a8a0d0298fc48f1b454c7607b8c50a63707dc156531991d64bb649b898498eb025c63a8a5b137e406a63acc7514b6133263ac097137e31d43928587028e296c7b787571b322d945af8b59010e01f46e68dab197a40c497684ca98eb025c9864a5b94b6025c4df8c7524114c5e91e85b8a60315342a78c57057e0cdc1998439060531d62c38097261a31d452d91d9260248040a28725137e022426780fd032a32cc5af8a171b02286478788a3107634047a886190f0e231c2a6854b0a9e474c3a986f122de2cbc15e8c57100a0dfa980c58718ea025c52d89bf01124c348ec84cf01fa06546598b5f0e4a1aec3a986eb11463404463896f0962300c98051d9937e02248ec9208a62b0afc19951d98e4a47645b28e3f032a064c07e81452015372e71a89cf0002153c5718dcaa62728bc0f851959c662cbc86e8d409b2711ac6c94c13949a2c4252dc58718ea022404b89bf261a051c52d8fe901fa06546598b5f18261aec8708cf719f213fc38e86f7097a3e7460188f1232a32fa609cfe9092a304c3938fc121021a7c8e753118e4e3f0252dc587012e4c340a389bf18ea0224392885b261e4c4407e81951c3e38847e18d99142e152c35686f71a9a35649008f91161a296c12183510b714c468868fc114b6064c6cc86a1069e0d342678a1725263534526824b1f214c3e35d8fc2a61b270490e530b9b72003c0e7823ea613153c4f8530793823c9a982c48112553bc6778915ca60723c42614ef18efe08d47788e3aa5431a843568d58a1871d64950875a98eb025c2c389bf092634ac45189c1107631d40358349068e0bac3e190c3260636746808d450f424062981c0fd00fa01c404381470322285c6598cef1b022d7c60992fd8e4e186462685790ea5430e861851c98eb025c4df8d2b1382228c249858718ea3674680872525fa03f49809015028a06346598b5f23b2449a980c7872602231c75753018d7603f439286f70ea62d6c5b28b5f1876332c71f89ef0fda47a4139818d036e050409d89e115da2ec46e58ca90a9a152c58152fd812e26fc7ae4c75812e26fc69589c10b0e)) (q (ReplayFast.packedGroup 6 0x32cc6678a8116be491435e808508e23a643ad822504461c7c37792931c6a43c45168403039949165d481470636491299bc7471f954cae3a382b4a48b195c78181f5277e03a4450883b22761c7439284ff1f952ea618d8f0302ea2ea432b93bf265622825d4d24517510c6e04b83f501d2469437b831b028e43740c8871d0e4a286427f8c3b04de09041598be581aa05fa18dc09707ea46941fd831b27ce2f9277cc8d51ad3267448c4be58cae4efc45082050a7a41d218dc31b0cae025c1fd83f5277e03a445084d1040a14f43a28be50322167c2d489010c62374c26d80d705652f9629e878710761bdc34f8c2b0be61b6c99b84db1f2e104c480818b00de01ec5f28fa911622a7c77c8c3b0e42361c1394901943224045bccf0f103d0c6e09c813f0dee025c1fa865707f64efc07488a11076134410287870a7a4f7c2d4806b1ba64cec06b93371f2e35a4209872116f20c6a9efc7450a7a1e1c41d8139027e04d434f8c2b0be635bc36d8549266e0c6c03d89d518a230cc5858b5b16b216dc9cf93de86371bdc6b4872106354f9e01480b0a7cb04dc6254f338d4e3cca9f1c8b10d66246a9f0c7430c754f7e75a8c570fa6235c59c53dd8a96236430c898d16462fda9edc07d13c93cb67968ab0a7b338b49ebc85718ad4f565978bdb12814f4e3ef92e3857e1e7289dd13b032201ac97153d180fa34129e7cc2b279b1d1431d53cb80ca0ad29e4c74322e9207e1a8881f07094e7e428939ea78f43dc48853c5857a0cca7d6cfad0eb11a264588688a7870afc1c453c18e3a39da9dfc51b012d3cb61a78c5092031bdc50c8f2d19964d344804be597ca1d545ad8b6516ba332c4fb899d12be3ea44b993be97cb4f047d4885710a225fc4bc8c5712be31445f2834f133a0ea4488832312294f0654f8aa1199626744af8975277f24441968914a677139426f813f02720e841cd934f06fe2a5454c8a8114ae0cbc137846d19cd240650c8ccb2676215c48053bd8d8e02bc2d353bb95520bcc4e653b98a8a17ca9dbcb0f0b714ed6003835915554ece49b87f912c14ec629e859ea75f30ac31d53ad9bb6340a9d5c65b24b54ea639f8770a74f3c3c54f53a58be600d42a253a397c60d0a9d0c9e103c6363a636c7dd18d94e7e1a8881f126e201a9cec5f91ade46942b6539b86860d242278316a73306cc70a5397828e1cc427486170c320ec4758829d019e15342a784450b720c044f18b10a72b24dc4b053938d8e4e42360c8d90d814e4639d876ca4e349c4180512da25a40729c7cc2b0be9025e04b865b246d4e363638774a717303c8ab4c1589d21cc40a3818b142e286c6a68cef197a2a047588ec9076238141d7898d0d3601341a7934f066e11b42388c14a7131cec6d75387a5264e166028672a6ff4e0c9bf806f00f627829c1c0ed027606429c0c0bd13c14dfe0ca819301da03e40a089e0a6fb1a7c986c2371972080a8d4c1791e293c2e09a81431e293016357875a96a71cd4493cabf16a5161e3a18634812f161c04b865724cd21968d48bee8b0f025c2c386571155161e04b86571a56161c4df459b87aa017c1e845878b3630143928587012e195c49388a5107634043c3853d1e163a645ad8b6516be2d6461d8e811c7e36ac65e907510ca132c32b872520ea1af437b930c90cb195c43281191bf94c36035918f0cae11c41128223036a06e4716844124e603a45f7937d007e04ec6828ddd093e09ba95fc00b001a02c283ac6d10b513c2e04b8657114a340429e8f0b1ba604642e285f69e17025c32b88a51a0214f4435883b0b0e3c2c2d18759261a4afc2b74f8b8a7e34460bb9074906f1a946ac459b812e3e2c04b8657114a301439280970cae249c680853d0b361d5c3ac8e990dd63c2c2f98e4301b6374a2cdc097124e340429e86571076344460287250b0e2d7c6d5930d0b3604d40b986171e0620da2cdc0970cae249c6958c051a22340429e85870e4a20ec986859b16ca38fc9bf905101d249ca9bfc92709f6025c680853d0cae49cc04b89271a0214f432b8f030136168c03282aca61b2d7c6d58b651c7e05147a885ab0bee03a49be459b89f614642cd4d11980a161c04b8657124e229437b87250eae2d6c665934d01fa30ec1378b59197a2d7c6d58b651c7e195c41d8d0110d614f49be8135028a4c348f487ed1c5a127c688530d89f61bdc07e875716b630ec13782411d0a07d4986537d831a18649bdc06b20b534460a28141027634429bcca4904994c3637b80fd0eae2d9471f819500d64c1e2b785a2a21338ac4894f6f8e3a1ca40bc863a980b4c1c493c9272212025c32b9112924f025c32b8d2b137e442426580970cae4c3442d8587028e1c948848f6f0eae2d7c6d586190a92249c452880d26e601ac2d1853f0b4e2d9471f86d12212025c32b88a5253634ac9bc8c051bfe131428c82e703b20d1c22d8c86a6f3161c0a3937581d20642493d30d2212025c32b88a51a56161c0a387251ede222c3d387c10f864dd46cc806b1e8e169c4938e16a6eb132c392885b028e1d5c5af8dab0c2e18645ac8cbd16ca38fc9ba9372a6ef1b542fc53758e4a01ac2d386d1008e216c0a3932900f6064407589e125da2be42b153738e4a051c6cc52ed8ab2236497691dca6e31fdc2dc44a9927212a2994c0af20594c3698680972212195c4528c2b040a) (q (ReplayFast.packedGroup 6 0x285c6c08cef1a9a021442d87251d92381430c85490b46169c29f869f025a1d4c05e86f117ca1a640278e3509d239225f2c223043a105c0da8d8f156219cc2ac8c5097530c6c04b83fb07ea4efc5ca8ba9268e4ec42679347028e03a4044818f19662d7c50b8d4d14323c3c50d91a517ca4adc93e53b1812e12542888f9d274b23c44958967273b231c4308998a56f1c9c57f86b90fd2162c2c48e630ea6152c2a792b6a1d3119c87452b78de235647ce84351d164adc3c982bd187d4dc692282b4a68f133c0a380e90112063c50b8d8119de35348d2908317ca12f4264932b9f2e4c6c208529ba77e228494d93a497530c6c2678b95028e0c6c04b83fb07ea4efc0748191142e35346778d8117521c9c841865711422184436853d0b561c3c2f950838e4e051c42d84e91f223d4470286191d620ebc1218699009e0d448414ba9972a025c1fa91a517ca0c6c5d4927d89fe4cac922c1f71f392ea65ca8097028e03a40c88cb316be285c6c08cef14323c3c32b831b07f60fd49df885b0e4a3b2430c86171c0a152492286cb17523d1c79d802b03b149162d580e90eb21d5c35186af0dd62cbc6ac85f315622c3429f82bb025a0e2405e93709e3b273c2a989cc972b27049df8be10636133c18d8b9513824efc78e9245012e03a41fd80891f593c7618d8b9513824efc78e92458d72474c45088c704093c7638e809707ea0fec18d8b9513824efc78e870f248949a62a48634a48b27049df88a110d20814463921f0bda00d49ce80d502593c7639080e9011206546598b5f1436267457f8a191e1e1fa42c5875b0a3e1bac37891af0be635642e08ae9243e04b44568011123614ec23684670f263f746c74b9593824efc45082050e1e4cea18dc09707f60c6c0448b950d763c7487080890d763f0c07484ff248a3c0c934871d1f5949a613d93069a5b118c601822303b634b2922c0e920a232cc5af86bb18653c765ca809707f60c6c35d8089277e270478e89fb17c147de2328ab09e3b27045ca809707f603a418d905119662d7c50d8aff1502286435d8089277e1d6c7d686eb0dee1bbc38e8f03007e05d48fb84ff27963c728fbc9c1012e0fec1fa87211ab22ba457a8d370a3e17cc2d5939f114208143c389db0a761f5417893c497c313444504b95812e0fec18d808907ea03a45ca8147031e286450b8cb318763c3c6778d8116be2f84843849521e2045c870869f047143c639386f7103e09cc3a986a10d5a19cc6ac8a2d161a3b4489d83891062276a5f0c08901d2051c0c78a17197a360467790f1092a2f848d281f523ee136c27f8f9710b61c9476484131c0a18644c68aab0a9a152c6a44be1811203a40a3818f19662d7c50c8c3b1e061bdc840826f04e613fc12081b317ca0acc38e87530d3e2f82878c08901d2051c0c78cb316be286c4ce8aff1502285c67786b90fd243fc73185891e06152c0fa90f109fe47dc2318dc3066a0cdc48c849b05da0aec8fe51f784fe09ec6438e191d0943c60a3927c97db03540bd4b959382025c1fd831b01124efc07488a1107613445ca926913f63eac39484e9092a1a7c50b8bed04692e5604b83fb06364efc4e088a1040a134441d83f50f0e2e5424a90f11e0607d40ba91f6847309fc11c51f78e8a094c15750f181d202240ca8cb316be286461d86f70eb609cc34f81b317c308e4280823e972b03a4044819519662d7c50d8aff0d721fa487f90910eb2162c78186ef0e3a1c8401f81f502ea356415a8ae909b62e5429d4901978a1d4218dc657012e0fec1fa93bf01d20c6c450883b1202050c5f087271f56285c6598d8116be186430b85490b5647dc781803f268e4914430853d21e14d1e04c8f46a3ef195c37b90810ea6218434f93b097c324040a1831b277e195c450883b012e0fec07484d1040a1ca42748be1010a47dc388933b985646aa8fbc6f71e9b42c41228a1c97c312543658235032223545f08a1692030c6c9df8657114220ec04b83fb07ea03a4480814723ee3c0c01f8f4d248a13fc991c74704a64c1e7e5805d0565491604281470322286c5408a1719de1c947648e051f5a387c6cc86b10d4a4a4c6ac8d8f15ea11ac15d856305e20cba7a6c49503ea02647a651f7812e03a40c88a1918764efc32b88a107f60fd48d286f704e606cc5d493e72102437643088670a7a4c1a840c72521b92ea632b88a1092a1b2c11a8e150f7e07dc7ed888523ed240618d93bf0cae228404b83fb07ea21a426882050e8a24047818175268d24063a2853d0f0e20ec07491a50dee240404293e7185616a42d191ab0d3e152431886db055e076c1008d3d08fa24ac4568ba9031644e450c8a171966332c6778b5f12be3ea44be875497531bdc09f813917521c843aa8b5b16b230ec7878ad323d2207c4718b6e97534ab463e8a53199e0872480c7450a7a125436582350b3e16a444288091ba6035c65b431b812e0fd418d814312021c9c8408ba8a27721641788617075a03442dc4ba98cae4efc07488a1107644ea480c31b0286195c04b83fb07ea4efc07489010d7a02142389007142e286c667899d044a3cdc450883b09a21ca4274932c920324049df8ba8a1e31c442f94ba98cae4c8c4504901812e0fd418d81430cae0fec9df80e911421344274890103210c6e04b83fb07ea03a418d8f03007e2ea40a381911436) (ReplayFast.packedGroup 6 0x390c2d5879f10da1c743938d4b1a5a3aba6a5c6f71a95375e3758d4b8112051c35d8cf895f71aec04490ff1bb1264e32b809707f602241fa888b10de13440a38861113e227441d831b15f612546eb85f91c8616ac3cf85431256171436e86e51326003c9f787271ea2352c0c953ef83ea39da6ebc7110dd602240a3878701fa1b540c986db0dae286450b8a1b196617dc61d8f0f19de360457f8b5f0a3e1e7c2a1827321e2207c8e984ff1cee162c3a98dd703ea1f5438f800f0efa315c05e89e103862cba57dc657012e0fec04483f5111621bc2688147113e20ec18d86b90fd243fc38885f91c8616ac28f858b160a2bec4f78e3f1b022f240c7861501f203b42a5854d0a9e34145dd8d5927d722c460d53498dba4d229dfcd29015606a29c2c0eb13c246bc9c253498dc6311a987c0850d7a33e293ec9e1270d49ce3d2932f119d420e3878e42a0db0bb41984657911626cc32b831b1142218429e92729117025c44583ea9f8705046254f47832a03e46284c3f81563d1a4fdc15305de0ec2445c09707fe025c1fd8fc301120fd4836888b13f6051c42d8725277e0c6c0c98a171b02185c2d5930f0bf6147c84186bb187e133a841c85b028e1c940448193142e360430b85ab0bf6133c24a851f0112051c0c98a171b0233bc6a69083097a30fc34f91d31e7646dc20881f71f4930fe07e8725028e216c0448193142e360430c854d0a9632cc5af8a1b15fe33bc50c8f0f0ea6162c93e86f10fc20aec61f8d58a61f222c38752e3836e2aca836cfc313f6051c392809707f6022483b4fc38cae222c4fd814710b61c9418d809707ea3f0c2fc85ab0c2e2c9471f819101fa133a7e1c6eb0e321d5c07e906c91174fbc4fd93bf012e0fd41fd888b01124c3c24a814710b61c940c98d991f86286450b86ef0d3e1a848e98d81197a08d4456861911aa15342b9898512ae4b8c581488b812e27ec0a383f52102216c39293bf0636195c9f587110bf216ac405861711162c946c087c11c7e2d640c993490eb14fbe4fd809727de0fec35c80891f854fbe32b89fb028e216c392831b012e0fd41fd93ef0bf216ac30b8b251b0238fc5ac937f264d4fbe4fd809707ea051c8408710a3f7152430c4d1780e204fc0c949fb93f60c6c4e08d16a29f0afc19b4dc7849e0aba4fdc9fb27dd30a604a914e93f71c3c9df89c111421b5c9df8c2923f6025c1fd8089040a1bac4e0831b0bee147c3cf91d313f61d146e35425898e3e5a6e3c75b19f22d7c09a89ef1b8e35ba8fdc9c123f530a6a1289c10636025c1fa8c2907f5509e0f98e35145e06f4003542593824efc8fdd1fb1141508e5878c56a3f7270418d91fb0409508668a86d71f1717dc7c58bc6a5174a2c5af52e38fc24b8aa0fc1db046d507639481431b3143ce0b890f29aa301ac6a8541b9a5250660fa82aea82f1af40558ed68953137c1a684a8a7a724e45594831915e20c49e9541589be4922a09c337066a0bbc9a754118a961aa42c4540f848a137414e540d903e36faa05c54d1c3d501e46b88db06052b96572853aa5370ae41a252238e2647143b885f3006a1b7c9114ba98e121daa18dcba90636196c94d93f4a803276c5dd53f58e12445a94dd3f52802025c18d865b277e0faca0391c5253550065d49400a813090c8ee540786361c22a00c31b0d8a196c9df9156a65b01f46284c1585d21daa5d4d3ef2802305418d865b277e2ea4450886f028e025c41d831b0cb64efc07483fb0fd20224384932ca80b250ca01c8af12b9500660a831b277e4ffe39c8dae982b0c6c32d93bf182a4fee38987710dbe1b744b788d10f3e17ca9fcc69f0ed54eae3898fec982b0c6c32d93bf1142025c1ff93ab27ea305404b883b0636196c9df80e907ea0fec1f591a501121fa40a38715265b063c3b8877514361c7434f8aff1c42162c2d58f00982b4fd441d831b277e36bc38e865b01d2025c1fa83fb07d64e249c593f9028e13a460a871503161f7c3ba8a1714361a7c3638ccf08e24cb411253ab90762fbc9fa93fb01d2025c1fd83eb01121fa40a3818f1432285c50d8f0f19de2a0440f8ec91c0a4eac70f854d20aa20c44ed8ddd27fb0aec2368336a7570c6c9df873127554fee9fa8f0317de20ec9fcc31b277e4e24398831b0cb64efc074809707f60fac9c4938b028e13a460a818b20d61f4c3ef8a19142e1df47878d4d19de32f47588ec91c0a0ebc1d890551f5238b44c6869b1d42363c1bc83230386282a9fbc13f027234129fac31b277e447a9f9c8c71f0f1c3c7c353f185e2464a9f7c3ff012d4aa634f92a88637025c18d83fea7db2674456891aa7d7195c450431b812e0c6c1f553e992961e129efc235133e4b3634f92cca797253436f841111e2267a5d4c4d113822ea2724c29f03ba46325d4d3bf11412e5634f875486370c6c2678ba91c921aec074809707f60fd45ca8147200e32cc5af8a1b15fe2a046678a171b0233bc042831b1b2649f49e293a5a7964efc9d28096a797021487053a589fe3e7428b93a4a78b1aec3f484710b16162411292251f26152c9a3c1b9251149f60a3885b0e4a3b2470286190ea6363c2a591ae9c930c6c72484cea1bb158c90288ea9c932ea404b83fb07ea2e549df91a527ce392432b90dd1141392604b83fb17520fd48d293e70cae03a45ca8147200e32cc5af8a1b199e)))) (q (q (ReplayFast.packedGroup 6 0x425474254839c1623f41e082b4a903236c2338918a8a31f94156813502f22124756544f88e21af40429051289a31d4a27945114361a54222804d1c6a333c3408224a8ff13ec7a0944f10761c747d9947d82f20ad2a39c0fd010a41446598a1f16be2e8ca3a947728f651f462b8f2728e551f642187cf1e7d51ee41394798fb62262a3bc83d10362252a3ac6f10d621d6aa39c0fd010a3eb4a38c6a50d622cbaa37c45d0f8e2212a36c73f056551ae39d876ea8d320f440d88929c3b088c7048445009a3872a33ca1f1746224aa32c1b90a71518e0c881950082056403c946193aa285262cc72510923a648d18b6516be1f5c3e58e3f19c206440ca9383112a010403c8c5118b1517e3e58c58a8bb11c4a28545b8ad2003a52dccb316be1d6c37586f50c82296aa2cc13502f206443928cb316be3a62a2bc06b1e7d5156036807918a1514e1e78f432221514604286bd032a088c6678a1aa89f021435e8fac896b038c25a544d88e2021419a92e70329512e38f87529d371f8c74d537b88c612443f48918a20b1fa4044858a9e4f1c845974eef9dde0d026e3c3c5068521ae3578c4a84f3025c4da871b099626d413c8dc7012e040441a871b07d6229441d886b1a024214392810109f63c9c27d827d1fb6512c2a0909582da4412793c6eb0d3e1d4436a86db26f604d41594dc787d63c9a16fc16f1b8d09e604b89b5212a0b7c42d81470e4a26d404b86eb106a040413c937b1d31425638d84ca84f3025c4da871b05be216c0a387250dd620d484a810126f61d4434f851904f24ae2a25c6d505654dee5ad8b6516be317c71f8dab0bca063c30c851f26f551261fa88a4a88f07d403452e980f60af4974818ea88b01bc6284bc58ea22f1479b5437a86e2ac2a21d0e9282550e64588b2ea86f2bac29c427984f2093c6e9823e85bf0b7c28d88a488970bb422549759f522a7c5508aa51e1e332c4ce943b19a63f744ad8ddd0ea224dc4ba42df812e26d438d86eb1076227443182050f0e0b7c394814309d21d5c5b28b5913ee373471f8cbd053a0a7c4c58e2d131a505449b867111ae236c5b48b33148e28bc539824b000a03bc06681f1031a0ecc042830085bf1c6c37582df0d7a1d6c5ad8b6518be38fc3688dc5099550d62b4809b0b4d371641a81011f8a1794035851f0b510b7e38d84cb05be50d4a1c42df8e8a124405783491b8a0b7c2d18f970c6250daa1cc1010e8a1c6c3c386eb287209f4a20818f00d6169c31884c71f2e0acaa20c8351076286450b8f0f18be33bc7038fdd0bca38146c7851f0b3e18c415984db07620ebc178943d86a21df2a1cc1010e3620ec375869f0db650e40c7806b00de01eca1e84db287f4a447e5543d906a20ec7d48a9f15422a947878c5f199626746698e071fba17942f087510a3e1c842d18631055e076ca1d8ab11bba3a84628895b0b6225d64ba89db0fa62442a1dc46705da236c5565439906a286450b8cb31e1e317c6658cef16be381c7ee85e51c0a1d445588721165e3a84296895b12fa3ea2a1ac745286950de36d82b2a86b04d438d827d0a260acaa19c721027e04e409a8101055e0acc0ed84db2866119c17688db1f8a287c55b5433906a3a945f58a9b07123f749a754319b02185a4ecc9d9053d3e0e39b876a943b021407e84e90316287450f834d1f0550be07b90aca85b03c46d2542b909e201aa14c3010496292c53c53c59cee0acc9d8c05d001d4e9634b9240a6231f241a252b7a7c63ccc6ac51399076228269acccb187609bc139824504862704628896512be2f6c69a50f99ade196e0ba90f8863707cc51a8a6c812f44e404b88f70cb60c6c902d1c50bf144e604b8708a1ff021407e84e9028644e48038a19142e30ec7878ccb19de09cc9a681b91f52215ca0650838352073c8c34dd7866a0cdc17882bf18ad34b62b2920511d92706343841f1b0d269673e8ab10a522cba32bc0231a0d025e04b865707fd264e477878491173e4c29d46579a5a195c4458993134a270404b83fb27621aec9d24d2d9326133c4458993134a270404b83eb028e195c1fd808907ea34b407e81931432285c50d8cb31e1e35346678a8115fe2d7c9e292b709fe352e3a389471c1534b6445886f012e227c4c989a51382195c18d83fb0fd202240a386b90326286c57f858b0a3e420a4e0c9c117c10ef63a18c2b133e0ef431d4993812e264c1ff4afb8a0a267a4c9cd2d0cae264c445831b012e0fd44d983fb07d602240a38dd70d76064c50d8ccf15022bfc57d8d4b262243fa9efc5ab0bf543fe7e484ff0e8e267a6ecc6f719f1375e6eb8dd89f7703b44f04dd9828e02240c98a1b19662bfc5af8dd91f76131c68e8d0311e243c64cf86df13313eee0a380890326286c57f8cb316be376450b8d8119de28647878c3b01fa43c47dd50878576105c19b4fbb8112051c24a86f709fe064c6598b5f1b3233e49ef871d23a623c4705842d096210426ecc0890d721fa484387590b1613fc38e851f1c161b8c2fd4dd7828e02243758dd90d76064c6598b5f0ea61c743938dd69bb31c440a38089032632cc5af8a171b0233bc50c8f0f187603f436a90f11baf1b647dd4d2d9116264c4e089b31141264e04b83ff111621bc26881470cae218404b889f113a0c6c1fa83fb0112264c35d8193142e286c6c08ccf15022bfc57d8dd70bf2) (ReplayFast.packedGroup 6 0x1dc4a73870b29b620aca7054f19e5a194432e884d105a224ca70cb9b1e1e0e02927c089011653640ed8077010601aca70924f29ce194432e882d11322e944fb94efa9d60fa4a76c4fd0a3953ae7968155109a0eb2a74c3e9224d539e4e2870b10563274a72d19929c5538633383ff0a3a06bc22b805d25a9493e0448077010652f4a6d8b9b17323c3ca6e88490e62532ca7087090ee2471436f94e3105625bc2f9879f249d538e044807701060e241c080e91e5a0fa48c554e1905a53849d384cea9c320b41c489e701ea537e37c8c4aa9bb3fb4890911f0e1a20ac9d354db913235cc416882b275552f632894bd233235caa6cc3f3098a5342a5ec65d297a20b41f4905d274f04241c4428181160224196832700d6118c11f8281039e074c9d394d107d20ffc1f994c90ca21974a6bc84d29ab20b408494d3a97e224aa5ec84b09d2194432e8155105a52f2a68d4d30a394e9e045808900d6118c11f82810062074c0e781db065a0c841938077010623dc4a886d3138e119c23694d1274e462c328865d0e6235cc41486ff17362e6466594cb1d4953460fb8f970e76104412e849b05662ac409a816702d20ee46288d73174a27dc1d6834f1bfd0a06045808900d6118c11f82811a5210ac0fa800f03ee3e5c2088259299b1cec15942818112118c1968327299a0a04209846d138e5344a64d4c90ee953464e386670ca21974a6894d388ae354aa68c51d07d20fcc426882d11262e6c78783890212340ca67c45f04695336045806b08c608fc21a842b0822076425d54bd91262a741d84281811601ac231823f08560a029d3c3e907e63cb442584e910564e9c1c04281811601aca66870d278e0a0426753c78e721b4c3b74281811601ac041807701120cb4a668463047e0a0468181f91d9e003ca5e80bd105231444f08c9d15962ac45cd8b99173a11dc49c84e1199632f44ce895d12c2243c48188b1278e1cbc33942818112199c1ff88f723160a043ba54cd88c6076411f53a7a74e0eaaa65c6a70a96236456954c98daa1dcaa63c9b9290d531658c8ba2a98739f413654c18e124e42a5fd2a7173552f6386865d26621db2a5dc82d1052135a624c3890702258407a84a5189152e63a38505056552de0fb9336a96b21248c254b387be3582622cc87047a06cc34f8c44a08f044c82354b183ea0a8c007811d034d52be0b38d611d0a044c08e8e68a95b05a415954ab85c63e02796c34d1e5952a6463896ea94f152c30954a5824630ac32385f8a947128c0668c48a9431d6c63085dca93f055414e549da93a1b6436a8cbea93b0a1437386e1197d526e4b09499952e2f9aa4bce7d04dd525639186a10ea5522e61d826ca90b1ca439384d0a9071ecc19b8333087201442b2884d0605331e3758bfd198d51fe33e8672a8b319744d389c4a3bf20142dd91df06c5514677086a30ce5513e38e829ea65f193c608532b826e341298dc82d11294b0e4d387392373251c65f51918e760aba6a5c34b190b2e6c7878384990323e44cc4a5b9d562262310c42917de0e4c1b38369001e1e142a1932e878b0fec45143b9909621240bc43b589f6133425e8f9d0992133c8c883b5137626a428c851b0772059c1dd87e52636059c1e2845b05590f161eb83cf1076203425a8c9323450eee0b38d4507ae0f3c4068371096a036415981ad0c4222043bf8374877313ec07e83b90d7a0f14a2c8c591a8a0f5c1e7883b10ee32148dc8a5b06e202f4a3143b989f607dc1dc8d4525864caa1dcc0fd28a10ed62678f9d097a133427d83b50772370c0fb823d1f4a3854a49806b036603f40ca8a19187609a4120948487730ed48c884cf099a0ee41f183e90a2e51cc07e83c523810ee68c884cf1f3a13341dc80fd07750f163f2944e87770ee427d948b0a3a37e4229845128fd0ee627d81672926113c22883d7079e3a141dbc80d09690ed68c88f9d076a0fa4a4b43b59f3a46441dc84cf099212f426683b5076e0eec6e1901507824caa1ddc4fb0da21b3ca398c0307c635141e7834702da37f21dcc4fb0e8e251c65f88f10da2520c86a43b7a322133c26680fd0d3e3e7427d83b7292a04d40bc819119662d7c8f58d4a876f13348c884cf09923e7425e8d45089e11741dc9473202a0eec99543b5899a464426784c91f3a0edc6a2845d078a0ee41da9473224d0ee63a38c80876f0edc8c884cf1f3a13341dc9494876f46447ce83b7292f449c3688df8a92b13ec1eb83e3292e1b9c37082b5292a265aa4bc2b31d0a1d1ca4ad47303ed0ee61a59191099e133407e84bd101a0ee489386cf292e28647878385105a1c3c1a58385105a0dc407280d9292a165e2cb85f8a92f065403586d120a2300c1a3549586e20d2c06c80e5070a20b42fd549389f652461f4851ca91f1c9467b548d80d6321a8c8c73b099a3e744a8948b099e13ec8c881db08a207dc22f851d0e160fa43b7877101fa021434f90511436287c6678a8115fe2e8c10e8223037211c43628c830fce1624a348549291205e432182b3105a1b94449883b0c7d5226a088b2f260329e498051919f3a2544a4584c909f60ad473b870b0dce1dbca449190a9170f8c6ed548982f2133c266816701fa04d44a88f9d097a13ec607818f143e2e8c8e38c031bf20eec230891d12dd46464a884fb1bd232fc64c83c12321521e385876ea90b)) (q (ReplayFast.packedGroup 6 0x3cb4a6a83ab07020eb427484df103620b409a8d8f03522f743be919f1282235c0fa89850e3a0ad2085c28101120cb4190832700ee020c0358463297a313497f83e907e6042c1ce86f1074e212c44b944f17460d3c6698d051ab21a847b843a78502042c1ce86f725fa2b6c0448463189a4bfc1f983e9297a0cb4190832700ee020c0358f9d086a465c2368f2d29aa513c42388412366276c5878c5117b237742da80f1127a091c1bf8a9113fa0e9c55c544fa9b2225a1cecadb0112118c62692ff07e60fa4a5e832d064e01dc041806b297e538441d884b0a2245fc415889917362e947878ccb1b9a0e241c0896129fa03a41cf839d1e5a24d46b5843b289e382aa70d4bd065a538444b54f182d2461c0b281d325a9465e3879196a9c32b6c085808908c6313497f83f307d20a040458321064e01dc041806b29b20d3c1a68d89800e284c6288ba319a62e944fb8b9b187653845588437076204d40ab81a901d21d5c6c4828f04d553865d18cd3174a27dc5cd8c3b082e538409a816907621d5c148826ca9c306a40748272a9b32e944fb8b9b1e1e0eb409a81a901d20dfaa5fc10b0112118c62692ff07e60fa4a5e8281065a0c9c03b808308ce11b479694d5297e225c5d18cd320f9535641394e128f552fe42088471e5a46cc4ed8c511bba03c4123837f1532295c13752fd821602242318c4d25fe0fcc1f494bd05020cb41938077010620b437a810929aa4bf45cd8c9ca5fb20b47878c5f070617941a78523249f31448d951198816115c7af4adb810601dc193832d050252f40448463189a4bfc1f9810b29f60fa4045806b1f3a535c56d81a904fe07e48cf4adb826a020c03b8327065a0a04a5e808908c6313497f83f3021653ec7ce83e9109a225c0448463189a4bfc1f494bd109a042c1f98281064201dc0418ba517322e8c4fb8d8119a60ec41d6834f069a0d4497e8c5115b610d4276872520bb477430b410b8112118c62692ff07e60fa4a5e828101160cb4190832700ee020c035905d024606a409a9119109a225c5cd8ba51e1e332c4fb83b1075a10dc1a78f2d139a1064506810aa23304d40919119230e05940e78c8725aa133c22f845710562264a4e8ba51096493a82ec08908c6313497f83f307d253c4a5e4ccd9d9e07d47634c4d8112118c6268ccd07d24172666cc4d08c6022466694d9297a0a04196832700ee020ca5f94f10c8d53fe0648729000e284c0ab54fd88322592a78c82d05020c9c03b80831a0610d464e8b9b1e1e332ca7854bfa9b219a4a778b9b1e1e133c4158389070236f61a78dbc989b118c044808b199a5364a5e8281065a0c841938077010652fc32394fb29d2118ca6c94ef174a2e644fb8d81248a21343938155189a4612a7dc6f7105622645cd8b991e1e332c65e8389070225944b080f10832200c2528c5117b62a345588363086e10f44268d8d128552fe2318089199a5364a5e8327105a0424a5f8c9ca9f3148468354e7882e39f2729c5e51ca61602666c08908c601ac0458321065a0a04a5e94e7033e0fcc11e869f190e14442158ccd1a063e74208882b095e22647428ba319a6270a666c06b08c6022c0448321065a52f4a738511033e0fcc1f4832d011233347878b9b29df226444b882d109a191a666c43501160224231806b047a1a7c6438281065a0c9c03b808329de191c41694f1199a3272a77c84d112e2e645d18d8119a653bc267827710563a141c0872702aa0d3c30c94f5a16e1d42a78c82d07120e040848f2d099e10643798964a9df270c156410b899e20ac1c489650de6042aa73cc870a3a09fc21584db0956069c68e8411026a13d44258a9d87622a7444b54bd8502022c0448321064e01dc041806b08c6025c1ff851d09b612ac97f8653297a321c11e827f08561a7c0d38d1d1f2e104409a872909ea216c52183b1212e2a942678cd329b71bcc3a854bd88c601ac0ed94d929a2104c21584c9098e08fc37b883502121a7c1c48a9515322c642f085e51bda40842d785750e3e31445948acb087a237423b52ff8116022428e806b231606bc13f94d108ae0a9c02e842b25a909fe643842b0062076413f4281811602241968321064e01ac2318281190e08f4364846708da4bfc33383ff231600c484b827ea5ff01ac0458089190e08f4a7a94bd07e63b9c6da8de509964bfc84b86510062290c0d354bd811601ac0448c87047a53d403b808329b6194432e882d11322e6c5d28f0f13ee52f4a7794e6a97b197441694bd29cf524ca6ecf2d0701536ea7a808900ee020ca7394db29e22e6c5d283e91e1e27dc796884b29ba0eb41d594eb026a136ca7bc73b056953d604586c9011201dc04188f70ed2254436992ff105653c41f48d3929e73cb4a7054f1a5fe022403b808300d6462c0d7803111f6461c69494eb153a35ca97fc08b011201ac1f99041231606bc0c18d731092047409a8ba511f6493e4fb92fe8503022c044832d06420c9c035846305021b24233846d249e23dc3b489510da653c41f9918b035e047408993b0a9e3022403b8083105653c4a7983e91a723cb442584e9174a27dc1d554f3811201ac8c581af00ba080c8098ecea9e3022403594f102ce0fa40d754f190965394448524f811608a4364808900d65364927949329e2199c1ff851d054e06baa78c08300ee3cb439d808929e2) (q (ReplayFast.packedGroup 6 0x4946393875116b6332c4b288ad1255350e1ff8fe9137e36246868097117e133c7fe885b1fce136c0aa87270d7615d43ab8d4316ca2d7c5ac8dcd1b5632f414e90d70c32185c6c694150a9a16bc92845758516136c1ff89bf1a1a362404b806b0116124c1e2834710760bac1e58575117f1bcc37a84ce8aeb055403a80810d761c9c3a98b6516be2d746e689f71b560a7486b829f0766186430b820703be03342ba854d0b5a528c68289e10efa356445f8ac085170ffc4df8fe71b12343439386bb012e1bd43a98b5f13d20a2c5c04e2983c22b4a4f4cdab26d90a2e1ff89bf1a1a1aec6c48727012e042437a875316b62d7c5ac8c3b1b56009c1e2883b23d209bc1398243036e4ab473e854b03c21864569815511ce3672013c3ff137e343435d8d890e4e025c37a875316be2d94084828b011652bc292802685170a2c6c4872707fe26fc68686f5021238a43a9869f0d761254a58918d036610ac13994d114aa08f4a27806b057a14944f4518d892a385411f805708ae080a714cd890e4e0ffc4df8d0d0dea04245ad8b5f1876317c6d5918d296209bc13994b50a4a070c2f28835106653a486a885b02aa38a2a5ac24309561c9c37a8d05292e104c0e284111ab213d42a581552591525e1218d051452042473e81cb086a525a8c6cb651b9a3a045ad8c3b0e4e1bd4084808b0d76364c9128223231a0a24137428b9b121c9c1ff89bf1a1a1bd426d94b10d760a2c3a954b1892a1472145cb651d022d6c61d86f50212022c35d8223051609baa57c72708c652bc26d851c997730ec65d4d8987fe3622a57c6f5162e513c5ad8c3b021209bc13993a70486105c21a84651a0e525e7ce8671106a37b2a27caa3162e1bd408494950ea637b435d8835106653a486a885b02aa3ea29d3c26f29ce09ca9b6c54f02a24b2297fc13701de063297ec1430325462e07f86ff292d42de2708ab09ee326fc6dec3f51a553626329921c9a1f1b2411a4c498cce48da140c3f5136636d20ccc6b90de624e4392875116b62d7c66589ef1bf625844af85891cc62074458926e8217118c035808b010601dc04483270502042c0cc8097136a0ffc4d989bf0de6119c35c846d074e1d445ad8b5f16b230ec7878c5f199636ac65e8d0f1b12194c62484cb1b7a24e44af8903131213844fe94b29b7b2aa46ee8a231a0a16bc07985dd0a4215d40e58613018e09c2624c835189136260448077010601ac8c581af01d2059c47d94970235343e04b857915b63136329904095b7216ca0a8ddd1a0a05342d786168af320d4a6e43a78e521c94329839d82d206ba0ccc10b05020cb41908327011201dc041839d033215e41f994ef17362e945cc8f0f199627dc65e83a7135226bc415846708da537256bc4ed08122b5a1d3c84b074e2b6c2368f2d07560eb426f8ddd1a0a053405f8d890c8d2b6e42583a71376313441583811e5a0d3ca7e89cd0dee1bcc68745798332042c1408089065a0c84041806b15b6069c09a8f71112e2a745d28b99174627dc6c08cd3075a36f44dd89af09d205a439286170c3203442bc94f49b7b06641908f7100d6022c0448adb034e04d4140810b065a225c5d289f7075a2a7421b8463073a01dc04186b908da3cb46de4f7188c601ac0458089065a0a04085819915b6069c1ce832700ee020c425884d135226bc32384670d7211b44148dbd29e622626dec4cd099637fc37b8dbd16be338444b8899109a20a43234dbd93861d440b481f70e4a08f436689ae95b706641ce808b01120cb4193806b08c62b6a6c4c82d070531364dd8c4590560e2256dc0e904fe27f4a778b9b1e1e0e24416882b233e07e47ce49fd93fa37fa0ccc39d02160a040458089065a0c9c03b808300d6118c1f4819915b652cc27d8113295e52c413f4adb88c601ac0458089010601dc193832d0502042c1ce819909960fa42668dff0dee10d44fe81a7026a05ac39391850eae21245b289af1b9a11b473e8c4503b60a624fec11d022609fc0fc800e83330fa40358463033215fc334882d02d622640d38b9b01d24a9a2bfc3e90246191c0d38d61026a23ec39381cf047e1a7c267882b0d9a22647f48b9b17322e8c4248f0f1b02334c30c861707121d4406290b68333066444b8b9b17463c3c669857f0c8e53ec4dd83b50d72270a2bfc82d274d06661f4806b107615fc323816b0332069a2bfd4fb109226a20ccc19901d20fa441686f511322e6c5d18f0f18be334c1c185e5069615fc4e19110873b042c140808b01120cb41938077010601ac1ce83e91706462c0d7816b02ce23ec393811b023a53ec37a94b513510e76140808b01120cb41ce83f32082060c8c5884d0e4e049409086f523090e76085832d064e0e744d489af1056119c23694e511310e76085828101120cb41908077010601ac425889717362e945cc8f0f13ee32f41d3839d137611b479683ab075a137c09a81a901d24db21cec08300ee0224190828110960cb444b8ba513ee2e6465e83a7073a2e6c6658f0f064e20ac4fe94fd07020e243798dbc93fb0c9ca7143a7886e10f470283ab1b1a53fc4c6439d8502042c196884b112e2e6465e8ba513ee2e6c7878321064e022403b8083011601ac1d389bb08ce11b479683ab09b60e721d3c8971736332c787806b0dee20aca7d896124420e042528d88873b212c4dd846708da) (ReplayFast.packedGroup 6 0x176434f86bd0d461ae435780ab115606c40d78d4d01d22d043ab8b5b18be332ca4b85e11312384a5a0c1351dca461c14f8031283d26266fd80968bb325cc04b86f525922d6c5ae8ccb133a37ec6658c3b012e2624a808b41122a236c452883b131638b449c8d8f038a4abc13985d90d112d0645892151c5926266658097295e1df449b895b116219cc46c9215130925ce04b86f50cca194c81a86b916b62d7c5ac8b5d1996267463689730efa4ecc5a0497398da32f4665950129fe39bc4b9898929f6257a4b9c93912e652d2737c8b31cdd540627384e11b1e22cc4af8977122953fe4c5898d1c5a24e446d85211b1e071434454f39996105c6fd94f31c5953ee4278ec2a9eb20d426554b5997a26244c687fb122a31b4458936326ca532a885c097004e38a41458ac1221626d437983ff296a1d445ad8ccb29c553ce2908688968352bc3be89370b5a213c5a054ed835e06b404a8ecea9cf4544767809502ca06baa72c8511c59538e68184cb29c310d4a6ec835255d53660d6811116d952fe0af91870236486aa5ac6bd29694abe6fd8961255e2592885c027158238a41ff8097117e442c28e84cf1a06132c231847b086a11e441a86bd297e1d545ad8b5d199626747bb8ea4a217025c1ff8027117e2b0471484db099e340c265843509ea20d42ba910b1a5553565ad8b59199632f44b28ec31319442e33286530d7205543a893dd221515d641d885b0ae952d635c80ab0cca06c4a5a81aea97f1fa4686549f89b6527c27e4e5388de11a410994c2958326cc1ff88a3297e194c1ff89b31a1a38a414580271582394c62784910a3a0d242148d1c958321843c394bf0ca621bc0aa883b004e0ffc4d98d0d0d7238a414580970eb22d945af8b5d1d0236ac4f789e90c2e389c2d785ad0dda14843be89e1037a02045608e6b044952fe1ff92669ca71fa435c89b307fe025c86a828121421bcc41a8d030ea204245ad8b1518be01dc8104e2987fe1ca43939485136615d2145c28b004e0ffc04b8e2911ae1edc46e87ab21aa26cc14090a11a1a1bcc41a86b91a061d440848b5b1ca630ec66594bd8a4a52f2714c28b004e0ffc04b8e2921aa26cc14090a11a1a1bcc41a86b91a061d440848b5b16b230ec62f8ccb04e609bc2f289651402107c12185251382341c2a881eb15a538a614587a7004e0ffc714869f0d7202ac33281af036222ac65e925102d623ec0b1803514a122ae1ff866511562d6451e8096a97b25944e08272a96b1ae43328ecf00c2505a714c0971c522d649b6d2c929b6133a964c6f50ea938a61458cbd1c5226d4a74925190ae4da2714c0970de61d4465e802705160ffc5af8b5d13de267471486531dca26343d488570f6605ac0d7806b0b1202aa772c65307fe136c274816b10e22d841ea80d916d938a665e8d8110aa263427384e11c522444750855715a60a4c30c4e298ef61ddc3e987d120c6313c928428b8ef61ddc01383ff012e1af414589b513661bcc394875516be2d645ae8dab133a3b9442a8e290fa61f4483180ad24a3199430c8135035d3b9665e88d71d0620ec9b488709d07194c452428b87fe0a2c39394850aeb194c453428b804e0a2c04b86f307fe15d4686907d16be27bc6d58e830d7a49443d887b711ba16042c4807524ce3b943295251804e0a2c04b86f307fe15d4686907d16be27bc6d58b591d061af46a1846324ce194c2a689e91cc616041068ad31dca2164a764ee58c32052c63d45759d06025c37986bd0e521d545ac8b5d133a15d4714ccbd11ae1ca435e88551b1a139c2708ea70aae38a2741c7d11a190a2e14584cc9a871af47728e988517009c1ff8097099e3e7421a828b0aeb194c695428b82121bd435e87270ea62d6c5ac8c3b0fda47a41378273048a06dc6c78e7d0ce607742ad88dd15a5009e1ff8097137e36246868727117e350c2ba80270a9a3a0c35d828b0ea62d7c6d592c902aa3e6a741c727296253a486a815510ae133430c8109163e360461d8b5904e61d4c0d9869f2319009e2ba84cd012e0ffc45f89bf1a1a36246a187270aea3a0c928875316be4db414589e9004e513e24992f91f394db604b8e831066350c08483ff117e26fc6868d890e4e15d4928875316be36ac5b28dcd16b6317c61d94b129d2435426d815510b60a7414f86191c4e09cc02781c32969494635086ad099a20844198dbe9d0715d46a1809707fe22fc4df8d0d1b12494434f86a10d7652c48c684cd036604246038e8304e549462ba8d43012e22fc6c487270ea62d6c5af8c5f1b560ffc4df8d0d1b12025c9b690212473042426645759a86025c1ff88bf1b121c9c4df8d0d24721aec14585750ea62d7c4f4944f0e9a4942a57c82f103a1df2a4bc82f103a36fa928c097137e1c9c35d875316be27a4a278b59197a36ac5ad8c3b09b637fc6f58ee708b2216c0aa92511b1a186430b882f0baa1edc3f68e26a89f1c9c35d875316b6317c61d8b59021220d49148b152042152c0f087ab15a548e639394b10eae12ac26d872716b62d9461d8c5f1b9a48e46ff8411021220d4209826f04e617942928521292e361c0a890d0a4732d6465e8b5f1b562d946e684db0e4e10d427a84f902aa216c14f86191b1a013c2a5854d2471350e04b83ff117e36244df8fe7099e350c24a84cb1a0620d422c82350d3e49427dac9351f69)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40d60cc91710286507c04b80ff0112065450d8a81142e33bc50c8c5f1876173c35686a1206a26cc10b86f509a24d9c38e899f0ce623bc51694b529c23ec42ee91d90afa14948c58c7b1e9a3504148826aa9c3000c00292baa96b45c4a0f8199012e03fc044819514323c3c2e786ad0d4240d44d9877b0ef21fc4a068785118e474a9b3c199012e1bd407f80891d0d47661a8834f0bc2177441983790afa14949b351718332025c37a80ff283e02240ca8a191876329c62f8f0f042e40d424a85cf0d3e0fac4379171106a4764a4bc5e1070a477e06891dea83f085c81a84950b9e1a7c96452cb848a0a5a964c9b324732e2411a50358332173c35c89b3247234ac3258145012e03fc37a819119662d7c81a52398b9e066404b80ff0dea38a46598b5f24714aee6d289e0a4731ae44d98ac1242b1c9c3ab518b8a42022407f8337066a3b441778e5704d5442e3938ac08b9f025c37a85cf0eb53ed6a4292ba9e9b105c6c345cf8332025c07f8b651c7e173c714cfab07d5173e5b28e3f0332025c07f8fab25950a2e451834905b6218210bc2170e5226cca428199012e03fc1e2828b14aa32cc828428b842e1ca439389b30432521439185cf0332025c07f86f5078a1194042846b15820a2c56681b90ce6363c653c24504dd2b36135828d0439086635d8ac0842f173c0cc809701fe1bd410b83fb07d63b7c232846b0286285c6598d4d16be503c3a994711561085e2e78199012e03fc37a8acd028608640c68a19196630ec5af821704e52b362e78199012e03fc37a8acd043308641098c090ea52b3656685cf08c6066404b80ff0dea329c28e89b5137e1d5c234846f16b62d9461d8e3f285e462c09e818c994f03fc37a851309ea475c7ce88350eae2d6c5b28c3b18be332c71f942f0bc225840c68ca590023f5a566c5cf08c6066404b80ff0dea11c404289bf0a3a136c5668fcd20352b3604281431e992b0626888378c9622822e7c5cf0332025c07f86f5106e28ec51f8c3b196609bca178ac100da38a241bc5cf0332025c07f86f5106e00040ee813d00da088c10d818d0d621a940db8a191876317c665826f048a2cbc4e78ab115c610d47ce8dff106a17947958538906f173c0cc809701fe1bd4566808500f2329c717883704de30ec65248378dea090c6828e2916b61d4c35888369c5f0fec39487270c96499a714c243139a2b8c6288a8d048a03fc37a8c3b1e1e317c13987ed036e39f421a8f9d1bfe20d47d585e50a721de43cd8363070d329e50c8cb318762d7c13782730486085463e87230ea52b362e78199012e03fc37a8ac1143230ec13782730486091484f86a518f92b060c68edf028627a60a2890790e2176632588a48b9f066404b80ff0dea021c35d828b044a088c91281b703be077473e826f14aa30ec6598b5b031a0a543a9428b8d76021c07f86f5147628fc6678c3b19662d7497f818d0ea6525409e828f18fa09aa0ccc1992532025c013910b033248e414585cf1c521af49648b651d0217649128b5b18761bd4139826f036e090c1228e7d115701d484f45d9833226d42eac3ff1a19173e1458199136a009c7148ac1221622ac04b86f507fe53a486684e90aea263446d85d5099a3e7422b81091cde4b245ad8b65150e30ec2e78665015609fc0d845cf84e609bc0d98243048a173a2eac44d1f39173e86694e9099a3e7422b8c8700d6313c3f49412851706644da80271c522b0488588ab012e1bd41ff84631cde4b245ad8b5f187627bc14594e9219a13a42ba84cd1f3a2634084843508ae2364483827304de06cc20b8245190e2ac4597806b213a02aa145c0971c52009c560910b08c639bc9648b5b18762d7c0cc89b50dea0ffc2348471051613a488a84cd0cca194c08491e913d24e9a145c02708de11c423480971c52442c2318e6f25922d946e68199136a0a2c10481b505360a7c73e814f02a2194c88a428b804e11a42378e291582442c04b86f50332118c73792c916b630ec5b28dcd0baa2ac474089b507fe09b4145829f043a010473e80811a190a2e237846925922d6c61d81e103ba39f459781050fd906660138e291582442c45580970dea0a2c2ec84631cde4b245ad8b65187637340cc846908de173ca578d8f0bab0914270826d04120a6a2e7c097199611a49574199812e38a40138ac1221622ac2ec84631cde4b245af8dab16ca37345ad8ccb18be2d6437a828b07fe3ed42e7865303324abc27384670876313ca65829f180e04d4717419987fe009c714828b1582442c45585d908c639bc2e78653012e4b245ad8ccb16ca37345af8dab1f6a30ec41a94af1b762b3437a8199189e11cc20b826d04e6090c07481050baa069c4f08135194d0666236810b0fd206646c745cf88c6025c9648b5b19962d946e68b5f1b563ed44f786f5242a01ac62784670fd216242c5852129ba31342e7854b292d48566658c5f08c606c40d780e901aa04d490a918711f6003c274940f10b600fc14f94f3204210ec9d8cd8f295d3ed604b871b0dea199405581b1035e3ed490ac00900620474a7092d49f6b04d48c388fb0e9613a442d829d1316185c772c2411f6939be1ff869f0d7a1ae40558665168306c44c4c1af12e708fc11e80d500624ec2455c0970dea2fdc65e8cd30eaa1ae445545d9804e38a41458ac1221625cc04b86f507fe) (ReplayFast.packedGroup 6 0x3f4410c8085010e01b403c83fb24ce192c4518d591a0a16bc4368efd164908667e882190332330c0c64fd190ba086477989b3042e066438e8727290a356433983c5145a2bd44d98097010a4bf450c8a1714363c3c6778ccf15022bfc5c98fd11b1e13747f18ac1206e16242c58fdf0a4a08740ee8d050aca1ecc63950378646228c1d4834d07e93f8e11282231fbe077469b8ac09fa326cc04b841308d63474112899f08360cdc56088a30fd20fd470393029727119481b485d9de6085c0cc82811c523eac50c8a171e1e35346778fd10ce62e4c6c784e310b92e4e10b8e290502025c70384ce90bb3bcc8b780970332085c10c82811f56285c6a68cb316be4db46ac8b9315d21c9c6778a1918be38a417683b107520d3c1a890b71f62217414b85dd0eee1ea40f4843b18f64ba429c4fd1880e101426e8fd1232a0a7a7e8c4dd069a0ea41d787b5012e1c9c6ac8b9310ba20841c24e2993660fec851421984321ae4689c1991de63eac6598b5f1366025c88588bf0ead086604b819904323bcc10b82811f56286c5408a171a9a286462f8f0f1a261a7c4d98495099e3bc437988351c0e3f742f28e29158202242be8ab309c60bb414b843b066938a60cc82191de6085c14080971f562864787869f099e20d47ee84951de2381c50b8d4d1a261c9c14e867309c6363a10ccd130d3e3bcc4d9821703321af410c87271f56286450b8f0f1a9a0a74a4f84e309ba19cc6c784cb1366025c71484931806381c9818949273a24a2714c9b3012e3bc411a93031c0e2aca689c69f1de626cc10b8199012e3f449078d1304321c9c7d58a17143635346c092a115020a7c1e288a309c6127c04283f51fc6184c7a887b30746214c9ed846308d608d46c79303252638a29edc335065e1e3c15d8dc0a543025c6a68d81053e21b424f8fe29c53025c1fa8edf106a28647878c5f2541344e10b8199012e3fa41408e2914323c3c62f84cf0de620d47ee85e1019e344a907cef3042e066404b86bd05023eac50c8cb31e1e317c5af88bf099e207c41a85e1241e3ec43ab4fd19de6066404b828d22de4f6c35e8fd105014f6e0cc82171de645bc14689b3012e4f6c2498c03092a021497e849b03ba086435d8a19142e3f8c62f8d810bc217743098f510fe61e4c3d989d2a7b71a7c4d9932ba39a340a950cfdd1fc617828b7c8bf012d3bce04b88bf1de542de06684a31a2520de41d885b106d41be10b84ca944328845b24ef38e5241bc0cc49078c9649aa145c0af0479085e0cc80970dea03fc1458729042e241c0c88a19196630ec5af87530cf609ca604c3f51dd9241e9508199028605141f58906842f0a2c3948199012e03fc37a821718121d5a4f4c6f520dd085e9ed828b0e52085c0cc89e9039628a46528ef30396378c7e78a29194a0a7c14e82431a0e07ac6c34ef38332025c07f8ef314c13f3e27390b6994b04f499549e9a5420a2c3948199012e03fc37a841b194a0fd47e7875716ca38fc4f481909f9f1ca47e74ca5a7b632941458729042e066404b80ff0dea45bca0f8a19142e32cc7878d4d16be381c3a989b50d3e1a4435184951c76231c507814309d20a7a507c3eb141d507e0cc92a10516025c07f8e291d9606447d588710c96507c4da88a6a2df1ca48b792ff827a01bc6cc52a1a7b632941458729042e066404b80ff0dea022495081951432286c6598c3b1e1e2a045af8ca70ea6525435682731b0e0aec20b908704de0e2419787e10486208475a94bca54332940cc808927b60a2c3948217012e03fc37a94f329f62d6c5b28b5f16ba30ec71f89ef133a063490a92ff028a3414003887115e24a84a808d5904e6341c20b94b50fd23ccaa5ac3f52969540633885211a6d4a8668292a0a9f7025c37a8756a9e70224394814325fa13a450b8cb31a9a33bc5af940f1f221d4ca4a82430d5a45bc6ac82ef1a822a2c1d8885106c152f66ac837f15160d8a9edcca5033201ec1458729012e03fc37a875716ca2d7c71f89ef1c52063497e814510e2176443880970a4a4f6ca5ac9bf11454f6e35c9104a02f14942c54e2f83da532a6cbc8350bca09cc13789651402149480b4ca58332025c07f828b0e52365c83883fb042e1244652834905720d1c6cb828b0332025c09a8143028a507c4388d4505ae38bc6d14ca5812e066437a828b0e52365c3ab8b651c7e2d6c6658c5f1e1e30ec10b849107f603fc0358db9031a04d40a1814510e24f6c1a08d451bfe20d4a0f85e104e625840108ca4a83f05140a186f50e521d5c5ad8c5f1e1e30ec07f8ca7106a17848ef8386a7b70ae419c83d306960d9c41a8386a6cf090c07f8e571ab24f6c6825215827a4766038818ca31720d4a5e85e4a2e310bc0ec50359a8a37fa717c4ef0821365e04b81990dea0a2c394875716ca38fc4da821707f603fc4518d2b1b2e19ac9948fab2361365e7d588708b9f01ac1a4428b842e025c37a85cf1b2e124471783fb0d3e26cc9648ef7051538be34f89b30332025c77886b91c5e3f446ce4ef187f626cc1e28ec51de221ba6cbc9b30332025c07f86f5206a2b043938d96a06b0664a0f85cf012e03fc37a86a10d5a02240ca8a19142e286c61d8c5f19de2a0465391710286462c9b3903509b63474339841329c2363c17683a906a23ec48ec518b8332025c07f8089032a32cc5af86f52429)) (q (ReplayFast.packedGroup 6 0x1d1401d927310761344102863104910b967ea90508493150400882490f4a0b947cb92dc84931e1c08088350de622b412982af0566076c26d8f970826232c4ba813f0272341452482490eb62d6c5ae84a9287637722ecd2730ace002c0048dfd0bb221c410282e107f64e6a2ecc3fb0bb127e659082e2919b077403982ef029e27e201dc2e3164200ec050864b119930369108fdd04992b06525824c943b0ae49534907833223361ff839c80770b8c4838097106a002c4668dd3025e042437a92730ace192c01d94b5119d241e3258a1d119a49cc2b3800b1ba6025c17181090012192c2688871040a15042d4869f0d96438c2e5920107f60c4c8808f9c919b241c0058097025e0b8c08486f50c96287410288630a822b046fe82e111992b062a0808520a231d465988c716be1e943ad802d0d3e3e1250ec9b51141241e1718b210e8a49cc2b3809705c61bd40848835119e002c097864b007601ac6fe81951f9a31d450c89bf18763c3c6658ac10fda25947938427975e314a01dc03b084d233e32580970a3e15042f282050f0a2c6c2e38e3f24c618ea213c5a9007a1a7c0d98c0c80770ae401d8389255216a2171d2730016192c04b94fb09a221c410288630c5a1e1c2a0936d120e13a4a8581432a0a543c7f082e318221bfc21390ff0e5e2872171c64b222653ec10282e30a821e94325887110c61e1c48384d109d2542ca82950f1fc210b4467550f812e03fc0a1883b0022002c0358dfd005a00a40c58a1719de3ea41fa8f80aa1b22b43d2550ba9f6192c05092730c625422483c64b29f649cc3188907014254261ff81aeaa0f22b472849078c96002ca7d82050a824db4483950591ee4472a81c70d0ed94db66e986c70b51241e48388f71811241e325927329f618b44838ebd8d8a38f2483c64b24e653ec102862d1822002c04b812f084e021437f80ff0a8218c423888f71c7a4ea42ca86db120e0acc1728f96920f16a401e869f03663af41394427a9f608142a0800b0c96025c6fe82e11fc2109c097936c884f0fc448387a5084e233a466c7a5007a23340ea54fb8c96507a609cc130b750f861f088a4a9eb1c341298284a9e7093429c94bd95ce291a9a4c6e32692265c47c54a19e6e20d4703881f070a3f741c4922f069e1f4c195877d2742088a9b6c03d0f4a10cc46752738c964c0c9b694a10d8a1cdca5e86350b8e1e142a085a3005a49cc9ce54bda942192c98186c70d8a1a7c005883b10e208143c385410b4601ac6fe80a108e21cdc008800b0012192c04b88f70ee2447436b86db01fe35bc09a817b0316285c50d8cef199e088c0ed8e7709b63ea460454a18c964c0c34f8097294208142a085a300d602940508b210e8a52f409a88bf19f152f604b869f1ade1b8c36b86d129521bcc3ad8b65137e38fc6958fc507e952a64db94a8805700e401585a2a943192c452949f8a362282a42c10109ad4db6a4f864b26da168c04b930310d2521401a80390a3e1a7ca5e87450c6a16ac36b86e5050a1bd407f94a0a97b2c84a42549fa90a527ca5acb210e89527e3258869290a18f45908168a90b192c434941ea6db21a432593030d3e01ac050936d283f23dc450539d92e222829b6c097117e21a404b875b16ca38fc7e29448a607169c017859ea5d3088c14a8192a543002476781cf05094a5e0378d049a93077c0f08aab1a912cc635686a127a632c46548b311769499e29085231b7d483e73185fca32b01dc855516f8ad23da2841c0ab0ad24c347679082a21701cc4f050f5848a2cbc5ed894298a7381c62988c2a0f703a40d4506f95624d3c6288107071131361fb8c4ca06f32949a9500381de3142618c07b01f60652590c199042e30c40a18f59042e133c10b809729ea2c827dac8b312352c8683781991862050c1f5814510e204d41ea834b1642085c04b81011f6a422c80190509f6b2c840cc80971862050c1f5814510e226cc4df907b0bb12c860cc8c310286051443883eb026e04f410b809719863ed43949037136a26fc3798a3d16b62d6462f8ccb197a229432584cb106a179487a852509ce13846288b21156143d673085e50bc214842928e2d0ffa3f5a862c491252d40de6188199028605144388d1387d6228a618c217099e066410b82191a26330c1f58097186212447148729147a340c5b28d451c7e4312618c2191a2630c47dac9b31b3930c610c80970de6066410b8d1319860fac3948a3d16b62d945af8c5f1c7e36ac0c6806b010e132c41a85e50a3e3ed46188fe389264a5a7e8cd45068d3ed62d188a50a9220ec30c887098631af404b86f30e5228f45ad8c5f0bc22d9471f818d00f201b40438b5d133a2d7c6d58dcd0c9630c42d68c511f6a48bc106846f1f9e0a7a7dac0970bc216b42f2878d207e418c42a86189de70fac9044d138432085c0cc80971a263bcc4da8a2120e13bce0cc821907d6085c84580851a26025c510818d19662d7c51e84ce9a270fac3948fb49987025c510c1010995217604292fc8433066404b8219020241ba10cc2170332025c779885d04321bb468986ad0a4228840448e289443063450c8a1b1966317c57f8b5f0bba17942c1858b0ea61fdc3c487ad0e4e315c5878af721ea16ea42ecef31366085c391916f10ba1d4c34f86a50d4621b624a932a90bb28840cc42199de626cc0cc809710ba) (ReplayFast.packedGroup 6 0x50c3c3928f29161f9c04494b50326378450b8a1b19de2a041d88333066a10dc26e841505aa29ac6ee548b8c8214f469d528f8e4e1ca4439928f0c822dce29e85f70b822dca947c097182220ec391948b0d721f8c44b8ba5174638fc6698d17251d522e3949160a2f31ca438e80ff01fa03a4a5191790d72131468e8b8aa5b7064c50d8a1f15022e8c1998335113210543ca82d4a2f303a407f80fd29461ca43918727012e03dc07592db011201c40c4800713c231445398af10ce646bc3ad8b6516be27dc670950b22f2544c3ec87cd0efa522c8d988950ff20eb41d79515887e0c02a89c0970eb62d7c4f78ce10b02225c29391b329171ca427e948aaa1715ec2b287b3112d4b6e07480ff2946025c07b80eb25b6542ca8a95129bc31eec0288de0aa2b1ca4391871d01ee03f407586f10dee09948d78d591346278465284d3009e064c50b8d4d052e136c4cf8e0b11e2252420855138e461c9c3ad8cf916be04f4670800715e215943d987cd112d542e3948723012e1f8ca8986f12a1641f467c91bd16be2d74652868319c226745dd8db2aa27025c6ac8ca50326286c57f899d237a544604b87e31ab22cbc5748d05177a14ec2aa87971835522e394871d17154b6e07480ff01ee528c39192db0de2542c2c186850eb633e45ad828f2915542e57f8b5d0eb54b6e6ac8ae9194a4b6a8bcc09720fa1ae43f18b5f16ba33844f7899d183e16240388899139a001c3c98ae3176a45e46d954b581121f9c39192fd1436287c57f8ba30b0a16243568b2f1132225c3c991b2a9471c9c38e8c2b293d308e320863d0b4205dc61154a18b2217daa4fc64117a618eaa4dc1430326357450b88411a9a33bc6a0903d93aa001c5448a2f207a39f4a24c1f1052d40f620382ed20794c4e1d883af05da0bbca5193b526260a5aa20c27304de090c1228d59038a070c6ee8eb509c60ec2a19c8971132213441683dca79b21243988618a7871a140118d869c6709bc14b82690df638cc0008d86a68f206c41f8892a553209c9e1517d98ae276c6ee8245194e0a74134872d22f94a263a0876ea4df15349375183a3061d626fbc11f0cb237da66ec6bb011611c41128cdd0eb1438e8718023003e09a44d2c2451349438e73e90e30de24a22871d34704d93e16035858918513046394872710fd2d1e351875090c724e4a4d8fdc86df1d142e4825b0c76039c431836e8c5322c4339427980522c8432d8b470c5230442e48278982352d40148b210cb62d1c3148f71001a2c84325809707fe26d44df89b3289247d40d690e301ae324c467c8cf055d2d1e0148b210cb6192c438934b005215a400788711642192ca5a8c10913b159c18a42799642192c9e68b210c52003444e8f8504f24802259c4b30dd11b0e28989aa84f300a459084d110c6192c3a286c3012e1bcc7b8827919662c5c6e246c38c964aa43654279812e1bcc3258029164208143a2878710c613447b8810116be2f9c51e90590e421a7ca508abd168e1b0c13c949f00d60654a8594332881528604b88350de619e44b24f85812e3dc408080290c9602c48288a191966317c5af8f850b52147c4da94198de620d42f24f85812e1a7c3689059136d18a659080290c96003c2b494a1113a3e1479894a10dca18a45908029001e3dc4a8894190052003c2b4864b0b4e1a7c04b81011e360b9437989b6aa23015c15754a18c9600a48b7800ea89302ac1ce51f59d9e06b2871c1090de61af4238875516b62d945ae8c3b1e1e3a044ce91e929413dc632583f523ea192c1fa8d2b0052025c7b888f722262c84379944921c6413463a950f81fe132aa24c64b07ea34ac47b8b212892218c8898f71005241043a292a984f24aa2a85c6f30482093c07f819529f7403c13752a9a552003c2b481f502ea35bca55c6e5055d4aa60b785c92551527e3a292730b4e05bc31292a984b61ba415984f1129d49ce0078dd30ad2169a871c06b010a461c0d581131f47461c7c2cc29035d3dc63258f709d6f1eac19a4c118b923e8a171c64b09a20b8a4fcc5c9001d26ae0b78eb6924b1cdca8148a58e7e1dca1f0c8d90d2a2632171c9ab114100a64fc83f524e6159c4fc864b07c24aa4871809705c6304437a8d2b114a3e1410280e9023a00a401a80330f4a02142d48c7512494aa600580091bfa0fc487fc2d92735438e32592730ace27e41f0800b0012374c87f90e307e24e6a871c00b1ba6192c87180350b521b2c939856713f20f84171800906262c84a2484d10b9644046ff43e190e20f82871c9f90c96438a87fc9f90c9600cc871c3f51f0b002c4528871040a218ca5544578c5a18c422b4c11899627e601d864b13f2150412484ce88af0abc22b82b2919f115c10045d987f64a922a0c00901423b3c6b542498bb20b8c04b88350de6004408082490a82414435886a514323c3c62f85e50bc235645748b0d0a721de415f85bb01a20e0a2a0c2490d3e025c08082e3106a1bcc4fc92730ace002c3258dd3119d092612485d905c627e401d8540919f16a43a288ce8a83025c379810105ca1d14a1f80970de604041728513221909261f585d9012e040417188350de6004432582490d3e150482886b10d7a1a9450c89bf18be22842f282050f0e25d66ac8ae90a71150601d800b1ba6073c65c8d0284930924325949e849327e417180970bb2))) (q (q (ReplayFast.packedGroup 6 0x39d2a9ac6d3012e447c8198145109a225c5d28e3f1bbe4ffa5cfcb9f17cd4eee29f938f8e124e3a94bcb2f177a23b255cc0ff012e205c1e389030da6222c3f28709157222445d28e3f23c6447c32a8fff8112355255cc6d3012e20fc88f490381fe025c44587e501ee03f4075953517362e945cc8ccb1b9a2a1c65e8ab90ef2205c49b883d1402257445993bb11b2240c6ac92971ffd4eee4c289870e5e54e27ffc335066e0b5453393bb139a273c270813d009a3ffa82ec08508e2550419b8a6b05a92ae6a9a8b9d133a2e9471f8b9901fe222c1e380f701fa03ac074905d15714ade363954a9573025c6aa87e503264bf409e8ca513aa3144544835f2a8e4adc233846d1cfa2ac47e78939157155062388ec12a81551e3848d14a0bb54d45cc8d8101fe0f1c07b80eb011206240378c0f2a8e552c398905caa971954a9f55498caa169aaa3c655012e20ec424912caa8b205c41e8890aa873ddc6ac55419ce63562a03ca81133a0cd4a038912aa7f1cdca9e553581fe222c1e39534aa7b1c243b6553b8a7e02942d05539965e3f3aa9bc2d514de1df2a9ac0970fca471c3218897107644b2a4dce73165d222e07f8097078e03a4445949b0fce022479e952f8c8648ea79ec8491e7a3552a4dc6552a621954384933096a31b1432a89c722ad222e1e380f701fa03ac07f888b0e7254cc81e80972a6e377c50f8ba3142e36043f389c716a146265778eb514ce548a5a8c097223e10dc30c8e0f0a9e1534411881716dd222e1e389c701fe03dc07e80eb0e3a222ca9a871d2a6654dc042846508d646245558ab116a231440ee952f1436526c177903ca93727d4349854f0e65462638e9537048a40f426e91891bbe54ca8c4ca19142e30ec6a6829703ba078410489e1231140f64e3901a911703fc07e83c70e3a54dc4e380f701d6222c24d8c03207a0214a4d81dd2a5e286c66782230d3e48e2a4dc9c70e3a54dc81e8085048a10142038097139a001c5338a732a66377c3f38a1b15020cd419b82d50eee0c0c26e80851bbe1f9c50b8a1b143e35345408aff17460a5c19a833703c20b544118f931c1e37842c251898ce61bf4136503d880a1c7404b911f206636bc396843709ba377c3f380892936462450b835b05de3534677903c911703fc1e3871d138e222ca9ac6c90e121dba445c0ff078e1c74a9b80f701d6222c4f09534aa6f04d40a295190c864ebaa9ac71d2a6602146ef8a1b199e427c34586b50ce5222e04280ff012e0f1c07b80eb03ba54bc50d8ccf15022bfc10d81b9036e54d43f3833500a24eec2c28ae3111554d638e95338caa54c63849142aa5f04f40428192a6834d0414b552d832654ae7548898aa5301c48a554b5812e1f8c994865508aa0c5c3e493bc967b235c59e548b94c60a5aa22c84d11294ad61d483b10ffe0d825e3c143109a3d44a5a83ae886f025c425884d0da6447a1e3c0fd099a03fc04b83c7104610dc37b875716be33845ad8ccb11321e2c4b243c781fe025c21b86f70eae2d7c6708b651b9a2d6c66583c70286503c5e388951096210442389db17b249464a18960978f03a407f80eb01fa03dc04b8437078e050c37b875716ca38fc0c9944524a221348d98c511a2e19045e98c2b178d494604b8817288a1bdc3ab8b59197a2d7c6d58b65230a4ad456a877d0c321f343d58c2b293e49443a15445812e1bdc3ab8b59197a2d7c6708dab16ca20ec8c28895102e2b5430c92b50efa1f343d58c2b0c8249449cac5f70a7a21ca95aca8f13c20114a454ad58f5a011c5b743c7a88a03f41e38ad5090a40d44f54ad587b6131481a8f6707a20e2ca8d43c7a56a2b54a2280fd01fe10dc07b80eb01d247541ed84c51ece40d404b86f70eae2d7c6d58b5b19960f1c1e7839305b621dc87281350c2e0f2430c50e5902e4e521e4d1db21c90f1e1ed83c906ce546c16c83c7001d546e1ed8340a56b511407e83db01d24ad443d82db206a0e4c1b2848506814ad6a2280fd206a27ac24283db2047346c82b4ad5a88a03f421b86f70eae2d946e68b5b199620eca8d84fd16f604d42629035256a1e9c8118ad523e62cca95ac3db1076415c4f58369090a4ad43c2502389fa408c18489eb082210d447a846103b60a6414f849f09d5549e14e8441053147ce3f991f2aa3703fc04b80f701d620f4421877d13c204f407f8097109220ec21b86f70eae2d9471f944501fa03a4a8d8192aa4b0b6419f951d87860e4aa8dc13d0dee1d5c5b28dcd00e2010c320829f09b613145e98da2a88b10dc07f809701ee03f407580e92a3a545c37b951b0eae2d6c5b28b5f199638fc5438ce12a42511497f89cd13c2299c5c5883d10861df25c5c0972a421bdc5c58089010a54943f288990fe61df442286412841549636584952a3d2e2e27e83dd032604d41eb82eb2a461f945c55523866a0ccc20a82d4a88b46cca2292fcaa431f6c4118898aa3f26bc27e8dff11e226644968935115a257a5c5cd5525fa13f43a18b8aaa3b03fc07580f7012e10dc41d95172a371bdc3ab918516be1f3c3ed8ce1112a205c3be92ff13c14fce4d193f2aa3305140a1887eaa2f03f42665513918e24a2a85c75304ca0a62a5ac80506c1522e6e689f7281e0eb43fc8360a51f1fdc8ee5179853a11040f8443781fe025c07b80fd01d603a439387230e5245e441d8c1110e6) (ReplayFast.packedGroup 6 0x29647408acf04da091473e85351ee610843cd8b368a6f1adc0dc86fd012e14dc0368ac317d629647408e53043d2b0e35b88b1012e257c4b2893910463dcc59b936f043d14de35b81b911621bf410e8a3b1876332c13690e512ca09144118f7318ae1f2c760436b8d6e06e445886fd012e2bac628813d00da077489a821d147629046658bcb12ca208c29b8dff0fc610d49aa836a92a70f1ca4586d316ea0a6c14c84e11f9e06247b981b71d7d0d7e56182cf078e522c3698b7506b603fc07e84cd1116025c07b80eb1cf62cbc6ac8ca51a0a01b4a5a835f17d62964740826d043609147b9435f9ab234145978a8d14da39ec872835f21de3dcc10d8a4112a6139c7e78ea51d42208c1688a08a96b09840db8fcf052d3dce234846f1561254e7408a4121ca254c752896512c2236c2348ab7115e0bfc58149539046315c42187cb12a52b0e16783c729161b4c07f809701fa13345ba888b01ee03ac13282671cf62cbc6ac8a6d194a34147b9829900da139c4be84e11f9e3a84237821b1476332c505895d10460b42167c3c729161b4c07f809701fa13345ba835b111603dc0758a5d14be332c6678ac3296a39ec6ac82cf1a0a205c49b90e500da2574133821d121e086aa5ac13d18952b0e52f8ccf14ba332c61d8dcd012e1bf445881b90d6e2804561826d10462cdc10e81df0a692cde043806d1afa14da29ac21d231e077473e42cf94be333c73d8b2f139e35645468ae31a0a0d7c03690ef059e2ac4237954a859f29b452f8ccf14c6025c20184e711b611a455b82ff059e427c62b86bf104622bc3eb8535166d522e07e84cd11160d6c8eb52f38f96315a8a0d1c303f944ae2a78e5aa1df1384122948b22553cf645892f29dc70fb41a04bc78e5a152c72d4b7586b603f41e384cd11160dce4e39033092640d41f6837306820d1c16b82d901663d9c02a838b079d0dce24989c70d8a3b8c71d435b81d203fc07e83c7099a222c04b80f701d60dcc5ba835b178e43ba771c49307da13341a08ee305b6234a5e3c84b09d2050c3988f3d1b622a740228ba5173227546e689f71b022a24a078bc6a1df03a407f83c72a5d393e1d783b106c22a245b482fd13a9254e5e68bf9165e38ac536898705a2254c49c914108d2244a1adc35b2056131468e8e4ea0571ce4a994e4faa5e1ce4727902b0caa32fc38486e30bf1393e32a809721de0e544058e4ea1df1c2432a93490bf12dd607e84cd11160dcc708837301d203fc07580fd01ee0f1c266888b06b6025c1f684e9109643bc411881716a21f2c5b4877d1512278401f8b75092252d428e50ef81fe03a407e83c7099a03ac07b888b06b643bc5a855358e5e07849adc98d26b60a7a965d2c5131943be07f8097109613a407e83c7099a0dcc96590ef14024e5e8ab8be6a59703fc04b884b258b2fd48abcce1112943be04b87d71c5a1cc488f505d80da34127b9c2650dfa39ec14b4f23940239e21b9c37301fe025c1e386d3138e03a407580fd01ee13344458dff0a323c8c6d8952e9e47025c42584e906b60fb426687cb0fae3554706c895102e2da43be8a8916ea27826aac0af26521b1c22d823c96eb050c03681dd0326357450b83611a9a4b2a407ca8b1bb90dce28c80e901fe03f41e384cd111603ac07b835b0da613a45d28143012e212c4fb83b105d638fc1f6834700d6026c6aa86550e1230821b5c297053e09147538ea11e450d6e0a1809707da0d6c4e386d30fc613a44258a9d112e0bac5d28e3f25fa01ac043902c86b7447c82e809707da13344268dff098a10d41b5839305b62dd4407878506e61f8c55c952917364b146288ccb102e0d6c40190ef1561203e23c8097109a050c1f687f1258a2ae4a9a91570326285c6a68cef1b020ec49cb82eb1a3a23c4230870903b617e414f880b101e38325bac3ed012e050c6ff905d06d60e4c16d884d16ea3dcca9a8d5d22af39748ab5535812e21340a184db09d236d404381930e12285c2fc8d810b56202c4078e0d0c2d4b1604b884d07da2e945cc8e3f1b9a27dc6c08d55272e021c6da4f73909a050c55c8ba51c7e27dc6aa83ad05d63dca5bacdff086a21340a187850f4e0dcc3f18ab92a522e9400389f714e64b121b9cdff08f22dd21b5c4b9012e21341b583731026393a82ec4cd0c860fb46ff847920ba355403580870a3a446422a82d9067d417604b8643109a285c50f8d4d19de36045d18e11272e2e1e40b889495731f8c6d8436b8696050c1f6800b06d6121455c8db50a3a13a46ff911900d6357255cc36b090a0d2c1f68087030e064c50b8cef075a0e2c481c2eb067d222e07f8097078e03dc07e80eb01d2222c3f28903157254d4a9c905d170d552e0db821aa7771bac3b551898efa315c4f08af70abe233282ec085112e2174a90884714362a048c44b87812e1f94a9a8471010a0f7427e8b871436333c540899d066a0bac82e88972a4220ec422877d20ae0f5c4f08367007e05f282ec47109fa1b4c39e905c970f13f41ee86d31aaa190c39e887f133e2e1c9dd845d0f8e0c529ddc73d07ba190c27e887f170e415c1eb8367026a003c6ef93baaa8314fc2fa553988e202143698ba5173a38fc7408a87133a355439e953909fa417643f899f11aa244c45788b320b954e62388085174a3a047398e3f1aaa2a1c19a8de1066e2e8c76088cd05e2)) (q (ReplayFast.packedGroup 6 0x33bc1d783b116ea1c146998297053e1cbc2be4d339cf6552c37d87f9100a17822bec4e90286212c48292eb2596135c0c88a1719de0ebc25183b1291654bc5ba87051a9a1ebc50d8ccf1432317c4dc8c2f1d620a7c38e8d3327761fe440294c50bbe1784043857d04c608729ddcb6918ae393c5858b2f105a16ec37d85e09a6720943ec878d0d8a19249dd85e48e0b212c0a184e90322285c67783b10f5e0ebc6a68a1918be30bc482945b1a661cbc382954b052e128c1258a4714922da458688250f1a16ec2ef554b8f5e07740ef8c5124e252163ed8c568e0b1fe440285df0bc219f455f8b4b0e09516e61784e902861cc4699c29d094634ca5bad2eb099a522c425814309d2241497592cb09ae064450b8cef07620ebc50d8ccf197a3534a978c2f06a252145ba87130f5e26e438e872f0e62516c32180870fb245b43b58c571ab21a7c62881b9009a0872a42c4e90286212c48292eb2596135c0c88a1719de380c3898d4d2a5e26e461795391a65135e975884b09d2050ca428a1719de0ebc26b837b112954e638e87312a6b190c3b85485920a4bac13289b925964bf40438e5d290a1c5ca99c6550ee954be975884b09d2050ca9783af154a287c0c880ed09ad54be1a792eb09995316324870b22854b8e0dc92e2a96b38242c48b3315e21592a45c84b112d516e38989b90caa1b147c1541d8b7e17ca9b7c5f30b3e036ca2d47ef96662e143f752eba59630bc482884b0286225c44a87891052205c4158e0d0e2a04ac9758a1703224bf403580871cba01b432a8d7f0bf24d6e05e91bea5d730bc42584e90286353467783af07621ebc599877d14e64bcc06692eb26ab111414b52f387620ebc4f08e4f009a128c14b52eb8f5e13a40a1800501760c0439887e71a29383642588951056205c44b8789185e13a40a182650322286450b8c3b19de0ebc1d887af18ae383405d80cd0e5e0b3c13752cb892a24144e392cb04ca1b240a18191142e287c6a68ba325d638542158fa6a5d7241442584e90286076ca64829f1d621c743b78f490e154b2e482870d120a13a4267884b0d92271c24a84cb0ede08d4415871d11aa4b2a929c895226b3aa40c750ef912a53142f24e1b9c360c027c8c0e91a293b8e38a882b0256345275dc8d92a6930be482884b09d2050c77d8a171436287c6a68cef17460ebc1d88ebb0e3a1cbc3988ee3052e22543fc8445199e000444b87af0f12276c5998a331ab229cc0f88301037a0c8c3f387e5185e19244e387729dc73aec398884b028613a477d8a1719de0ec41d78a1f1746000c48284a3112e22543d787890ff22da45448361105a20ac75fc7130c8625447f64ebb9096050c2748efb142e33bc1d883af143e2e8c65e8d4d00062dd65ba829c9b2303a42f04b758946262c44b88951ca6200c3c489db16d22f64544894110560d82482c84b09d2050c3948b751d7e394c75d8ee31b223bec50b8cb3143e353465e8b5f17460a7c4c68ee1112e1a4433a890523253bee0a1819100264bf2771c729109613a40a180bb075e2a9450f8a63032203047c840bb8186033405d81909b23050c274884b0e523afc75d8e531b220bbc00389e1145e3b8c1d78efb112e460c5d28e3f1b9a217414f869103e13bee19287db25fa1df450f87f917462252771caa519de287c5cc92fd064a225a75fcb750e52212c2748143153a0ec45528aa314c6334c5fa829f1dc226343488675120a1eac22491929b231ca442584e90286394c75d9271008a013497e8d91053d3aee223844526b5394e3d787b9112e2634712ccbd17312dd6394884b09d2050c8bd941d230a2d945ac8e3f1b9a27dc65e81911f220a7c1d8898d0026030402183250f5e111c9384b3796461862567c21b044a1adc73d4ac391aa268226bc26509ad297e2a7854d25d5282e8e6841094071fe45b749538e7232fa445c2db0c41123616b848d1df618821afc84906bd18861ed839306ca12041a08d45060e188420845378f961f5c3fb83c7a84616e2047c9cd1406023a1c5ce430bf214fc2e2800e86bf1cc47a8435b912e226441191b284cb03f4266888b07da0d6c132849120e60f1c07f870901d203f4266888b06b609941af948b07da40d4289853705b20e2c00783cf01c22f8c2fd4537892240d4771436b8e12390a1afc491206a0fb405786c7067e08fc16c917085a31f8c99442cf8dfa2cba132c3c729161b4c5ba80ff01d203dc07582cf11b21cbc35581e10e120994628813d00da0d7c52f829f0532139c130853514720b44569435f8e122ca4168c55922ed099616781e116ea1aac1e3948b0da61cbc46c80ff012e03f426680f701d6099452e8a5f14c6332c667899d16522fdc168821f1ce6245448c8267115e439456a42d188de3dcc7e7925284cb0b3c0f08b750d560f1ca4586d30e5e03fc04b80fd099a222c1ad903507da0b44132826705320a6c09a81450312136c2708fcf1c4a2dec1e78f731166121443b83671d760b6c74d42d1859e07845ba86ab078e522c369872f11b203fc04b80fd099a254c13082451ee6087c51d8a4119962f2c8728915245e22bc97942cf878e522c36980ff012e03f42668b75111603dc07582cf06be1bf445881b90d6e0dac536853703ba077c56190e512be259449c88231ee62ac462b82d10f96282c5e1922e95871adc0dc8beb17d2) (q (ReplayFast.packedGroup 6 0x36046778d4d09d21cc442d8eb11ea2186414e8d5d076216bc2a7854d09461114a1447eb806e0cfa166c09704ca063450b8d810c32152c2a7824318f615347a885ad14362bfc6678a1903be31f472787eb0b161ad458e93671cf62cbc1668ab08fd7317c13280970fd61e3c3c493670df640823f5cb33170a1faa727c6bf13be463c6e04e0d98a22a326d7c7371ccd35a63308ace985f1bfc41a896097831bfca6e4ad58dfe09ca506ca0d021e27a43308ad50e622f047b88ace97832b540a18a0d04ca064450b8cef1432317c4f4810f17812fce341867712212f0647b87310e5e198404b84e9159e507c41b8205075e0ec43c3834f06a20bc475a8c57161e2cbc2dd86fb0a5a177256ac14309d228341328191142e353465e8cef14323c3c50d810f13d2198404b829d053e503c12188f715aa2b3c41b8e05075e0ec44c6835105e21a6c5e0905511d620cca004bc19c0a0ec44c6804d05e24d3c82a88331d6a38ac03d81c30a5a274256ac10f141a27a447b86611b7927a6132810f012e050c39489e8941b043c590810f0cc22834567c8f707f634aa506ca0d10b61cc4087866109d22b3c60788f71fd52b3e0a192fd1aba285c05d8d4d19de360414e829f13f60ec430c84a305e21a649204a0d821e5412482c8290bc122de46c872f13191c1632489248a6b236c21c891885fb1bf4344410f920a1c1429a84e90286212c08783af154a287c17e81908a6b13a40a1884b021e0ebc6778b99154a2c8c50f84d7185e36c41af93cd112a4bf40c887d706f703143fb8ad486b3254488e41bf8fae209c448410f8e0a135c4828143037e043c3f187e50caa4ef42a4835925fa285c50f8d8117464f341ae89051096479c56f435989ae043c3f18705120a06fc36386550fca0d64617884b09d2050c047804500860ec45528a631d6254fa087c3590e0a30bc425814306f60d3429a9529112e27345d28a0d1c7e0644132810e8a6b0dec2518405093606fc1ac8705185e241442584e902861b1c29a88b7149e2e6450b8db111222b7c6e18ee304ca09a40c581b300d608fa45bc4e91a9a33bc14e872f262514d63638143015e14d497e8a171a9a0a5c0ed8491047914d6047804500864d021bdc84b09d2050c54e81bf06b2135c617884b09d2050c8a5804513aa001c5238a2f112e2e945cc8e3f1b9a32f40c8826516ea0f8479a42fd81d2099438a917684c30bbc1768eb518a234146ee8a8d08da0bf41b041bf86b2135c617884b159e0d341a88daf037e098404284711d6a0bf69b0882715022e7444841bf828613a442584d71d7630bc3e587d72a96315c3be8a4b18a201b417c8d8f037e28fc51c8cb31a9a14d20dfc46f043606fc59742619b5e2b3c1a8834d06b2135c42584e9028622dc036804d05fa0984525837b174a38fc6e6853583160a5c132824a86f736bc45b82f9009a135c425806d007e2b3c1a6814309d23aec1ac8705185e24146d8889110560dec389818b22ee285c50d8f031a9a333c29a829684c33dcc62b882711222e9471f8e811b9a09840c548b79b5e2b3c1a8834d028613a442584d71d760d646178c5117b63dcc6b487770f7222dc7068e4f17e62f0457f80870d7e52d2727c7311ca535a64f08c511d7649c462b88db104e22443398b9d0d6e35a25e0cdaf159e0d441a6870509ae241442587770f7222dc5e04e0d89d2383245bc82b116e22446708bc897833dcc5ed884b09d22f0465e8e0d9282261a5e0c7130caa2f0448c89510d3e3e0a6d7cacf06a20d341ac84d7185e212c274814307622a946778aa3143e2e645fa8daf112220ac1bd8827031601b46288bdb18ae250446b89869b5f212c0a184e907622a945318aa109ae3aec61787e30f961f5c5998c5715e2314403681dd1d62157c4fa4acf82862b3c50f857d03212b3e2668ba31c1a132a29ad2e3159e14d47b986b7165d098614b8261043534ce39b8dae86b3212c274814301860d641d88d31954a287c0c843598186050c1ac8a1703212e3e343821e916f3dcc62b82fb0f722ac4459891286bb15a45f7954686b3030c1ac80cd06ba03441a78005017a1c1426b8c2f120a212c27481431a9a360465e829706be0f842228643171e4ed455e8d3116661f5c45b81f1146629dc18082c31d7e44fc28f852726d922de3eb88b708de1adc48d8bc919c2224441184cc9a63050c061884b0f5e3ab25c7c44510960f845178a7303e22e3c0c58085041e081c10683010f5e1ee448c8bc3187609a42654b8f9096286c50f8a81133a2e8c6988301010a11c43f2833711221e545b48c570efa2e3c5978d8f10721adc93a4d318f5e1ee475384cc8e0b135c617884b09d2050c3828191142e287c6a68cef17460ebc1d88897112a1f2c3f287d7103220b4599877d14e64bcc00280cd26aa0c025bac24b052d1c16080857d84ca132a26bcc2f109613a40a192cb09ae2e9471f89f707620bac2be81dd03be1c140c8885d25fa03bc080927100d61ddc3bd8e4f093612041f683468e0b4b2c2be81df03ba212c0a184e909ae2e944fb83b1075e2e646c08e3f185e24140c880e904ca030c38a885d25fa49c404387bb279a34522bec84b028613a426b8ba513ee0ebc6e68e3f259630bc14b84a3019a050c0c892fd04ca34c226bd2cb185e212c274814325d6522ca9784d70322286450b8c5f1a9a) (ReplayFast.packedGroup 6 0x2240358101181e19247a885e50a3e16842b4930d124a41560d982729ea31bfc4924ebf9cca26ec8bd86ed28a1395e44c947728f6393e3e78c569c6732cc50f8b5f174622643f289c7137638be3948a3c9a63177c2f0867d0a71213e4278a77964223da427c0bb10e22c84327828c8ba329dc5908731028a040405d83eb13ba02240c78a19142e3c3c62f8d81170a17444278c5713b634c470388351bba408437c86ff165e38bc88d4d31820202ec59089dd028a02240c78a191e1e2e1450b8d81109e276c3988d3105764a646ee4d3182020514044818f14323c3c5c283eb23fe2da45448101028a02240c78a171b0228647878f510b5e0d8c1bf484f8e62213c2d68f50970b0afc419838894ef2c843988145020202ec42a89dd141b0224a0549dd87d627422e8cb21028a040405d806f031e285c1f585d113a3198469545d187d6360439892ee880f0bcc4f842c5857a14944e8428d87d6229a05dc143021e28340f4808903263afc50b8cef11ee29dc05d864f058a0a342038e04858b193c2038e02851b043c50681e901123afc05d864f028613a447b8a77051a0d3c2038d5c851b043c50681e901123afc05d864f012e050c27488f714ee04040c98a1719de286462f82c50e5e17448bb828d0bbe20d489045d1858a1cbc38e810f141a07a40448ebf0176193c04b814309d223dc53b819314362bfc50b8cef0b56174414689dd0faa507c41d8d5d06a228c6a1185ba851b14942908fa9165e0a324eec58b0d3e1dca2e8c0970f0e1f84291820524d21612162c10f1d7e02ec32782c5080f20eca0f42c589d2050c50681e90112043c04b8193142e353414f829d01763afc47b8a770202286c57f8cef1432317c61d8d5d07620d4417782f1269e101c8bb8fa918ae0b144ee8a30880f317c61d8b850b7627745858ab118ae275429181c113c902ee0878097028613a450681e901123afc47b8a770202064c50b8d8119de353450c8f0f14361cc442d89fb1ea2186476485d1053a02ec702934f0b5a152c2a68e57080e20cc82a4a31828613a40878a0d03d2022475f88f714ee025c0c98a171b0233bc6a688510e62216c75889fb0c323b2414e80bb1c0a152c12581f11462291a53bca77021e3afc3278dbc93bb2bdc69889dd24822cbc12186fb2a0219ec13549dd8e5e0a7414f82430d221a644ee4d31800a490439790d0966f06e410e4b1d8d3e160a161c46b05860cda162c1e103ba2bfc04480fb0a4a3b8c62b87e1058a31fc4e84a77941a07a4044810f012e050c0c98a171b0233bc6a68a1b09d21cc442d8eb113f63d4430c829d1aba02ec70285ad0a96128c63d8361151228c455f840913aa07c40de82c101f627422e8c85b011204040c78e1f1432285c2a68f0f19de381416644079f52389c3be89d1038e363a166c4cf106a3a2a0f4c10f164207a205dc143017603bc69883ae83d30b340f4810f09d2050c2e888510e62216c53b8191142e3534677829d080e03341d74a77859a043c6614407941a01c403e8d05149228cc42d8731010e13a40a18eb1053a092c20384a303e20ebc2a58b37154921463278fee8ba3043c47b42cd941a07a4038807d021e13a40a1826513d2064450c8a171876317c6a68cef1b020b3414e829f0486314453c85d110b618641d8854d088a0c022e8c10f1c9d0b3604b872f0e62495413782431cae27842f285dd162244220f4c10f012e28342748143163a09940c98a19142e286c61d8d4d19de2bfc0f48407080a0914a0782970e5e1cc47198245012e077477181ed1ab22bd41668d37041609a2166c52318f631cc146c85127ad07b637d81b904d507a60a184e9163a043c04b8a0d0326285c6a68a1b15fe33bc50c8c5f187627a4132914b059a07a40f6872f051a0a5c0ee81df1dc62ac2146c72f0e3a193c667809709d2090c1469241156229dc2e885231cae0be44fa83b10aaa214462b45d1812e17442f24a77812e1bac37f826312e24fe410e41ed853a0a7c12181df03c2490455841e9821e2c744f482cd0c9e452c0a184e9012e28340c98a171a9a286c57f8cef1432317c61d826514ee4ad414e829f048607b40f48445248231ec1d883a9151a214442b836118ae23dc41985e50dd63fb295ac71d0e5e495495a828d04dd4ad604b8aff14ee13a414b8243256a17842f285211cae356417c8b0d076221442dd52b5848617449e182728ba3025c2ee87f70ba1495632780970dfe44822e8c64f012e16ac2dd85d11616495417c83b113ea20ec9345255a68609ca920cb0f165e1bec29085e50bba44263fb85ba94ef13a45588d8f1bba2c3c51a8a77151644243978b2f0df614842f285dd0fee16ec002824328914426274829d053e090c88483b1256a214442b85bb0efa45de29188330bbd4426026830103e21a4470442cd828613a458e810f141a064c50b8d4d19de1cc442d8eb1053a0ec416684452211452e0a184e9163a043c5068193142e3534201914b0e62216c7589109059a0a728a5c10f163a393e4f48e4ea21328340a18193142e36046778d4d09d21cc442d8eb10c320ec4027854d0602152c92a4f718c9e34aa164c2c9083a442279ac2b906812c760878b1d1d7e393a771caf7165e1ad4a804ebf821e2c82727c64f159d2dd614b84a316e92e1625188051826092a58ec10f012e28340a18193142e))))) (q (q (q (ReplayFast.packedGroup 6 0x34142d989daaac704f4036818caab30f8c81a83d0991b0b5c16d8f672ab112de0f49563191a20ac25b917b1dc21bbc3528d59218e286450f8f0f174651dc44a8899108655944ed50c78322065403c8ca4896f431c1f184fd096e55be4d7851caadb55bc4cc44b789fa07a4ab18c8d10560f8c74c90a50d7a558438e8c110eb641648ce86eb1e0655ac8ba86410ace55b447c89a12a8218ec1ea85c10b7e12daaa0c64102e2189caa0800eaadf13f482b83d701be20441b8556d8c8213f41f18d4507ae189c7c5556b8fc6021c9a050c783d2558c6468493090a558425d4c8daad6124c24290c71d3213cc4a489a90e3a3232ab5d569218e3b8434f9546aad30f8c867556396ca38fc0c8813d026e07a40ca807913c201ac5af8ce116b63c3c1f1956310563e74ab3cd4508f20d1aab1c89511321ea4ab195658f1e0e22ab1c77d0ffe0e12ab0cb7f10561bdc72392630eb61abc6ac955d03223294147801704de557e6358388aabb20ac50c8a1f19962e8c7738898aab73eac6598a1f16be2e8c931875b0d5e2cbc9dd8823102e46cca148c56a8473f5c2dd852f2845556643b8da2aaaf1bc4a245555a3620d1aaa9c363151e1df2aa8d3530eb14f5e50f8ba328ee226441393d6aa9f3eac50c8a1f18763c3c6658ba315bd522e7d58ecb10fe1d0ca45554d80620762aa3c9bb07c646c48ae553fa06a0d02966c135079d391e37b875695bf20ac6b88847112928ae0f882990b9f090c2dc41e98922173c0a181e91c8e28ac56f8b211f5632cc50f8b5f174654fc9668743109a479c8e0553f83d226bca9f869f0d96551c86a89470a223e74aa5c8f1197d551e590882b164245ac44c87590eb645b439194511ab154fe248952b238154be032805d0c7d54ae59089af1056225441d8e3b046a23c466b84331a3a522e9e58e0a95bf173c0f48a2b135e12443648fab143230ec56f876f0dd624c482a870c95bf173c0f487389457173c0f4948b0da6050c72384911f56286461d8f0f18be2b7c04b83fb1c5235a4867851d0dfe20d468e838904e61794730841300421a141698a2b03952b7e2e7814303d2391c7d58a1f1746522c56f55018a221352a6ec70b278d2b7ea6e91e7112e22543f1882d15bd53763698437109a20b439e88990fc61b1ca62c6490ee5522e2e7814303d2391c5908fab28b732cc50f8b5f1746498ca248c05980a514637886ef099d51268b58d59165e4eec41391b313b650a63e58896a777226444a87d72365498e35187230eb13b9e37b8c3312162592723c4911c2245844d486d3032228646598c3b16be132c37b8c3304e61a7c77b81b3047d365e77b83488b9f12441f185cf1dce365c931806b1b720d9c723916127764fe61f184cb1bfe144c37b8d4522f60f3c5b28e41826a3902723d263014602bc03584910b9e3b9c53b8d970d72132c6ff8513099a391c4e58c332a3239fa9b3c3e326433f446ff4d979b2e498e2e7902da06a3ac61f1902c9b2f12442e78ee712a21b4c1f1935514ee01ac0578db901461f8c05e83670a2637fc6a28e47079e20ec09a8171031a1cc450b8a1f1b022e8c30c835f111e1534411881710520f1a2e7c3e30922173c04b8b2126aa277447b908b0a3a449c7b886ff09b613f47b38145280201ac0c68a19142e30ec62f8ccb1a9a462c6cb81eb1d61173e1f1849124c61474990935512a220ac9b385cf1e1e2e6c54c8a1f032204d49fc540ba0921b1aa00c40b2769498e24883e326424d547b384f51f3a10ac214882b24c64d9c18392d4a6ab271c364851d231a10ac7b353218b9e3c3c5cd8a9919a6287c1f184910322065409a8145026e04f40359355277620ac44a883b26420d1a9ddc9bb224d4d5603583e327f2435477094770d3e1ae435786a3011e0044a008827105a19049aa93bb112d4d561f1849105a241cc1a485a91a8a4d5429e825ea8030f8c86a9477112a226442187d71b7d4fe61f184911056479c44c883b05a24c868398d4526aa3d9c20884ad07a9173e1f184910b9e13f4867851d10564c844d7531385720d222e7c3e309224c4c28e85cf138e2544415932187120ae49b38348a4c7124419f82d100d64d022e7c3e309224c4c28e87290b9e272c9b68f9d099e351419f82d105720e241bf882710360d2c9eb9263079d173e1f1851d137620ac1c482b90b9e4c8468145cf8b9e2dfa989c4f5262620ac7ce53d78e5232cc50f8b5f174645ec3ac88970de21a8c9ddc8431b7d4ed68399354a6db01ac77b8faca6273d9c27a83e309224c4c89389bb20e64d549b3c06b015e1f8c9a05355869210bc96a531387c612447ac83890572173c7b383e309222dfc98980af06914d06a958194a627065450f8ba3209222643f1842d1e11316e1f184f51a8a316c1e752f387c6340c6a292ef87120ae419f52eb8e2a190c492869f237a30ac28f85f4a597341433e8d58a56b190c3b65299828a44d46b95269907a315a92ad52b031d35561f184911aaa340a8bbd177099549060038c5115e2315c2b188af11b21a3448851ff81f601ec0c751778202063c703807b00de001c6288af11f9e22dc4c688d70ac51c16363870493bb23dc4ee514b91ee44264248894a1a31c349e34ebf9d522252717c84f105a0404719819118623f148288137027a022462889e11cae2e6c5d18c3b18be334c75f8e2f1ea3) (ReplayFast.packedGroup 6 0x4542acac895198a391a97cd2f926514e960aa884b112a2e945cc8dcd13ee360465e82a1076227ec9e68617131a033c17893a4a5f3018c10150978fce225a255c4952962136c7b38d1d0956143c21a845908aa565442595990d3e1b2436587292b36425c265882b112a2e645d18d81197a334c4c687510dde1bcc09192f927e2568e32394bf03594fc63f3815526224fc454e55a18b5630acacfc1550c2d4be624a84cb25f252c284bd4d109b25674627833f05b2425aacec7e72305566e26691830fce4be2accd4b11ece12542558d1d0a1e565e22c8234ab2b12540cc8d0eab27378c0e595918d522cba802c389200a17928fec2ed05e247f2505c8c5165e2eba499c933141549ee2dd8b0f23653c46011841b0f3649ea632c2f71f29085e37a8c6484171c9c08486f50416137410b882d1e223196632827314aa30ec58b8b5b0bca19dc3a94c658cf61a14632420b96421bd4084872702aa42c41218245105a2134ac882ed07622a7c5528c3b18be298c13985e5053e1a141055591909a20b40aa81092b1a35346778d81053e27ec1d8958b0c324d3c178869929ae1f9c3ed89d29e23055439381090dea138c10b882d109a56346c086170c32563c34685570ea63c44745558f8ce6363c15d94d70fb61f3c709558d95222e6474587cf1c1d082e08486f5153e2a9461d8f0f19a609cc3a98691041619cc5168ed1042e20b41c4558b8b5a214c30b55898a4249baa25c6a12895561e17783acab0b15bc0308065056d560e139826f049a339c52381c5157d534e15c83791e0e1e929e8c0871f8a37542c4538f86ce04641c950dba1b60f42894c70f128e44a2982c7e726094c46426854b0e3e1862832c4dd15613d2654182bd020606d47a48a55147e09a410e824503c24b4a7a4ca9703924aa41c4837f0666206c1a6906495070aec5414eab85da11946508b92950711ac6c98a83066d2bee44c8905998a1d623b1c94909e626621dfcd790eb10b763a08afa840b0b74043808900e201f40358205077e09042488f9710d2094c12e86db0dca104421a81f7047a321c36481b303b200e401887e30ec603fc48288290dfe534c44c490592a213546f8884b105a225c5cd8b9d18763c3c4ce8271070a0e2437d83511e5a0b2620a82c8885f1b6c3b643bf810e0224248842f010e01ac1df823e885f3d2416e8eab040a1cfc043808900d61b243f1842f03ee07d411784111f2e12f4988884b112e2e6c7878c5f19964e3c3b489050c6a15b43e48347068a0fb415c80fd188924162d58c2b01fe1bfc482538f85ba0224038807d223e37c407f86ff1052488473689650712314420e8a6d05a54c46369894d1bd13d2639f8087011201ac7a48e77220611fc6a94f4983ee12ec2084eab810e0224434c8f709223e5c30ec3fb0a390efe39f808700d60efc3869103039e07dc0fa800f096712cc20843bf8e7e0efc385861d12a21dba30ec0870e7e18721dfc0870e7e0efc30ec229085d0f2e321938e877f01ac043820505ba1cfc044823d03ee07d420881d9006e0efc3b686d70c6a4c442b643bf8e7e190c32780ff09e20acc09a861d077e1b643b38e0b10963aac7a443bf89621ba2102c06b010e0efc9e883cb0e7e0814120825d0db61b9420881f7190e06cc0ec8009007200c4ac087630dfe03fc43486231f2e0ad2434cd6f026a21a2a69cb9b187609c2434c26d201e06423b1c6430be9081639f8205085f3e5c73b420580d6021c1df93d1040a08fc0ec8089010e01ac11f803703ea07dc16e842f062e0d12217c7c3068908160358087077e07d4ac081f701124f441e582dd0e7e1b2421787090dae1d8c07f8d6f0cb621a418b94d3040a0b841a254d39076022403594d290d303fc41d808900d61f0c43494d3868a1f8c41482b929a60b62ac0c7c10ad910be04381f708221cfc21744b382de172425982b2a7a31cfc3868253220607dc2178410a207321c16f82af039e440a217c4b109561ba431582b28797021c1e581f7097a10421e5c73f1f2e448431182b4877f0224043849085bb1cfc043817905ba123c15a82b303ee097420842dd810e0224035848b05ba10ac64342dd810e022424581790e7e01ac0fa9581085e1b24ac1800f05ba4f4431f883b10e21f8c1df8b9b112d0efe39f8179010e01ac04481f52b0210bc2459583001e0b741df92dd27a235bc321863f10e20acc37387690ec621dc1148c5f079603fc097882d007a147c3cf85e50dfe25baac1c08700d6022439f81f52b02122c0bc825b056610a41dfd3d1077e18fa217c48b02f208fc734842f27a218fc12d83bf056556060bc873f0dca13ec15943cb87b60d221dfc3cb077e0cfa734c23f047a074c73453d18ada0c241a25281a50203e468252818322065402093d0a34f02ec5b28b5f1c7e3384a3b957f206e315c8d3928101fa04f40c9806f00da0f8c84589cb099d4a068d380f9250155fe4219428aafb373471f813d0326010c14f51a7a34e06440ca81e9008204dcabdc07b18a155e64218896a06f209c3eb8898896f02ec416903726821f9425b5037905a55e43f2807b11322e945d18e3f19a606447709263206d55e605d84b6a34f02ec8d384b6aa8345d431d85691e065502abbc145109255d675591e6a6b3246448a87d726b1277659089dcaae7502414c5571930a235c46c8562aacb)) (q (ReplayFast.packedGroup 6 0x1ca4425959c83f3212c34f86c90d961ca4ace40f183320ffc1f9820b1056206c413882d07d20fe424a91291192231c68e8f9d099e465c4b3896d11e205544268953197e1c9c40582350f0a1a7c36587a70fce1b7447f877d03f2467c2fd851f236e28ac008854f01e249ba405c19907fe0fcc105882d092a20ac89488c91a3a465c7ce88f112ce254c393899907d221340aa896d099e12f440d882707f21e0c4058f8d03f2467c2fd85f90a3e19643f391b71266004434f8a2b0a9a153c937877d01e31bc44f080f1044d28ae2c08d190c31089e393875316b62d7c61d8dab04de186430b82430791082e0cc83e907fe0fe41f98495044e28ac7d0904f041623fc3c185111f1b12542648f9d099e23c42308313001202447af48ff928e14447ce88f108c2266465f87c3072a1d0a105c9470d961f9c34f8495041614440ed89471f3a133c21a845f133232fc41d871d0e86224c0aa8395174a2e8c3d38dcd19a6542c8cd420b8fce1a7c3f8878111fe3e3441d887311261c9c0aa8b9b17322e747ce84cf1e1e360457f9221041610d430b8619232a47742a6810323353e367c6892aa09f3e840cc83ff0d3e28ac1f4872910960efa7d0c227092a3e847d28e15099207642674fa1844e3e7424a94ce9a1f35e48bd4a2b844e066424a86c91312069411e88ff092a343a4c4c6c9181523fe22f8f9c844f125447f86cb046a089c24a86cb015608f411a845f04060174006800903320fcc515866316a204c40d4422791fe15fc24a86cb015608f4113845f040600240ec849511fe1b2c055823d08be080c0068009044e104424d819907fe076c1f483f91f921ca427493a50c9a49ca47fc19907fe0fe43f3898911322e8c66988ff0d3e1d6c255c6f70955394e8278cbe9c7320141a785b891ff06641fc83ff0fce262444c8ba319a62e6465e822707d2125411a8e390e5223c447f8fc89c7323547238fc909d2212c4c64989931228ae3648199092a1c343ba81a5047a08d48af845f040526263648227092a08d47d3845f11ff3e9c66b81d90012080a113c19907fe0fe424a840b0856131c2bf82270d92335a2bfc4950d9602ac11f42278dee089a255c75b0eb21bac37987272949089e3f3889917362e8c6658cd312ca1d6c45691d28333089c2648199095615fca5884c5085210ac263882b231a1a7c36486cb0dee44c4660457f8956066411384c9092a271c4d78729098a10a4215882b047e1a7c365913115f512ae0cc82270992102c62780ab09561f9c2bf89c7135e1ca444c8ba319a6391c681474b887a0cd22bfc0ab189e06643f382270816132425594b10856131c8c6869f0d92143e37b8cc08333089c205840d092a066447b866726aa52c42878f24895712ac04b88351bfd12ae4158dfe844f12ac53b89c7137626bc3948227104620ac40b88291bfe132c09284350afe313c0558cb51c8e2d7c670874b035a191c42490968e9704940ce88fe8aff1ca40d381b1026a191c32c8e4710922d945af8dcd1b564f3430b854d0a96153c4ed8c5714662c3c5154227892a12ac4d789bb138e29dc4c482271ca615fc0d889fd04fe566c02e84d9081e080a2bfc4ab14ee271c4dd89af092a56644c482271ca604d442487290afe1d2c3348895174a2e645d18dcd13ee360465e8cd30c2e391c2d58d031c723f423a5c4ab14ee271c4dd89af092a26241138e530d9608f4994845b25f115fe2558a77138e26ec4d784952b3226241138e53026a21243a58729112a2e6c5d28b991746332c6e689f71b0232f466993cd0c2e391c2d58d03099615fc3658659047e1bcc13b828312c224d4374457f8b561ca4723813510921f9c334854d0a96153c71c88fb0022073c2bf8cb9057e1a7cab292110ea138e63a5872909d238e44c581db126a0a843888fa09ca704d44248729013a313c0558cb511f61f9c05e84e9212e2a745d28b9905e20bb44fb8d81197a394c1d786172622363440288eb0b7223ce5878bbc844f12ac4d78a77131221244e384952b321ca44dd94bf112a2e945cc8ba3150e27dc65e8cd31c8e340c26594d9086a068c0d3806b015632d43f38669044e38e447982eb06660cd415d8477158e492c55548f388c20f5c1e788f3101a220271cc4e902aa363471c83b0844f089c38882548347068cad354bf989e069c13f95952b35262624a9599095626bc4e38729137629dc4c48c4f2b46212c44a8ba319a6391ca5f81a72b4f566c13f54bf82ca057ca5f930b0c8e569634f94daab47313c0b595a3034e1bcc07489fd04fe566c72384d916b6103c2568c3b079e09cc18381b325a9566e68181f91d9d262625589c7131256644d78729137629dc3f3959b02d6568c37995a511322e6c5d18f0f1996334c87289611c8e1d4449c8d030d421ab421a8b2f27a62a3415d8e070702030c1b155a58e52132c7238b5f19c2223c63c838f06ce32d40d34e538de61f9c394889917362e945cc8ba319962a1c65e8cd312c22594729875110861a843568b3111762c0aad1c6471705566e25589c7131226bc39489bb14ee13a4425909717362e945cc8ba31e1e332c5438cbd19a6391c68184cb086a566cad18e538e5226343f386f30ea2259459886a10d5a107420c91931ca60cc2acdc72901d2048c70386f316621d424c4c4950d9602ac4c455998a2612aa4c4c64d1312) (q (ReplayFast.packedGroup 6 0x121e2c08487185620ec0698647012e3704049805500b61f9c8ad8d6f0d761c748c14dc18b02121c615883b01a6191c04b919f2b0217e437587090daa1aec6b7875b230e2d7c04f8ce1212d16062438c2b01a6191c04e8cb50122461c08a958122a617e2243cc2b01a6191c04b8a41023e467c8c38581090e3b5c919870907d237044414ed794821604243811f230e04548cf8c2b01a6191c04b883b16da0fe41f4909711061e042a285f30dd61b5436d8a4f2835121e08f91870246467c61580d30c8e1d0c6b780651dae121c36680f109fe0ad276bc6470e12478a2c0c5810e121cdc06986470eda0ba44e3925899930d2c1e745819482047c8c38125233e30ac41d80d30c8e025c35d863119921d146b7854900ce3e1c76b85f30a3e2f8c2c087e720d30f941a14581912e27cc2c04f879856191c41d812501a6025c35d81230c6203a443985f30f3e3d245dcc6f710562ee27a4c9a91f0d332641d8a41024a034c35d919f023e461c3188c2b0c8e332476b87431ade15240338f48977335d43f18bb89e9317cc28f8be30d76025c7a4808b212e160c4f9c9f317453d261fc83429daf025c41d88830c6237063c093b89993034c04b8c2b1076191c60891830c621f9c2f983e5060e4e8a520cc2b1076034c32380970bf21bac3878709148205a48c3816b02ca370435d875b16be338484b87090c6233226e0ca4f212e293c44a882b19930fbc87f4a4f9746334c83e80f09483191c0d44631812e1bac387875b0c4f20ac6bc40d38c8e189c61580d30ad2159c318919f0bf227b42fb42b788b60ada4f6c6db0a7e14f40078785101a039a468c7e508e2332444847f5965e2ebc6ac8a8b127224dc58187cf06c622445cd8f0f19960e044b2841d118518be401894281a7191c317918701a518be050906881a730ac46886471ade1cdc06980ad0b4e1b4405685a30eaa18bc092475587f206aa317c53d0a7e02b41fc8493069210a412f40d39856191c6b787430dbe1b543a287370e3a189c468862f274a03a48cf8125024602542d185a70a3e14f4368887709d2025c01f883b149e034c61c829b13da087c51d8a39199e3c3c65e8b5d13161d5437886f725523e7476b84350ef61fd474549ed848613a40dc826318fa1d545208b6511ce112a069ca4f10ee00fc41d809703b6078403482eb0f861e143f889ed1b8248a413480d303721f6c3e78dbe9b8330ec5ad875893db07840ef84e90512090c12283b118fa27b45508aa50fb61f3c667918900fe427a527c87709d2025c01f883b08d611947a481db03c2082403482eb0f861e143f88a4f245209a406982450fb61f3c6e04a4f949e30ec6778cbd16b60eac4c58755094a4b4a7a4c4e9007e3d2461c829a9e9311942358243048a39f49a7807f036a2794899462f8c8e1a7c2d38095233e4d52313cc2b0c5e189c32386390ad2467c2fc462f8daa18ba749c2ef189518be3138647275d189e32391870142047c29f85a30c5e189ca4f4ca3935e347470541bfa55246640df4c8583ba328a520c75516b62d9461d8e8104de47a45204c3f820642ca542c2bd0206557c8f44a7d8dde2592530cb2f2365294e5978bbc9483090c73e8e7b036e087a4f6d34f06622a145208cd3213e087c3aa807f0de239ea2dacaa30755034e04b803f137625bc7ce88ad086a44f452986b10d4a2cbc6ac8c57161a0bc42da80d318fa341403f82bd066627b45424a5389d2025c01f8a61149e294c52a8c3b19de32f45408ce116b6262c4488755187e1bc41758e931dad29862748097007e1fb453e8ed714c22e644484a7d8fda025c01f81db03c201a46ac82eb161a16d40698e7b255a01fc7a44a618fda13a476b8a3916b21d545308bf91b9a0a6c131821d043e01fc2358e7c94c313a476b8a7d131626346428bd71282129c134829b036a29845518c3f18e63ad276bcd4d197a0a6c4c5898d048a25045eb8c85957e238c5b44c3f87560ec41a680c906f225041998bd700fe2752468d2f91a2a30ac97c93f10156191c074919f022a049409185691ed2456c6b787450dbe1d0c61f85a31dae14f443b94bf012e20ec3f288d110360d44642889091a3025c5b693d50a3623429eac6f710564f52a5fc3f916d952962fb86250b414be69f8864718561b5436d863b1ade15a48cf85f70a7e14f4007887725f2039a9f8c0ab0c8e461c29f85a3230e14fc08f86470c4e17da9f5cc5713b62cbc5dd93eaa7ab13a4394884b29aa1d529d2c64726ab30ac8a98d14a5f317dc29e8097293e35bc439880d0f82220a939cc8725aa116c19f524b87be05ac0d351d392ce26628dbd073233d46363e68c56a09f0f9462781a69f430fbc0d54f8d87de06c268cc2f105da23aa515c895112e548440b87cf0ef903c60cc851b01e1262694986730d5a1d42105c14f05de2a720fccd79147903c60cc83ff07e6082c415882d03f203c432e898883f306641ff820b07e620ac26740f1945606641ff80f10e520fe41f4820b07e620ac41681f9109613a440d84951f1a225c8c28d1917321bac37881db1b0232f411e898d034a0684055809108924fc46104f8d8fce196405588ff0afd34663948897230a2e945cc86f11b9a32f414d898d1316091434793d4945706641ff80f107f20fa410583f3105620b40fc880b015615fc32c84cf11ff3cec64d81d89017) (ReplayFast.packedGroup 6 0x22544b087cf12f2250c4ed8bd8ab63205c8f98894805b03c401654b38f9e211444b4f818e721dca1c8c82901a500b601686c9047a08fc0fb83911f021e043c18885125e08d421988d313713e0601686c9047e08f40fa904729663e0469495b09f03002c01b83f31f010e4601686c9072226b43a0876f0ee61bac38587090cce198c4148c9d275f2e6c6658965115a3c22016c4cb275e34a40168f5f03ea003c08995b187e6069a269c829111d00b6016842b047d00b69d78d2909960e4434f86cb0856321c0fa800f022652cc0d383f7005a134a621cc4304d54ebe1f993aeab5f1d2428290fd2b5b141420895ab895e0aca9d7c11d2b5652cc2658391034e05a442693af206237fc37b89af03ee1c9411e869f0d961d446629096aa971d1caa555ab87ee56a64df9030ab4f074c64340c184e609b4060824c805b1f9c37b875b19822d7c4148ce1005a568e4269096aa171bcc4148cc09a1323544974a4f8cce34aa1c8cc4f07de0e4468444978dea20a45274391892e0e42527ca4f1131533e4568e3a9a13342462783ef034e03c46944d09892e313c1f78d08a79f07dc6ff53af83324492962c27304de033c63e4e5f904a397a562c5210d6a06e45624d119076212468883d29193232465689bb125611647ce48c991924b1231fcd6b0c7e4b167b393af1f2d18fe96289bb1ad6034c416863f076a52b442588951746334c9e782350d3e52fe45f875aa79f0974601463f918e26ec6b580d3105a4ebc0b588771ffa453437a810922f62d6c62f85e10b5618fc31d87c900ce15b432653af81a620b442588951746334c45f917aa58b231c6b58f9d11aa034c416845f08ba45348da8169056946d639490a6a29b05ac43b83e907ad429e42592c526d135ae3a18d6b1192231c68e89449ad71d0c94a8d6a8b6b138c17685b5090d35ae4d1892b1806251c4c9c4f3197d251643989a3133e25144c94a618a4614845304c6b9fba31ac6534d51929232fa5c6d0a70bb523360a788cd05de46d255ac073029e077417789f090172a1495485388c8f06dc139444b89c611940ef844a890f138c23281df05da2ad2069c64701a6121c8a68b8d005a047c8c38d512b3235ac40580f10e3a1d645af89ef0116025c3f3950a901735ac38e80d3171a3544acc802d0246453404b8125233e00fc08f9187022a1f9c3238afb23061d6440d882716ca2d74740880b0e853c5e04584711ce652d419a480b8fce5664287880b10860fa44ed877d16da2eb44f1808b150611c496988c5280d35ae0168647090e047c8c393ae9aa300b408f9187090e191c9e74c2190560ed2016c0d3012e2e348a687e7090e191ca5f8009005a05a46a88d6b0d7606b40d483e9012e3c5c38e863d0a92162457f8b5d0eb61bac6104f17a516460c2a4884b1e2d35ae04e8d6a89571bbc597402da97e00240698097171a45343239599005a12ac405816b07d2533c0d5559b919244a2aafc3150f8e267a255c0d3297e0024243864713521d0c61589470c6a311c3e2856c805b034c5c695992abe00b45d18cd3095532e60e7809d01e2340c3668cb8ab331ae435d80f0aabf00b45d18cd30eb62e32016c09701a645343f3802d2a6f20ac44c402d8c8e0fcc01681ac9e53208c794550b8b1215247b454cf8e1e3082a5fd187090e191c9d7864718564ddaa23c6bb01164a2e9458758a837147c72153f1803e0e22969c6b5037208925c6c64725a648ea016c16b02be461c32383f3036245540168b8ca34329bc5d849a78e7a269a8a6c64707f24fc48a690412342467a9f8c6470246410260ccbbb1832306c3418d58a7ab115422e899ea77320ac1df53ab909648a29d2c78327354e8e35d87e325163a628a6c647024a0fbc8a6535582d60f940d752f983ba088a4d3c9a70e261dc2969c647090e047c8c3901ca55b1afc917518d85d60d128acc7d92319143e415850ea26745ac3788d59165e45b444b8899104e46ca2f7c7e3255916de497823511a626ea2a2c493068d121e06980970b6e1f9c32385450daa121c8c3811f2081151606980970b6e1f9c2a2919f0246024c899448781a6025c2db87e7090e1f0432386371ade33b42f781a89f4304947d045b78b6e1c242a284870f8216dc32391588b6f16dc24387c10f86191c9698169221e4be48cf81a1288d4be62db864725a605a424387c11ad632d43a28636a5a7025c41d84870b6e034c43c872901e24ab635c9182a0830fe48a6462b87e641022dbc48710f220ec06980970b6e18ac35d92ad24531ca48c1462b82461c542a2c4870efe034c3238e430bf218ac0d4802f0a8945668ad811f230d16de9149159090e21e443e883b01a6191c95690e70b6e25449d545b7812e20ac4488b9b17322e747878cbd133a48842db50e7938e439a2dbd2d3012e20ac66584e90d7e22dc5008d59165e2c347b985b7273e48ba969c24509514ab68ac84870f82191c0b4915aa4b31c4c4a88770a45304943239229231142b600f90aca467014402583b0a45318ac8c381250c8e0fcc0d8802f0bed46261f981aca2b3025c41d80d30d76121c43c91830f821c74323872902d245628a9c2f1066122a61d883af05e222a2899c64707f206c48cf91a1024943fe18189e30ef93e1e19a833705e2106c0109536924f249c3994ed78dee35d26e0c71d1add160602a805b1add)))) (q (q (ReplayFast.packedGroup 6 0x20cc26781b7086a28646598f0f16be091c4b4d2830ea520ce34f86bd08fa38ea123c241099e3e7427b84cd01fa0d3426f82471fba0dfc4198821057225a423e915307f6414475a82b3142e04d467783a8a2a7091c26f834d036e03f48a990511d6a285c6778ec90756485c42b82e50c96564c62b51538682117449549698d7a31d4172806b07f611e41a4494d8daa1c3c2678f9d038a1c2c21a84cd01fa1bac4b4883b22a6134443781bb028e48040c88a19142e32cc61d8cef16be09bc13987ed129a06dc5978ab1069a127c1d7515381fa0ed44169279112a2e6c61d8f0f04de09cc1c48fdd0836339a843c3fb1dd927fe1da882d109633ca0e2c70b22a6133426780fd13fe07a47ce843512da1bac590917f194e09bc139942d2576286450d8cb31e1e2a045af917b0eb619ec59781c503822ac20e2c0fd038a01bc9ab8f8f210e20b43f29128a57706440ca813d00f607164f08e7d038a19ca8bfd153099a133c07e89ff03d21bac52a8c3b19662d6c7d58ecb032206548bd813d026e01ec43f8d0512d245fc38e9550a2a7133426780fd13fe07a47ce84350dd619c4385870f164220b46ae8a5519662c5c54b8191186217841c288051fad357607e8ca704e6357450c8f0f07123e3c15e93569abb50b407e8273194e3f140c88c31011201bc9ab92bb269e3e3c5769005153214e458c87770ef2508c2f049ff9f3a10d426784cd01fa1bac6ae870b13fe1a943918ca704e61d4c0db8b651bba38fc8634d5d9f3a10d426784cd01fa1bac4c9870b13ff30ec5ad8a551966133c26680fd22f63b7c82890ce9327329c97182728ab31cdc276c6490ed5120e10f8225008607ca1bbc37706f21792220cb2f14162ef415d915311d907be4638e3a8377025c26888610f0e219c437889f10760ffc1fa8b2109fe0fec080848318763c3c62f8ccb1326285c50d8cb319de333c5408b5f03de06ec45f84cf1f3a145c0fb826f04e609040d98e771c2a1c745ca421b85e21f4c19a41bb89a221bc04b8b2110c220ec45f808518be3c3c0a381010f0e253456b81bb069a35741d6849f05de0bc41bf877d057a27842d789fe837702143c381bb07620eb42ac846b088106ee17782f105da417c62b877d08d628d456e81f309da086c0dd8fa895af20842d685e08ab30ec41d6844108ca2b5a220c08502020cbc19a94d306f2231ca2e87d308823a2a0f7ccef028e040441a86f31fba381c2f285e10b5a16bc82f83b103de02142ac894d18e22f7433989431c4f1a0c4b14c71945a363c7ef84650882086a4a6c71f0d4a1d4a2acc26f0fda339c12684650882291c11186a5157d07be3798101106a17842d785e5129a09cc137868500464f0c6838ce700de15640f789f0929b147c37984ff129a1484a2586731a0610d46c7494d929a3f6c11693369327025c0808ef4929b168c494d3230add120e04b810114323bd212bc54f00ee27c2119c9291256120c1198257129a0a1436a899287ef389c3968b2e84330ffc0788f972961009e10c802707ee293a013c2190826009a56ac3f70cca4132013c3f7004e2b5210cc21908260fd456acf9717010866aec84cb036e025c07f901b02860864638818d143230ec56a84cc8433406c0a18218abb30fd4016901b206202ec5908db4abaf1d6c0c986ad2b134fdc6ac52eb8c9e22928c5cbf51b193c5e975911a96631fa478b48898dfe462a099c6b9166104be097800b0265221e4448783110d2a9e3f28aa6aac3052cac455118ae654421ddc3bb082144ee3bd913a93db27b431d52f3a5e6132aaa0c6412a81508e0a29422859b0b3426546318c621c229b7c64126dd538ea7184cea7bb1cac9ee540b81fa5582935d40b11ed0ef643f83bca44726e49114bd580aa2f52404c3f124d5187e30f8808974319045d042c581060b128a5d14b0da53cf63cb8f3c9de3124c77854f1881653c29c5c65527154bc69788f66a7f719549fd513f8fae44fa824d04911ed56fe42695be958b1bec56253058fc64c12a9cc145279920de4258836a0f7040483d4953935a254aa65c7292a710b463f282d08aeb212c2ba54598e56532aa1dc4e52875505e3899458a2331ae4a0b444d889a446274dc7e51d353dbe3928f6e9e17051c78553938caa4e4a896c6432259575638489c49f671c9c7d94ecb84ca3b2aad4c3f52b51269e32189a68ec726a43b1501d8c864072146ca7705192b3e5908acea83f2c84a0f49739c3225caa73c64d29cd15063268540aba7197492d52078da6481a95cc6511fd909f613e92b89b6b1b4c6da51a990fe46a294fc3eb253d456e321915aa1cf190c87351ef87ca47ba8a8c64d22a1497e32c925e9ad32c846b443c5937e0f128b8c03722e156ee9d0877c8fc3148c3f0858a833320ec426836707a900b60cc802d2b76067465a80f104b657466ff851303ee3a120ccc02d2b7606940cc55cf9132225c414884d01a506660cc9030ab9b07dc1278e84ab9710a41c94d1190963442ae4c1f71f4d571e15a83d5079e07dc7a155c59736533e66594cf12c9570e4d691ccab7f20ec42495beab831c743b78731135956fe28183d4ab7b56046b74933934624caaddc3f30332060aadccd291d0900b624a802cab6f20a464e55b587be2d8474ece9d035d562607985af0c2a56242ee5169903245a29dfcc9b277d56cead895211132) (ReplayFast.packedGroup 6 0x18b404b869f297a1b2ca698ef51432287c61d8f0f19962e8c56f84bca9a70ed41f1882b0dee143c3ad9131143a2d6aa5ec4b901fa3354316809704ba13c4a5e8ef503220ed409a9081056552f651384bc99ab12e4316809704ba13c4a5894bd0922335425e80fd0dee2dfc03594d317362e8c61d8cd304e61d6c0d9869f047d534e41580fd112a212c3a482b3026a064450c8a2718763c3c6658ade99ab13c41da817907c620ac159871d095a391c8888cd516bd52f6278825d266612e4278825d0c5a52c407e8097026a05e40c884011432287c61d8f0f19962e8ca5e90d5144e2b7aa5ec4b90c5a025c4258895105612f2a58d2910e8a39da316c40f0c5a340aa4cc7d3245d512e9fb8ddca50720ac703949912c942fe62f8ccb0bca256c45785388c5b12f425c862d02020974278840d217e085c38e82b3026a06449418a1910760ee46658ca3264f24d46174217905a1bd43ab821716b62d7c61d8f0f1996338413983890836379a85fc4b90c5a040412e84f1264e289c0c8813505661c748408ef50e92212c0fc508189220f8c80a89cb095a263c8884a2799662d7caae462d8dea12e4080825d09e2126c8408011097a20ac316849107f6147425689bf136642fca1187250eae085c5ad8c3b18be332c139826f0bc22594067824d1166291c51381caa84705e44389110a17f1bd40808ee703223bd409a9332a10312f425c812f0dea040412e84f1105618b424883fb0a3a12b44d990bf026a420432d50bf85663a1438e81f50eae003c5ad80e71e97317c85f4ee79056286450d8cb318763c3c665899d16be09cc1c283891dce4ecc5008c33059200846c5462d897220ac37a810104ba13c424d9327092a26fc28e83eb24f218b450c8c3b1e1e317c139826f1c0e0e242f282bd0d0a072c64fcc9f049918b60ca81911dea022409a864b1e960acc31688a0938320ac50c8cb318763c3c6658b5f04e60e244b28c33057a1a8c4e0532790561bd4080930f1c0e0e2415e8c63143232cc61d8b5f04e6362c6194c63820220ac1c482bf057a0e1437a8195032201bc044813501920acc4f0871d15da4c9c10b853918c54c3e37a8a99152e287c52b8cd317ce30c41398c3312ca107c6c552e38b5e312a435c6f317322e8c6c08cd30c2e1d445a385af10d5296e07f882914b54aee6ef8ea9212d2f4e3208bd2a50703fc41492539d7e0642501c6f71c8e46146cc8b6516be1f3c3ed806f00f60c9471f89f719c206441d6889501d6280a0fcc82903f120d641d884b1c1520ae41a882b012d485e05a80550569480620083b4a2ff01540bf4e41929a23dc8bf822d299131962f287e91e6631ec6328334929b45fc4a6866111ee08ac0fa861d0a3a14041f5817f299925360358e410da6271c3b082b31cee04d44a69135238d3906720917f8e7639da720c1f7045608b44a6851d1bfe10047208dd302da5332720c66d0e1251aa706ce0d06c5187647b861c929b01ac0fb8dff1f3a20ac720894d109a051c9294e418ec2452c1598e411749454e248823d190e1a7c39d86c90ed2253464a8e77056a10ac12d92b0992b051c42687e309b613fc7cb8d7308262a745d28b9d1c7e27dc4ce818f075e14d403e80711e593116129873b252239dc7638f9689670114248823d03ea07dc39f8c4522a61c3464a825309664c2a8a9c491047a4f3c321864f105a1cfc11f81b303ee454c7ce876f0dfe41245cd8c3b1e1e317c13883850bc2128c60991dea2a7124411e93cf0c86193c416823f03661bac3858767129a1b646098b9b112a37a641d884b09fe37a2609cc3b1e1e317c138881f244217846098c0c988b1cfc0228491047e06cc11e93cf1c7a44843b9876d2a0620ac36989c70dd61c2482487e31cda2e6c5ce8c3b1e1e317c665899d04e231142f285e121ca280416480cf004a3b962dd82d314d22c2a022c491047a07d40fb823f008a1cfc324950322e24ef41a283490ace0c5c1f14045808a4e4c248823d03ee01147ce823f03664f3c39d876f11ee1b4c42491e7173630ec62f8ccb1a0627fe41a86ff185e09c477285e0808b124411e93cf0e161c2441a89ff0ece19844a6884d028e22545cd8ba5008a3c3c71f8c45002e063a022c9ff0ece25340a38661109a124411e93cf047e1b6c39d87090e1620d438686eb036607d45cd8ba518763c3c62f8e3f13ee09c462292210bca063c606879b011e291c0228a6907620b4c26d84130566076487ec00b02fd27fe248823f0e7608f49e787090e1620d438686eb036638f43b989c722962e6c61d8f0f18be332c1388c45070a17942f08a011bf6033c251802529e525aea5e824c929b13ec1f184910a3920ce3f291ec874b1af43ad8b5f19c22d9454387e5010a11c49878897074a0cd215bc4f703ee1b6c73b42478dd613342678f9d01fa10d40e2870b0e1e253412383b5105a27fc42592790e4222545cd8c3b1e1e3f74ac14247929a1b542678f9d038a1c2c27b84cd01fa25b44b586eb048e0fac900883321fa28646598c3b16be09bc3a982410e4a4a7c0bc82b6a1fb0fac07e819520a201acab342478daa133c7ce81c509ee133407e896b048e295465981911dea04d487e8cb781fa454a123c94d0daa1c3c2678f9d038a1c2c26680fd12da25ac375826f04e6090465b942f0fda091c77a9153a0a23b6484342479f3a)) (q (ReplayFast.packedGroup 6 0x319627882190e7639dc11786c9105612ec24d86ff02120f0428e88fd07f2241c1ff43c18eca452c3748f4b17350dde10c83770e760f04545c7090ecf19743b643c186ee056c65a816902ce103c7ce8dff026a12ec10c84f11cee0f044b9823f03662a2c28d921b0ece0424415914b173630ec62f8ccb13fd2a2e3b9819f0a390f062078dff097604247ce86ff09620864278849b0922125428c88fd0ee6241c3334377881e3e746ff882b096204d425d821909e2126c20680fd0e764fbc73b83770ede1dcc375870907824bac72088690cc202240c78a19143630ec7878c5f150226741c285e50bc214840688a8b047e118c24a8c6511f90f0610c873b06ee1dcc278876f0e121bac9f7840f1bfe12ec07e8f9d105604d424d840d194614741e08a1918763c3c62f83850bc22a2c11f894d02f2196c20080a29517201406881b303b209c4005824d14922a2c586836302fe16ea1e0c4f1026a103c7ce8dff1946147410c87730ede1bac25d80fd105612c424d840d031e01ac6be8649008a01bc8ff8d9713aa3144523824d047e10041e081b31c1609c452a8ce11cad328e65184949b2f20ac2d785e11636317c54d8b9b07120cac44c4d7d8cda08121bbc4f104321cec73b81db081e37fc25d80fd1f3a20ac09a840d11ee146c28c86d3138e0ee48f38b9b174a2e6461d8f0f18be332c71f8385071228040c782b9002e01ac11f81b31b2e1bfc66a837704e217846fd80450a72033c0378d7c9b2f01aca60865501120d226c3c5ab0be93406280917e99ab1bfc07f88290bc217940c785250a4201c4102945925c5328e24884bb14a31f9452d49079052213444a8b9b17323c3c6658d81197a2a9c0df89650e56335210cc40f0432340a46ec82b012e04241c2834b13661bd4392875116b62d7c5ac8c5f199636ac65e85e50a3e340233cc2bb06fd18b63928750846f213437b83f907e6479c4158b9b174a2e8c61d8f0f199627dc669922112c2280433c87510e4a1c7c7498b2f075a2f6c115c3511285086631684f10936103c2578dff1f3a12b410c822b046e07d446e816707d244441e782b31e86420246ec22b081e3e7410c8dff095e18b4278849b05f20acc3a284f1095e126c316840f1bfe3e7410c822b05f20acc38e86f7105621348f38b9b174630ec7878ccb19a61d4433c810307120ae415e849107f2365a17cc6f7105604d46948169002221348f38b9b174a2e8c61d8f0f199627dc6699221140225944b086790ea2324c38f8ea1165e19cc5ed89e112860be494e467990561bdc4b288b314021a8c55f8d8b148e030211bc6f7105656e473b8e8500221c7409a816702d221348f38b9b17322e8c61d8f0f1996360465e8cd3244228044b28961269a185c30c8b470ea222cc4008d870792335433c422b895e18b4278822b1d0a08dc0b3422b8c5a13c425783ff1946147411589010922086425684b1081e3e746ff81f511ba059ca2949018ca6241a46ec3ff0a3a08bc0fa822b0dee23745ad8bc312021ae49bd875111aa1c741d38cbe920319940d78caf1a5200d485c8a5091bb025c38d810907fe1bdc4158f0f18be332c40f85e114024d342d586e90e8e1c741548e2b035e199435c890126f508de278862d095e0ffc651851d045612442078dff012e04247ce82190dee20ac24d95b91cee3a1438e8169270e08dc0188caf0cca1ae43f48751162a2d6c5ae807718be26746f6902111ba4dea9c3c71d0922118c37b882b0d3e1d445e28b5b16be2d647878ccb1b5632f44b28cd50e8d08ae04e822b2b71328e2078f9d012e37fc084862d04321bdc41584ad095e13c424d8519136639bc649875116b62d7c5ac8f0f18be332c6d58cbd0bca147c651934d10562594680c8ad1366025c08483ff10560e2415c8cd502ce44443d28d0099ab042441583851402216c90184e507363a845e084278aae186210cc62d081a109c4df8218884f12bc31684f1084e328e3a294ac884f103c7ce86f71bfe20ac25884af0c5a13c424d840d297a109c34f86cb0fce22645cd8b9d17463c3c6658aff19a625848ca87510e3a324c1598ca3135e059c6948cbf2442004447789d5072a2f5c66a44278c5a12542078f9d0dee37fc4158427135e524c42695c5112922ee1c48f8f04e20af4683467992862f5c5ec8bdb157e2c34525868d049a184413881090b71109e24a840d297a103c7ce86f71bfe20ac25684af0c5a13c424d8c93109222545cd8ba517322e8c7878ccb13ee3604669896512c243943a888ad11760acc74281f50dba109c9c3851b1c75109e33c80ab196a1a840738b2f01d2109c8cf5387a70e08fa45dc679109220ac09a81671a52185c30c8e052442004434693d32b1e22ec1e454bd881e3e7424a86f71bfe20ac257862d09e210341fc8c4f0a3a26bc6498849112a2e8c66987510d3e08f411f9387056634a401b8348a70f0aa4aa681a699ab1fc44a1462d8936103c25c862d012e3354a5e84bb01fa3e7441586f716fe01ac0449387092a1b2c11f81b304e6295461d8a5719c22d6c5f495b31c8d4e1e41587e5144e2264287937f17461a8c6699386a9e71c944249594a97b103c681849119aa18b404b84b9081a12f45bf94f300d606cca5e823ea9e703f441586f704e629546598a9719c23bd40c88385112a0f8c09a834b2b7d52f625c80fd19aa) (q (ReplayFast.packedGroup 6 0x40fc3e88b7c8bdf00ac04b86f307fe0e9c41d885b1d050e9e084802b0432370c2f7851d09b63e5c215842d082629141d3889502ae2e6c5d1823f18be334c34f85e50ea21c9439093c318250e9e01582191b8639bc102871d074e1c940558cb501222372522c02b0212218c10c8dc30afe18b444a8d891c823c3c62f83892442179473080250a422912720cb5b17e21b02522c1091876332c4b288c3174e2ebc5228de3049a072c138462d82122e6c5cc8ba31e1e317c6658cbd19a6207c91085e10bca39844b286c10a4216ec4618b63161517be084802b043217bc0fb8411082618b44df889517362e647878c5f199636041c4881f244217842f289650f36009434188c3174e2ebc58389cd139e2bac2dd8153262214e2316c2190bde07dc208841303ea00ac4e5862d0e3a0e9c39280ab196a23760b48653195e036cade8eda8c5b08646e1802b139639bc08488630ea22d6c5ac8f0f18be332c65e83890bca28049a689651c5a009446e84e526ae304a2f7c02b0432370c28984d90856321c04e8cb504b656e2145ca45181908163a88b5b16f25352015c2191b86081401589b5137626a41da884b051617bc266882d112a2e8c6698157248a321c11e862d0d3e3e5c28a82a71d8e074c0d386f50262035c3a8871d055d35ee0658e0099ab20044a0462d840a00ac4da89bb13520ed414585ef099a055c425882d112a2e8c66982191b8608f466a869f1af622fc316816899ab321c11e869f1b2e1bd466a8751056a1c940b44d97839e094cadc4d7d849e56e26bdc205005626d44dd89a9076a0a2c2f784cd02ae08646e181a71f3a07dc13f4157909620b444a8b9d15fe2e944fb8a8700d602ac65a8c4f061a4ff487486b9017a162c2c487e10a4a14840ab84df1562363c62885530ce5055e9198fa913aa285472681568bdf00ac4d482050516034c39289b5076a212c4dd85ef005626a4102828b01a61c944da83b5109626ec10c8dc30156497c32c83f90fca460c34f823d03ea467c9df428ba48a0a2a680c725028e3bd4a188a1698873bd466891ea868b03dc9fb428b8056144c145430d8fca1f8c057428b899e0c3415a8e7701ba090409a802b135226ec10282191b860a2c39286e50db6196c7d2869f0d9a374c64381b3006200e46be86f501fe310a186c6e10e3a3a1409a828b099d097e12f8344851700ac4da83b51352212c4dd82050432370c145951703210a2e6598a1f16be2e8c3ac88970d3e1ae43f2828a8057081410c8dc3228a00ac68084cf1f3a132426681f701fa3e9c34f830d0dea35ec38e86e10ea63a145b281351df935ee1028d01099e0c3437a91450056133407e8f9d03ee4dc473b8135048253ec0c8430d840a08646e18d010992133c7ce81f71f4e0c3436691450056091c2668097076a4804057827f190e0764004800b0a7e35ec9b88e7702fe1b946bec6410be935ee370874502fe3a12463ce15047a06cc03585c384e6403c0ca430d8432370c6808f9d03ee133426484cf228a00ac1028fa70d3e1b7caa585c3012e480418645c381fa1bd419d83fb1e9e065450c8cb318762d7c137875304824f0219dc3b5105a30f2186cd010432370c7ce81f70dbe13242678fa7228a00ac123896f118e2474880833b061a09fc6438f5f0f0a00e42e185fa8dbf1b9c36f8e769a0314448a24c3d8dea03fc47ac84b112a2e6c5d28ba318be38fc66985e5032a06443ad8757003219dc3909588832f1bd44168d7a8057065c10c8dc30a223e740fb84c9099e08144a387471f4e32fc9b888f511e234a40b08169033e066c2b786cd0056321a0cbc2191b8614447ce81f70992133c1ff83f3292608144258fa70d3e33549b882b71cee34a40b4819f032e066c12086e50e4a321c0d980390bea1bd40848751187a09c266ac71d0dc21b7436a8e852b72067c0cb819b190e00e42fa86f5105a24b66bc8750854f0a9cad38d288d831c946c6875111aa1a7c35c892c840b08144a89144840b2544102873b0d82067c2889370840b1cec1024ca38b92039c7c486e88ecf36e4116825b055d011636380af00891b063858770840b25443608def07c637c41fd82191b863e7426784c9048e14440fb95171f4e1dc49b88e770d921b1c09a80dd0dce1f8c6dc8de922a6447c102882d28ce063a360c9510432370c3608f9d099e132426684f703ee433473b825b24024cbc1f592b10ecd319600481d88ecf3854643932f1a021b1a360ced526e117a638493928abb1254278c9c70a3909764ce94071226246c04486c0845f20ac910823d047e06a40ed81f5036603a48cf943b1f1e1bfc67382708433086439d822f09e256aa117c25d045d0dde37586ff0ecd08be09a84bb043213c4207840d1bfe3e74258882b06ee1cec36486c727de39dc0ed822f045a08a463280fd1946147447e85e90aba0ee444a8b9b174a2e6462f8e3f19a9157625d86ff04321b2407e86c70d3e20ac206886907d6303c3f4818f2152286450d85251e1e332c57f943b070a3e3c2c48f2d1782157475245e9812e1c241dc86e90ee2225407085e90bce2e6c0078a1d0079328e1bb8c65081e37fc25d80fd09e2086439d8e77045a08bc7ce882b026a146c9358b9b174a3c3c71f8389031e0ae4607834898cb08641bb873b0962103c7ce8dff026a059c0b48c650e121974887851b0ee1) (ReplayFast.packedGroup 6 0x5a40d980370d3e3a6c008884d111e0d243a38b9b174a2e8c73b8c3b199627dc6698241140225844b2875104e21c7c0798ea11d26128425283b28123055c10c8dc30122081428e82a9030637fc3b481f704790aa6015819b02ae081472086ff0432370c28e86d301220e84414810909b210ac2148c87047e1cec0fa8769035e0e7409a81670546218c1e08907274a253a102c51b040908de673935704e108161f483f307f202440cd815707420814129870d16fa340a102c2191b861f9401588290dfe13642158c87047e1cec0ed86c7193a2e6c5ce8ccb12c224d46f48e8311f902461d0802b033620a403580ab189e0c34102822d046e02441f983e9193a2e6c5d28b9d19962a1c874851b0ee622947f58741109a17ba048c237040a07dc0ed83a1015602746948c4f012232d4015819b1052055c10c8dc3195e536428e80d901ae1bfc369904928a651b45cd8b99173a50ec66594591d4908de10281f703b60e84055809d1a520c346278091196a00ac0cd882902ae08646e181a50ca2147472088bb0da61d8437f8b99173a2124a2c82b313ce038ca1d95c6840b0274694815729ed066e0ab82050cba443c11b819b29ee0e84102865d221e0fe43f2802b01a60fa442683f3105622445d28a87046e01ac87493fd01562e6465e8b9b1996076c948822d0e12280454591e30e3a5164a0a8ab2846f0e84102865d221e0fe43f2802b01a60fa442683f3105622445d289f71736332c5cc81570432370c38491e3188a08dc50081a9026a380c70282fb03b607dc15484110eda104c3638ab128b22cba17dc65d035234a43848c870e7600e473b86e50be908160ab82191b86081494882fb1b2e321a17dc09d1afa32d2102c0d302ae00ac1d082191b861bdc11b8205013a02ac65a8091189e0c3469486b905f607dc45d8ba319a61d4438e825b056522eead183e928a654dc1b342fb8d723a1415a80e30e3a1d445af8ce12b460fa4a4991111396263a11bd19f03ea05841564205840a069c6948011026a497c1d087e30432370c6b0802b01a6573c5cd8b99173a3c3c6658d8115fe4c4495986b90dee20ac910896514023cf46ac91bd183e011c682420580561bdc069815707420fe41f983e90fca20ac426888f17362e945ce8ba318763c3c66589f715fe334c9108961269a280410281a9026a34a4008823709423ea2102c0d3033e196435c8751232a1c7438f82b31ab2090468281031175055e28881570432370c7cb82a7082613ec1d084ff1096136c0158bc1034e03a4666820510521bfc73786630ca21f8c4478b9b17322e7462f8cbd0bc2179472f85ad0a4238ac716926f130e1cac58193d305f62cea737c02b0432370c7cb8bc1054e069c66683a109b613fc27d8157040a1bfc414884b13960e9c818420581d2212c069865d024a497c39286b90dee20ac1024bc182ae3e5c20984fb074213fc42584db005601ac0558c4f061a425c5d28b9917462a1c65e8cd321d22f04069865d0e4a3634a0a88d91b1e26225e0c3a1061a313c03584fb09fe212c01580ab212e2e9454390e91736332c5ce8f97045e17bc263422f898a3e5a0abc2191b863e5c1538157178206ba0abce6f0432370c7cb82a7082613ec1d084ff1096136c01583f907e6479c5cc8ba3197a334c0ab80d30e4a36344c5941511b2236c6c793d325264ce20abc84b23ce2e744ce8b99197a2e6c6658f0f187620ac3f286f302ae06a483d8863199a280411781bf103e0e24716869f245e0af439287211e9a304a737c2191b863e5c15384fb074213fc425802b1cde06bc39d851507f20fcc3b887730fca20ac38687090db61b1c44882af17362e740ed8ccb1d0750ec2f74e6f89f60e8427f884b005601ac0558c4f061a425c5cd8ba5173a332c54390e9178214541f98ff10e1a1c242f7c82b0bdd2f061d0830d189e01ac27d84ff109600ac0559097174a2a1c8748b9b19962e7410c8dc31f2e0a9c887818329b220a42f7cbc10dfe3a9446b82f10aa22cea153c15b196a0a9a1d0c2191b860ffc2f784ff1f2e13ec1d08667195e313470c82a6989b23dc1ff8667195e54245b680d723220aac11687728bdf0ffc10c8dc30a3a23dc4d983a1189a17bc3324c4d82ce0ffc720821900565424657818316da024462784d901b2102ca2945ef8432370c1ff851d136623dc1d081671cde025c45f8e410056194c44d872507ae1d441758b5b16b2332c6fd82ad03b607dca2c8dff10563c8c42a88d70a9a1f4459c43a18056025c37982191b8639bc1ff83a110562b5462687250ea22d7c5ac8b5d1b5627bc65e899d0bde136c2728e411bfe07dc72687e9232a49d456d85250106162a726cc4f11bb0d248b88c868bdf00ac1d0882b189a1c9442d82191b8639bc04b86f30ea22d6465e941516b62b544178d8d11ae236ca5794ff1b1e39042098f96874308646e18e6f07fe025c01583a10bde390426d88dd02d2194ca6c48dd8de61c943a88b5b16b2332c65e88dc9c83340c13e825316fb07dc95095b891bb216c3798b7c874300ac04b86f30432370c7378ad5189a1c9442d875116b62d7c5ac8c5f199636ac4f78cbd074223745becd8d11b2236c75248dd997a139426589651d4a4abc08288b328b2398c0218ada874336ac42d87250de617842f28e610b5a1484292926f1c5a38ac72c81530742))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x27dc6d58cbd1c0e063c8ff8e0500de2b6a099c6b902650aa601680970056040441582a310c6060c47b92eb028e216c39d87730cc202240c78a19142e3c3c62f8cef1b02381c2f28e611c0a148472c8ab10e562cba151c183005a025c080802b0dd61bcc37f86f911ee3fac975876f0cc2051c42d871d0112063c7108e1f143216b47878b8524dd060e04b802b03061bcc37f873b11ee50fc288910c830700b404b8101005620ac01b8863030623dc11b88b3250508de36380970d3e04044158c0f0fd242a429085250e760a8c5828b1b0b1217842a485ab046e063c09a81470c9e35ba11bc7e91056025c50c8a1b150243a45589357165e152c11b88508307025c080882b10c61a7c0c18e3f1536381c738807b00de064415481390fbe0cac3e989e1287a0e0a154d05903222d749fb899d29023772153c7450c96092432d863b22de27e20c1c0970d3e2d9482c4133820220ac43187e9011242a42928133143229fc0c790e927fa512a099c101105602243f490a90a4a148c4318f0f18be381c2f0813305462d940c18750854738fc543818f21d2512a0c1c52101121fa43908f2718f62ac409f90e925ce063a099c10102720d3c2d8818f20be285c6598cef16be0ea41d689830ea100de04b802d005608646e195a9020200dc27f8f9709ee04cc36486f30206060a0cdcc5f19961784730895b100228c20c1c9bf07f60f1477587c3085a4062099c0371f2e26fc10c8dc31be900de04b802d2b5204044df802b0432370c28e83fb006e131c21686ff1c76040e34f86c90d96022484740378432370c4df851d07d60fec04b802d2b520404015882b082213640fb827d1e9e00dc45f81030d3e50fc38e87450ea2051c73f41039e9e385413b8e85026a063ca678a18806f1b24a35402d8432370c01b8133005a0ffc03bc9bf0a3900b601b802d0546060c015882b043201dc26c842b193a15fa03bc037054601dc10c8dc3020602ac0cd857e854701dc0c18037005a00ac10c8dc3189e08fc21584d8820701dc10c8dc3020608fc0cdc23d03ee10ac2084103806e00b403b802b030608646e1806b020637d426c41038fce2e945438b9b199600dc016819b0056060c41589c7135e1bdc872896502061ab43508abd139e2cbc5638ba71bae53f423b8439262a230a0cdc077026600dc016802b030620ac10c8dc302ce0fa4a49855d135e1bdc26c842b0852102c2bf8e15047e0a8c0fa8cb5189e02f4a2988990696038c5cd8ba319263c3c6658cd3070a0e044b0875102120afc35686a101a621243fa4077830600ac01b802d1056086434f86c90d961bdc03b89bf135e040c1f484d90852066c3a88b5f19c22264151c7e7189e44c20cdc02b0432060c01b802d0266370c34f86c900ee26fc4d7810307d21364205842902ce1b2c415871d0e4a0ad406981f5045a04241a494531a963272081c6f71056212c44a8b9b1746317c6658cd312ca1d44392872101a608dc084841f01234f0c2f24077806e060c01586c90dee1b2c34f8133005a20ac10c8dc30a3a524c1fc83ff09b210b43f384132b9e2e6c5d28b9d174630ec7878c5f199627dc57f8cd3244225843a889350e3a20d40cd8cbf1c1623bc03b80d3232a1c7c1ca87f101223f741a684a102060e049af83aa8123250c5eb8bdb13aa4d0c5258103049a09c203bc7e70dee20ac084871b012217944ff808300ee53e20cdc97d033504ce0c1802b006e00b441582191b86136c27f8f9709f6104c15186f7055204cc71d86cb0336025c1ff8575074d066e37b882b109622543168b991746034c65e8cd30d8104ce0c1802b05461bdc27f8037033607d410c8dc31f2e0a9c27d802d105626fc28a884b074e034c8cf87250266069a154c42d1f2d0a8e01b819b055608646e18f97054e13ec27f802d0056060c4158c4d138e1b24425889506ee4eba0cdcf970856066a11bc109182504ce27d84ff10b6060c01586f71f2e104c26d8037005a20ac03580ab189e08dc3f38e0f17362e945cc8ba319962a1c65e8cd31b1a1d4409982ed0e9508de0c1802b0dee13fc27d8037005a20ac04b83ff074d066e10c8dc31f2e0a9c20984fb09fe136c01b802d0056060c415857f190e385465a8c4f0d3e1b2437b825b055e1c743a2875110b62d6c5af8ccb19c22594ad188ad012e26fc5224183a84a39020abd5cd1a0502463798829021232748548b9b173a2e8c2908c5f15fe334c2f085890ea218043498b52806f024401b80ab0d720e84186819b2a1600aa01bc19b0056024437983a11052055c10c8dc3006e060c1fc83e90a361f94ae78b9b173a2e8c61d8f0f1996334c4b08965116222cc72089350de6042426c92211fba0e2421582bd190e08fc11b81db0d3e50ec3a8871d11f9060e01b8091074200ac0cd882902ae08646e18e41021213642158429190e060c0d7839d02ce056c151884d1d360be444791991fb9060e10c8dc3005600dc0ab8e4109b210ac11f869f190e07d4214840b033604241d080910a3a272c37988290306059c1a487e528a608166a58898830710a42098349021220a43f294ef17362e7461d8f0f199626749108fdd103e0e245008c2f057a08dc4a1846717ae24644708abe806f066c01580910de60e8441481570432370c1f98de51bfe27f426589cb086a07dc0d38d61190e08f409a815b1a52) (ReplayFast.packedGroup 6 0x2d7c4f78ce116ca38fc365813301121f9c08195210b12226444b8d9b01d603dc40b81578f662dba099c13303a207dc01b802b0d92015437b869f005a1d6c5af8ce116ca38fc5ad8ccb18761b2c10c8dc322c237c449083051096345cad8889722b2055c155c0eb263904ce01b802b0d92015437b869f005a1d6c5af8ce116b6332c7878c3b02661b2a0e8c03700561b2402a86f70d3e00b43ad8b5f19c22d6c6658f0f18761b2c6ff813381fa2dfc56f810300d6534a02ac0370056132c41580550d3e509409982ab03a21bcc94882531d0a3f2c1dc871d12590746a12929103a10aaea129291266d04cea12929102664cda153c025054d0aa633e827d91622592118d5111e3a1a5c571928d184904cea129291055a09f410c84c708220154a12929103a2132c01b802d0056370c099851d046252c40bc816f04ee10046dc8c868463094c41583b9112a2e646c0813503a21c9430b85ab0462097e70c827e846320ac1dc88951746334c34f87510dde2e646c081350c2e18645cd8cbd174a27dc7878285039e08c412f82a90d95097e21a82ab001e470c02f81730b9610043bf825e85570ee409a882b017a05b42008e0305562c2c71c8381075a0ae48c642ab9056102455f92ed058e0a9e07c838883a31cec7e5413384fa086426384112522509402a8037005a00ac6e189cb0d9624841298fcb238652c436e8f030cde4cf41424055a84a4a4410c8dc306ee01ac0168037099600ac4158e151f4a074420882a70e761d1402a800f2b9a04d40b680e1109a22545d28e3f031e040409980af055319bc99e4133899600b401b82191b8638540e884111f4a015400795cd026a0ddc153873b00d600ac415874502da213444a8ba51c7e063c07c81010e3a2e646c086190c2e32f454380bd080244343a389cb026623544c2893723ba0f2417787db262904ce265802d006e1004886802b0432370c099910680ab01541bb42a79ef638520e5d2170561015602a933e82670c4c3bf8f54806f04cc2658097005608646e1813307ea379447b86f3006e00b407f85131bfe07dc1538b5b039630ec03592f504e50a9e3798a3d20b241f438e869f0561072e09983f50432370c01680971bca23dc07f802b0de62d6c5b28c3b1c7e09bc0c68241026a57420abc273032a06cca4641338432370c099815700d6072c68182a703ee05b40b992de839700b40e5815700d6025c01582191b8604cc1f5901511ee1bcc4d984fb020220ac01b8ee709b24c3c0c8840b08560e1409a8c87069607d4a2941cb812e00ac10c8dc302660fac80a88f70de626cc27d802d020220ac01b82a909b2104c21582ab0d3e41645ad8c3b18be332c139826f0bca17845008c2f0046072c0678939193d0aae379823f1c2a36e405781db02da41f45ad8b591876317c665826f11120904a2c9332855304cc27d8d0303ee0ab40b68db90551055e04b802b0432370c09983eb202a23dc37989b3005a040401b81571a0607dc153813502f205b40b9818f0e4a003c6598fa516be2e52153c13309f6340c0fb933e82af3b9c0ca4133812e00b4080802b006e08646e1813309fe26cc28e83fb02ae1bcc15382ab098e27040ca42ab820220ac20884350556063c50c8f0f19963f74703881f13ae2582155c135028e56ba153c219026613fc01582ab0432370c09984ff136614741fd802d0112055c0dd809700561bcc0808037098e270477a82a682af08646e1813309fe26cc28e83fb005a0be4215815700d6303c11f42f9843213fc01582ab88221364a5b4157805a04cc4d982191b8613fc28e83fb012e040401b802b0826131c21581571432065211bc6e70565055e04b86ff0e8204044158f0f19963f746178237126a23f470a4133805a025c080802b006e08646e1813307f6055c47b861d008a21a488684db0826060c50c8ecd00d60652152c13f23b1060e08086ff1cda20ac7878c5f199648841c4881f0bca1784500802505a6299c5838aef139a273c2dd8857027e4f720abc02d012e0404015882b006e08646e186f302ae3b9c93c8191032a04fc03582a316b6416483e869f03050a8e61d8c5f199609cc2f28a0112ca107c32b4157812e00ac379813310560a8c34f82a50ea22d6c5af8ccb1b560aac0ab8db88557025c01586f305461a7c09982a50ea22d7c6d58b5b199620ac1548157898e002c04b802b0de600dc10c8f970822055c21a94e3026a196c7528857084d0aa61fd82191b864a447638c871f2e073c007827717aa3a12152c2191b861c7439282a52522321c13b9102854b08b416f8db8854704cc1fd910d005a025c015803702021bcc10c8dc306ee01ac6dc80a31dee3f1c32d851302ad074ea7293d88307025c080823f047a0ddc0fb812f1dce104477a81d31cd2192c32d836e82670aa41518183005a025c01580370432370c099871d147a3f345ad8b6500d63c3c71f823d06ee0aac1528c62826700ac0168097006e0a8c15481830432370c17c86a30d5e04cc080882b10c60e543ab87251e4e35641ce8a191436270478783771c0e374c55882df03b650ea1cec19118624fda1cac10116ca38fc0c88c312b110be6015802d012e00dc15182a90266060c17c864b20b22d6c5b28e3f18be37121bbc23f047a074417dc1f708210be6080814710b61c943a88b5b16ca2d7c5ac8f0f1c7e)) (q (ReplayFast.packedGroup 6 0x1bdc0168017045e06546598b5f0eae1a2c50f8ba32a4228646658b7f002a08646e1824d148e29345258abf0d5e28ac41d81d12366547a117c055005a00ac37b80150432370c035823f036608bc89b8190845f00b400b806f00f601ac00a82191b8608f40fb84111cd202f44f0823f0366015401586f7006e09cc52a8a5719c22fa4a9095b102ae36543be418380aa00b401586f7002a08646e1875b16b62d9461d8e3f03060654035822da0aa08fa0c1c02b006e00b400b80550dee1d6c5af8ce12a4203ac07b8183045a46cc628806f027e33e2116c02d00aa03f40c181d101ee03ac0158037002e1bdc3ad8b5f19c254845ad8ccb002a08646e18dff2b6207dc11e8da900d633e40a0815683a300dc42583b91bfe07dc0e8418380aa00b407b80eb01fe03f4074802b006e005c37b875b16be3384a908897112a1f9c3e788170efa27840378cf9028234546ff86d5056d04ce4259185112e3cfc3908ba5174603dc71f8cd32bad005e00b8045802a015410c8dc31bfe1314ae440398dd61bfc95a4017805a00dc01c801500aa00ac10c8dc3105603f4099823d047e076c0fb81b30822104c73480bd045a011425981831572051c5cd8ba517323c3c6658e3f0712207c7ee8a01031e0a9400b89e1139a2f743398a6728b20c12116c02d00aa03f4015882b006e1bdc1398a5519662a5c67081911ba20e120c1c015026600b402a80fd006e0114259873b138e1dbc3b9866d0e1104ce016805501fa00ac4158037007208646e1806b16fe04cc4e38183109622545cd8ba51e12332c71f88ad031e25940a386ff21cd060e02a8037005a00ac0358b7f0266271c00a82191b8637d417c4133805a02bc02a8037005601ac5bf80fd105600e400a830d11322e6c5d28b9d1e1e332c71f899d07120e1440f818f073604d40a3873f026613fc36982b5223e4c9c47e41338e7e20ac6658a010592060c321953c8073005402a8037005a00ac10c8dc309f60f8c28e8039105603f426c842b047e38540358db9015e076c5bf80bd02da41244e386d317362e945cc8b9d061a3c3c6658e3f15fe0e241c28a01031e0d2c099814104b651b2099c133142605648dd94590fe235646828025059649bc2c24133800e2af4353807c80730f8c27d82c6802b00dc0158133005a1a7c02a80150fca00e436386f7186633045b28b5f1052208c40b8e3f19c2225c41d839500f601bc11680eb032204d409d822e845b20ec4f08c510efa46ccabf88450e8e05e4615822c872b20ec67c8195026a03ac07b8157028208be6158745045b190431d4157800e27846288a130efa46cc4228158807300dc09980150fca00ac016869f00aa02240948039105603f49a041298dee30cc660909116ca2d7c411881701d603dc71f8ce113de366c44b81570b1100e600a802d011200dc09987e500561a7c02a8395026a0c4c384803906de10dc32d86431856425c09485f5173a147c57f91bc807300ac016803700aa04cc00a87e501120e5409a8313045a08646e184fb206605e40b68173001e2fbc6ff81f7190e00e411743958e760e5427d93cf05690e5600a802d011200dc09987e500561a7c02a836f072a20a407f86ff21520c4c2928899027e04e45cd89e118be332c58885e124da16ea1cad15b086e152484b89f30b110dbe426825f828e4aea116c015005a022401b81330fca00ac34f8055045a140412f836f0d9a1cec8c882b50db61b9426d84ff1096425c5cd8ba517322e7462f8e3f197a2bfc2c4858b0a92147c1ca915b028e063c07485fa872b212c07f86ff06263984292852127ee38b41bbc6931ab10dbe34f813522fe38648aa83131bb20f2a189c82901fe495212fc015005a140411682191b8613ec81981d1026a097c0bc9155045f005401680890266015401b86cd0e761b4c3b487651cee471c3728ba50bea38fc07f818e83a313ec81982b50dc2574200ac22f03a20f8c00a82c79bfe35147588db9056305b406ec367079d00560998037002a1f8c11782191b8607441f1802b0d3e015441584d911322e8c6698c330e763b341168db90ece037473b40158432074401b802b026600b434f80550d8e02bc37b8c33205a2d6c41580fd16fe289c26c8c3b199628040c8826f04e6104c02080c7002a341a0e8c22f026600b434f8055006e00ac0e886c7015e30cc5ad8b6516be30ec7878e3f19c20ac441580fd23ce0e141cf81908563015401586f7006e08646e18df1279e272c6438747036639dc120826c83a304cc3668133006e1f8c117802b005a1a7c02a82191b861cec0e88ab917362e945ce8f0f199638fc57f899d058e10446ff8413105603f47ee922107120e1440f82a500fa27544e682b117ae299c182d40505a50b1e20581f71cee0ad412d917f02fe319464341d180aa08646e181d1058e0fb49e788dc858f04cc01b87e3005600b434f8055105603f444c8b9b174a2e7461d8f0f199638fc57f899d07120e14910881f14020a9403e89d51a0a291c5148c0d1da209c437f911f0da60b24158407d80fa00942c542b198a23cb453688db05a61e64488422f806e00ac099802d0d3e015426d84ff1f2e13ec209884b045e20ac07e889517362e8c7878cd307120ae461986c7192a060c88f85150432370c1a481d18e7636e40b78766826700dc01586c900aa1bdc34f802d0eb6) (ReplayFast.packedGroup 6 0x2e8c016873d223e005c01580391052397c2f088930ffa49ea016c089002a05f41328195143e2e8c50d8aff14323c3c61d80450da600b4819882b07120e1495482bd03a101160be804500a905f63698015043205f4819801721160fac0a28ddf143e2e8ca9b84ce82fb05f401590d082fb022400a92fd143e2e8c10c817d045e00da0bec2190da607dc26740e382fa133c0be8219002a038c0a286d303ee377c50f8ba3045e54dc819422f9572383c36488290e2a4f1a0fbc089012e0a04080819514323c3c5c281f5020202240ca8a191e1e20ac7ee8e0714362bfc5408a1f07120e1415e881f24f2417c0fb42198fd21b2486841f7a6c2340c21a8aab1e5a0b34563854f232a216423b89090f7907d61f5908a82fb005407181450da60224132818d1432286c50f8c3b1e1e2bfc5d1802d206613f4022882b07120e1415e82bf0696074443783eb07aa166c0be41d190561f9c9a38893108a2bbc5b48ae315120744653942d06c5074637f86fd24de072e29d8584808b1b4c016903309fa00540a2808904ca063450f8ba314362bfc5408a19187643541f587e7268e011434f86c9258644148ca858927fa13543df854b260223e49e18b2f086a19f429494c2808b00b486a83eb0da61ce43b9876f0cda1c4a016c02d23c6011486a8037113e540201bc03721a901160168015028a0224132818d143e2e8c0228ab90d924f1a022c015028a0224132818d1432317c7878c3b142e025c14086ff170a20ac6538ad71c0e179493c827320be14942908d07012207ac12b402d802a05140448265031a286c57f8a1918be1bac016869f0d92398c3f487090e1646541b7902110560a02016c70b0dd600540a2808904ca063450f8ba31432317c61d81cb008a138c0168097050220ac2f285211ab9011600a8145011209940c68a1f1746285c6a68a1918be3c3c61d81d1053a09ac022872d092a2ae404841d1802a05140448265031a287c5d18a1b1502091412181d108c612543f48ab928860a020e8c015028a0224132818d143e2e8c50b8d4d1432317c7878c3b118e09cc0ed829f0e5a0244016cab90059024604b82811056381c04841cb8dd600540a2808904ca063450c8c3b09e613e46e182730366335a071c6d30112005439e911f002e4bf450f8ba300561dcc32795b700ab1b4c39e802b290d011614b826b03b64e62015c02b09f23e74369911f0112005400b92fd14362bfc364869f220a148454087e921d2287c5d18a19187656dc42882810dfe20ac6ae402b8112005400b92fd143e2e8c369911f0e7a0114adb864f09a200ac70540458e7a4354997803788021332016c6d3092a15748e684011bfd005e369911f01120054819887f0202065450f8ba3002e20b464e402b8db2478a00bc64f0519005610c8dc3005a00dc00a8017008a00ac27f86d30e821dbc3b9851d056e37fc200870900aa19b40bc8237191d015601584ff0432370c02286d30e82015400a876f056e37fc01b8411085638540fa823f002e00b428e840101fa10a421687731ba619242cc816d129a1e94071887b2abe0f62015c045006e00b400b801500aa00ac10c8dc303a2212c0e5806b011201ec037823d058e07dc00580bd082227846288413162228ac39d825b17362e9462f8ccb13ee0bec41480ff0dfe17842f2825f026a196c702822f09be2ac212fc51f0b56212c15984db045e19242dd863b0fe20c64441422f8dfe051c2d683b11e563ad20e5c03703a2212c0158045005a005c00a8055043208bc0e581f70822097c138882901fe22545d28e3f031e051c17c86490a261dca17cc0ff109620a444a8ba51c7e063c0a3813f0dfe2e6c62f85e101961794665852513c2439458885ba84e3136c42587090ede1db428a89c70c86471c0a38ba51c7e27dc0c783af01d203f41a595ca84bf08640e581f70822104c0228015006e00b411781d1109600ac00b805505f20acc1208305212e2e6c5d28c3b18be38fc13887090eda097c32142a58a9a2ce2138c7e7105203fc37f83130bca0a9409c85250a42341c1384305808a0054016822f05f20acc0e88305028e19242174305808a00dc01681d1109600ac182805485f3011401b802d03a2212c0158055026a0be4182c5e901fe44d471b42fb8caa530217cc135039607dc0e88017006e00b44258055212e2e9471f818f01fa37fa0e5c015005a08bc00b82191b863e9411e81cb002a08646e18e1508563e5a0e8c045002e005410c8dc309f6074417d806b1ba6026417c836702da0f7439d95c685f70b1c0b6825b29990be6015882b03a20be401b8045002e226444a87e51092271c6d742f9805a015407e8e711749074627d8037005601140168017002a015404487e703a237fc41580fd11322e6c5d28f0f1c7e0e140c7834b026a53dc0fa822f0566514c28d86db0edd08be022873a8307280c723813f16be27846708a2a808b00b402a818301fa01120e8c2191b86005402a840b2b91060e02a802d00561bdc01b8017002a08646e1822f16fe060c05e82c71ba61f9c84891e103a20b2e4d79238858f08f473482fa8307060c01b802b00aa1bdc0168017045e06546598b5f0eae1a2c50f8ba32a42286c5408a19199630ec139826f2b6219ec16386731ab22cbc20284a7145a276c5d7895f1da21f3c8758ca8858f060c01b802b00aa))) (q (q (ReplayFast.packedGroup 6 0x70641587e511322bec6608ba50e461bbc0c4ce3f0ce635648b1807b00de329432f89e0816b005c00a8b21004252ec3798cfb014702d400a4021802a005c5908021031226bca5d81c3014602d60f481011c21028e3658089002e005459081c1174a38fc051871d0e4e4bf405a41c3935e21b20e0c9af092a005c00a8b21193a1b2c99541898042005c00a8b210e52133c41486f3147a2d6c5b28b5f18be38fc67084cb02023f1483881e90bc251dc03d8fd6804300842674045ab363472010c495002a005c5908045004226bc7f484cb080220ac7e4823501461c7439380b5935e13f443f802f9f92267a010c01501763d6400a80170e522c840228711092a132c41580a3005e131c68180a5046a117c7a78fa5047a02d46e985c51c76008446940b590561f9c05a889915f64d0401f8ba30d4203b407c8cd313c22622051c69f0d961f9c57d402f8a36005405d8495099620ac00b8b21008a1c4468180a5005e0c3c22d8f4f1f4a08f4051800f016a17140c48193143e2e8c44a88491a29062609a81450ae100be0528d03081e005405d84cb1056005c3948b210e2200bc11f823d039e076c8af800f017a038c41d80a3112a01ec0378b9b174a27547878e3f1b9a291c0e08189053e0a64270824a83830e140c8817d86964b32071c3d701be0f42052c117047100be03580bb01460f4486d8e95102600bc2fd40a390561ca441d8895077e2e945d18e3f19a6064c8b1917b028a1bbc6158d590bf21a843204045802a005c59081e901d2131c02280bb0e520f8c2658f671056340c6a2802d00d6028c0578e95107622541df8ba50d5a1a8471f91631ab1011638884c7092a26bc68e8fc9046a340ca4e81cf045211841858233001e234c2e280218f3e17ea00bc015002e07a4132804501761b4c7088101098e34746818435099e20ac88f95d5086e03e40768e290042434434f86c90eba1f8c55c8b9b173a54a4665899d18a227845658b4f014a24d465f88d51232244420c8472814b25744b0867f0e05011600a801703d20994016806b002a005c0f482651eba254447b83e3004203a4265882b020241245d28b9d1c7e2bfc0c981451e2d00b61f190c48043005400b81e904ca1b1c6aa80bb21a1005e00b86c700421b4c016873d298900b601080170da64ffc3638015028a00b402280a514a219847c040a5802a0084369802d1d96287c5d18a171a9a28647878c3b008a09940a2801727fe07147ce84cd23c610d433087e5105a4aa49a388931f1e0e1442289db22fa12746ee40458042125400b86c7005a011411f95c3047a005410180091dd1011624a86d30d8e0054052893103b210cc784402d8042005c36390d08043005c00a80bb13ba00844a889c7005a05144248731238e2e6c5d28b991e1e38fc6c08cbd1d96064c0c8835f2a7201ec03780c5000e2bc4ab8893722ee4772016c0170e0a005405d801713ba00844e38951005a00544ee8829256d00b613287e501761b1c9a0889900d601ec0378b9b174a2e645ce8c3b1e1e332c71f8cbd032204dc652800718a22d24539802d2a920d742b48f8f261a0e2450093e51f9e06cc193825d0e5e236487b8272805b1bfc1514021802a005c05d89dd20660084132802d008a038c732817d11324d045cd8c3b18be3d420bec7e51b5d038e00a805590923afc765402d802a00841328017017627749c58b511a661f9494c4021802e008432a87152719008600a80170176277488e8849028a40cc022810124a5005e00a8017017600840168a7703e900b600a8017017602243f38055008a00b48198101268100b600a801700aa00b40a280211c5e132a02ac015005a04dc09e81450fce008400b80890996447c873895110564d0444c80f917362e945ce89cd18a2332c5438aff133a2b8c9fe805508ce2ac449c895d251a39aa02acf33066a0cdc9f18de1057e072a016c7e70042005c6ef8a1f174600b42658055012320ac267405591264124424911e805b00b400a8ddf002e02ec08080451c6640ca016c0151bbe287c5d187e7002e02ec044802d26820116414882d12a20f74893402d8042132c016911f12a220ac824402d8fce005c42491e08043005400b80bb011209940108951224e40cc1f581950fce285c50d8a1f1a9a36045408ba328d200b40228713223e532c1af95390a96153c9808b0f146a16e4001824322f255ca022c7e704ca0224015402d802a005c05d802112a2449c81983eb0fce09940448145223e00ae4169340804300541328017011200ac3f381952682478450c8a1b1052208c40b8843109230ec540899d21ce276c3be8c57007200b4139826f027a04dc12289e10042070419983370872377201cc6fd12b20b3c71586a7122100b63f3808904ca4d0440b882323c2210c4ed81951432332c61d827304de09141218039005a139c9ae40398e5e25e49a8402d8fce022413293411046205c8f0884315de299c3be8195142e32f46a6882b053e00b40e181c126c900b63f3808925b601344f0402b802a099400b80bb012e29dc37f9033109e17440a28731048a138485840178112005407180bd02fa09940228017012e0a0437f81951056286450b8c3b1e1e317c65382731c0e179404880230d0a341c0f59357027a154c2034017808a00540be826501c602f436980890fce065450c8a1f18be) (ReplayFast.packedGroup 6 0x18ec2b481d103961d0a0e8c64117de3e2a047ce471866548441488950e4646cc59786770bc9010e1a88841075d00de2b385a680434fcc89488f110f6474a00bc015002e2c84010826503d200dc04781d10fca010c7658191032a04d409e813700d601ec044810313c22e5c0ec86f5235e1c8c93186a323062bec5ac883b0fe645cc5d0854903ea469c86a885f0f62145c13f81db15a5076600a802104ca005c59081e9008606440ca807b0206329404481351d9607443f2808f006e07645af8ce11132225c3f981f7107640cc4d4957f18ae209432081f51ed107de00a801716420744010826503d21f940218191032a01ec65281d916be338444c8089026a3b2c01b91a710fe20b432085bc83b3498c9a9875a8087005400b8b21004209940f481d10fca023c01b8a19143632cc50f8c3b15022d7c5d192631132225c3f9804321aa07641ee813d026e51ec0fb8757051e09ba0fbc6f1235e35644f089db00f60af43da833280871f9450f8ba319662d7c13293d7238e45ec77086f50d3e1ae402181f58ad22fbc8b941d9802a005c590802104ca07a40e887e5143e2e8c44b883b113232cc5af808f006e13f486a89a907ba20b40ec87570eb641f438e87270d3e010c4cf856711f211ec22f88c683b30054010826503d2005c59081d1143e2e8c01b808f21aa0f74a3d87e5112e22643f98cb316be498c50d899d1502285c6a68a1918761bc48d78d59165e2b747ce89db175e2ef421a87b103b21d3c960800100de4ff46c58d8f03d7091413441d99b66246420c88c483a3023c01b8015002e2c84010826503d212544dd81d109fa13247ce88f123821a7c36587e70112251ca458cbf1332286c659871d0e8620eca8c887b15fe2d7c71093f30b1617343a941d1806e023c4dd9033092a005400b8b21004209940f481cb174a2e8c71f8cd31d9606548bd8ee100d6022437a869f047e190447f41cb8e520994a3d9477038a2da45778c5713b62a2457181cb026e040c03d82bd032a3eb450c8a1719663c3c6a68b5f22f61bd43788d590d421a4429989e504c60a6c1bf84e106c5072e0e2947b28ee2da454489db0e5209940c88a19142e32cc7878d4d16be45ec77086f11ab21a4414f829909c2139c12183630cf23772081c13d026e3142047c015002e008413281e90dee023c5ad8b65187638fc0ca806b03961254081822c8397005400b8b21004209940f4808f16be33845b28e3f032a01ec0c8813d026e2784515883b139a299c0448ecb150e2d6c66580370fca226441588292066272c4328b8a811f005c01086f7006e005413281e9164245ec7238c3309fa1c743938c110d3e072c81983dd135e1ae40478dc308f60d944f583d50b3604d40b8831514a2374c2b38c22811f005c00a8b21004230cc37b917b006e072c81989af0d720f7434f8e4718221c9c27e826503d237fc463845b011e0f447b28a51071e2f4a0e5c015002e2c840108c330d3e391c391871d0dee45ec13281e916fe502c03d806f092a34d45cd952a806f00540108265002e2c8405d8fab1432287c61d8f0f19962e8c0e581d10d3e00dc37b955b092a2b7c91c4037802a005c0108b2104ca02ec01b81e883a3005400b8021164209947d58cb316be02ec0f48c33006d073e05d8d1d09f22c841328fab19662d7c2648dff2816553a0e5c0bb04ca2c844d489af0dee556a0e2c7cf2af1070e3208636838323543b141898dd62ff466040b58d721f8c66040a58e4e213467940438c821f94a9d80431076515c2d340438c8243cc00781771ed1008600a80430176005c59080210996469c8bd8ee124c619d43398abf1ab22d2c05289cb0e0e040425b40a59642132c7ae84cf0fca02d44158899194a2e9471f8193014a064205ac82b0fca070444c86af174a356403d8e3f22c5028e55f8d248087422426580a31352005c00a8b21004220ac02187e50382226435786a303122e92021c04309fa028c4d4882b002a005c590802107c6340c6a2808f039e00b2047c1352a320f5a021c015002e2c8401081430086516c0c940438042005400b8b2103961f8c3eb80a3135202d40f481010e2203e407680e91056050c0e7808f007e010c0e2869f03861d641df8b6523663734abe8a4b03b1072e00a80171642008405189a9016a07a4080871101f203b4074882b0286073c44c8ba5174638fc66992fd180a498c6ac8d05007e01c40e2869f03862bea0e2c015047a080c22d851b265102d60a1882b0fca070444c86af0d462e943398e3f25fa064477d80a580de3eea051c4cf002e00545908021016a340c27c90a1099620ac05280a302021f942009341210a01ac3a1887f0389029605a8d03099620ac8508017002a2c8401080a50fca0704200916511321abc3518ba51ab219cc71f916326fe01ac320823d08be0ef2052c0b51a0613e40528711099620ac00b8015164200840f48f5d01da03e40a181cf047e08f413b81db22be117c98581d103961abc3518d59289219cc6828ba5149a55f46e681d989ba092c14c41d18e3a1c9c615899f1946188c2fc41cf80d60c34a9641cb877e2bec41d884d061a1d0c0e2c23d08be267a05ac017002a2c84010869f0d9a02d438884cb105607040f48f5d01d2070c1df883b109a30ac3a1864122ea163c2fa41c38e3a1c9c61586410bea163c29e887322e9)) (q (ReplayFast.packedGroup 6 0x4f4a0e9c8490fca223c5ce899d15fe2e6c66590e51d4a49bc3538f3302161622046c01707d2061400a8491189e02347ae90130a3a50046a9408d802e313c24881851056020c424801501e2272c3b486630cba00b411e87e302121bfc0ed888f17362e6462f8ccb28b2301c6f68ea50a9a235c17f8b388107061400a801701e2034c0418c4f011a074c9aa864d0ca21f8c4e586f304ba3d720e9c0170106313c1fc8491030a034c414801509d2212c44a8ba5174627dc66982b7208206bc09a9187076200cc481408d8106061400b80d310520054078862b0c9a194415b87e313962d7c8eb8ce11096223a041c185002a005c07887e5010618ac32882b713962d7c8198ce12b9d020e00a801701e21f940c280d3105222645cd8ba517322e745d18f0f18be332c4fb8cbd15fe334c15b826109d2212c45b820b011a0b1c37586f30df235645978af505f2074c454871d02921db463d8d050d3e020c69b42f98a4620c2163c4e90fca212c105882911322e6465e88b7174a27dc5cd8ccb18be259445788b11ab222a40a48c7b1a0a041c2f242b7802e034c0c280150c9a1944acc872929b5098600b816b07d2034c0c28b6129b203a461786ff1272525a046c0d310521f9405584e9109622445cd8ba51e1e2a1c4fb826120f6381c7ee82a5029e052404683ab07060bb49a7408d81a63c3c70382b7000e3cb4502808d21d10ade787920a854b20a43f2884b11222e944fb8b9b075e0ec4702804305de417c796852f1061098642587e5026a461c1d783b10086380c008834f05de09840038a0501190a0600b849107f22d0212fc01707e604940d841f78fca2124415889117362e945cc8b9d1b0232f44ce81f68473005c1f48b8283ef27dc39884e902aa27ec9b49415116e262c83583af1c0a235c751834f038e186c71889d3248214c441841c7869e4d3c71c91dd1616102455f846d038e10820c2c015002e03c40fb82a5056e06141f983ff047208ce0aa87310fca212c274820b112e2a745d28b9905e227dc65e83af0086380c45b898b069e08ca11cc2b7002a005c078818507fe1f9415281f710960fcc27480d304be20b43948895214e082c5cd8ba517322e8c46c88d71e1e27dc65e8cd3131609fc6ac82390292380211cc82d04723414401810721bd09fe35786ed0ea108e64168233069a0e141d58381020e4d7a119c7e512822f5c4ea8b69157e22d4298913c830b133c11982b703ee005415284e92196005c0788513099213347ce94d1086a08e43f4818500d609fc12f873102aa0a0442d8d73174a2e6454389f71b0232f49fe8e030c2e262c6c78bdd19a909fe00a8017164256641174185802a005c07882b721960a941198f9d0a261324a6882390fd2133411e844d04fe1a7c004800b0362069c0c28651045e240211cc0ab089a09fc004800b034e06148a84233856e0a940fb8015002e03c48668a7712a2133442587e50e52460c11995990d5e1a8c11c42b7a196005c1fc82c7056e133c7ce8e4d08b64ca2163c017189e0fe415290cb002a254412f851d099e13247ce844d29a2290c13f81a6856f005400b80f116421f8c15281f71096225c0fb8015002e56643948904854b432c0fb8015002e53a453b89510e5212f415282b7058e566417c82fb120a223a17dc2f9002e53a44a88015058e566415290cb07d207dc3948a7705f60c1409a88fb02ba0044446921b0cd20c3c0ed875916ca2d7c6e68dab0532185c9e680cf0fee153c8ee430f802e313c00a8f7901e10c1600b8c4f07d2413c0d78669236d0bee00b8c4f01a605ac4168305209d0be616390cb002a005ca748a7707d20a9462781f712a220f4424884301a605ac82782fb05f220b4182d047060e3ac217dd0731d9d0be600b816b209e03a4627935501a60054acc86f513862d6c61d8c5f0bc2397c62b877d161e53842dd42c7a196005400b94e914ee0fa425e82a5056e313c0fb89510e520a34816882d099e1bd43ab8b5f19c2223c424864d26a90ade00b8c4f07d2005407882d11a8a4ed420842a5802a005ca748a7701e21f940fb89510e520fa426784cd0466034c14688492b32460a151ca8f17b90a3632c8b828503005400b827194ee2c84131c3ff149d097e00b865122410976394918504662124069425b82924d3c1988399070507de26781f721aa537411fc01707fe005407883f90fca0fa41f9822f2b321abc351823902121bd44168c6b014a22645cd8ba5165e2afc3398c3b1e1e317c4fb8b0b29c23e3c2f085bb15620d4442082ed09c60eaa11cc0d30e4e05544268897046f2e945cc89f71b022afc55e86170c322c2c578913b1c72561c2b142338dea20b467241f7802e43541ff801501e20fe43f283e907e61a7c0fb84cf045e1ce20fbc94703ed08be10c822d81a608a6393884d230507de86a851103ed086637a882d198107de34f801721aa0ffc00a80f107f21f941f483f3135220d465f8e0b11aa1efc47c843508f6117c26781f701561b1c13f81971482080e393918283ef1f9436694170e16042441692b92336563417882a483eb21ec69f41e98e86251203dc26516b62d945af8c5f1c7e33840c881952a4204f409b807b0206278451581d91052178444c87fd1c9d07665af8ce104ca2d9471f8191026e04f40ca807b13c228ac41d8089026a3b2c3208c2b0c72) (q (ReplayFast.packedGroup 6 0x2d945af8b5d1b9a36ac670899d26221864447825d0a9e153440b877d1bfe0bec51b843503e20a62160c4cb037e020c00b83f31b6a06143798829002a03c46718304837f005c1f9801501e21f9416884911bfe132c22d8e4c811b020c00b83f31b6a13f4163808d013a02ac65a88fb022606645b08669037d02361878083002e0fcc6da8185002a03c40469047024204947ab8163105206bc160888f198a0c12163c4fd10fe0b1a046c01707e606c404681a6861f005400b80f10fca0c3481643059c8e41f4393864c811b023426582c1030a20a4041801707e636d400a80f1033a05ac3938e47205a2d7c3f28ce1111d0b06265801701060fcc6da808d09fa20ec16386690156005439381850de620a41608e47026a182c5ad81a718be3642163c01707e605ac1ea836506ce370c65a89fd24950b0600a8083002e0fcc6da81851c8e2d6c665808d0de603c4422883f1bf60054041801707e636d40c28e4716ca37345ad8ccb0de620a44ed8bd90582091492842c1830a005400b80f12a4e0b1a046c083002e0fcc6da8185002a03c4069828d0e4e1f8cacc808d05822d945af8b5d1b9a36ac4ce84cb037e211441f830508c6370c2488f37093649d44ed82fb2a4e3772182c01701a606fc41f8845002a020c1f98db5030a1bdc1608b5d133a2d7c4f78dab16ca2a1c6e68b5b199630ec046828d2b3203c43f187271bfe10d4163882313b61df462b8ad913c629bc57b82fb053a0a64137826d09d6076c0d9801b1912101464382d525163914a418c4e85f7315c58782430b72529c9f542c792ca258445988af13b6377412284a1053906fe1608b5f19c2005400b80f107e60a343f181bf111d0b0600b808307e636d400a80d30e4e0b040c241bf811a0054041801707e636d40698727030a132c72381bf038f2d7c6d58618837f061440b8823002e0fcc14680d30a9a152c0418db5002a566407887e30e4e391c5ae899d27d5023600b808307e636d400a828d2b3203c43f180d30e4e049427e8185026a069c0358cb506ce06648e887870996391c5af8b5d251633844ce854b0a9a223c40b93ea8107061400a801701e202341f981bf2066272c0e3865d002a005c0788185011a06fc81989cb07e6071c33187e3010621243988829111e2e6c5cc8b9d18be360465e8aff058e0bec0749047024200fc37f90211bda153445b945905264f3217dcccb002e0fcc0c2801501e2132c0d3813511f6186430b80110a9e152c50092e2858f317c00a8731030a005c078806b196a02f426586ff058e054417d85890b0a1a9c63d42fb82a21bfc62f86050a9631ec2ed42c78c32185c2a7854b18f637b42c581050d664b8a0e3cb612b6a044c65a41bf811a020c42480150e62061400b80f109d205540df8c4f038e262c5fa8dab19c218642a482c705f620a444787e30cc64ef217dc0170cba097a163c0831092061400a84e90e62071c4c58bf719a60234160ce470995071e00a808302aa13a44248731038e2fe45fa8dcd1b56185c16080cf05390b0600a801701e206140418849038e2fd4670825d0e6205546d586170c322fe44fb8937127213a404683f3058209841d982eb0f760b4462b888f161e0b1a160ca89151a2da458787ad09a616e20e3c185126e24e400a801701e2020c04681bf02aa13a4424873126d222dc46b88db038e2c946c08dcd13ee2e6412e89db0efa28cc4f18a8f058207c418082a1076603341b042c1830a24dc00a801701e2020c424873126d2235c0e38d81173209743be8a8f13b629245ac8b2513ee373449c808d037e313c0aa84e907e600fc002904706c206c41d982eb009a0b44150888f049620a4723865c838f005400b80f101062124398818526d2236c46b84e9116e24dc49c808d037e055430c8617058228dc15b8aa519de298c5cc81c704ba274c0f88c570fc60a84587888f019e0b1e41485b88583061400a801701e224dc04188490e624da476188d709d222dc04681bf189e12441f98af90efa19cc41187d704ba2e6c5d28dcd038e158c29393130f390ade4f18a8f04c20ecc028830084c303441b0425d90461f5c44741c7802a020c0aa84e90e62013c14f41bf82aa13a442487310fca082c54e95cf05e20bb45d28b9913ee360465e83af0c32185ca0a88b713162004068836115122bcc20489d516d2158c160852b227d02360418849002a1cc40c2801701e220ac04684e902aa2254853906b17362e945cc88d911ae236c78789f71b0232f41d783b11c06186430b898b24663a8c0df81c7054a381c2e98aa6837f0bac1a78185002a005c078849107f2313c19f830124e20ae45398b09166638e4297913e811b020c0c28015002e03c41f4808d04722d8407481d3037e124462781af02c623ec11ec033006249ca0e9c01707d22d84a6c81631d9d06fe424882b0fca223c5cd8f0f1c0e2e6465e8ccb18be1cc437f8a01037e0e242f2920303a60af429c8aeb1f9d023600b83e9030a20ac0418849002a1cc4078808d047a272caca908a847b212441587e5111e2e6c331865d05f2074e42487e5111e2e6465e8b9b19961cc40e9898d116e38b446d823c83a721243f2888f1736332c39884e109ce074c338823d8df23a920e9c8490fca223c5ce899d173232f45cd8ccb03a608f44c2895d11b23a8211ec95512ee244c488846d0d4e) (ReplayFast.packedGroup 6 0x3f7440f85e5140230bc6fd8965004a22cc4a18bd714d22b9c4ea8b6923b61024169853905de1f3446f8b3a82bf1974aea410b8e4e5652018c01707d202740168185011a20ac041801501e200c408588990fc60a3433186ff01562d6c182410b97362e8c66980ab0cba1bdc18240ab9996317c787882b0dfe04240554031813a0614046802d1056020c00a801701e208e437f810900621f8c44c8b9b1e1e317c66580ab870a178456b8c2f01a212944a182a306c500c600b83e916c208e404e802d011a020c0c2801501e202ac0d7816311f60044019803102161244939410b82121bfc41587e511322e6c7878c5f19964aa41c285e515ae30bc50084a5217902760c2808d005a20ac0418015002e03c4069810903461f9404e83e909fa21fc0b5820507a902760d1808d005a005c0698109030a1bfc4158083002a03c4085809d047e1b4c0f895b717363c3c62f8ccb1fba488440f85e1185e250c2dd8b0f17b5027600a801701e20614016810b03461f940698083013a06bc5b681ad00d602ac06d84972b6e1b4c39e8b9d14ca35bc57f8e96813b005400b80f1030a00b4085918702ca057c04e921b006206fc0418dc309e6118c00a801701e20614016810b03461f9404685190962074c0f8937d045d07c639e86c70ee5074e08587e501a6125cadb873d173a299477c8cbe837f005c8c3809d02ca00b40468185002a53c496a840f09b1068e0168185002a005c078849107f2313c0859041035e461c0b2823c8217034c32686510fc6125a016c2c10106005c0df83e921161b4c0e9802d0cd208c4085402d830a005400b80f1005a1f94046882b037e074c44c8ba319a62e945438b9b18be07c40a5815101060fa484586d30e4e04d4055828d034e1bcc13f80e903462d1c33985e508c6278400c8832805b06fc01641f183e20b060c282c1011a20ac44c8083002e06fc1f4908b0da6061406986f3002a074c32695991746334c3a8871d1736332c0b5887f1eca13f4046882b1a0611744b089351341097e4ad8c25126a2b0a0f8c1bf03a6020c00b83e921161b4c0c2808d1056005407881f102161bcc334825f0fca22645cd8ccb05a1042e00a8083002e06fc1f4908b0da61c9c0c2808d105603c414687e32b3200b444c8b9d17462bfc4ce8cd3184a246c3a8843d02161bbc73185890a964a5a016c017005907c60f88230805b313c0164231802e020c0df83e921161b4c00a828d2b3203c43f18123030a22c4046882b11322e6c5ce8cb91e1e2bfc4ce88fb034e01ac65a858b0b1202f4118802527e107c600a801701e2061445888af010606fc1f4908b0da61c9c0e9808d10561bcc334825f0fca22645cd8ba318be334c5a389cf03e22b8c2f085db020e14e212fc017015600b20f8c017010606fc1f4908b0da6074c33480ab030a1bcc00a80f1116222bc393808d1056384c3e58845111e2e945cc8ba3150e360466986190ea2156c3dd890f25c600b415e8330837f0614046882b002a005c07881bf03e221340aa889517362e645d18ccb1b02334c12f86590cc61bcc393827f0ea2186430b8b4705a222bc709830d12160b1a186c4e309ba3a82168c82b12c9097e04681bf030a20ac00a801701e207c44268895173a267457f8b991b022e6c665815501061f8c17d825f09c61374750830d0e3a1c9c369865d05a20c3c34f876f0dd62592187cea1123649d40858d8f0b161484339430d802a061400b80f103e221340aa808d105622545cc8d811746334c17d825f09ba138c75087e3173a267404186190a9a0c34acc875118361bbc529430d83e206fc00a8155109a02340c2882b002e03c444a8b991b0218642a6861705f61f8c5ce899d1736020c369865d05a2562c17c8e130d664faa17dc72d1be5097e04681bf030a20ac00a801701e207c44268895174a27dc5cd81550106097cacc86b30da619746ac82d105f222a212fc08d002a07c40aa81bf030a20ac00b80f1109a22545d289f7075e0d341a787e3153a010c5d18cd3173a26745cc8d811736020c12f86d30cba0b4493a82f920bd0b4600b83f92145097e39386690ea2185c2dc86ef1a4507c60df808d030a20ac00a801701a6193416086510de6566466041bf811a06144158083002e07c40df80d30de6097c1608cc0858f211c3dd8a9c8583005400b80f10fca1f8c1fc94e684bf020c0f88017002a03c434f9599210644620dfc08303e202340c2882b002a005c078884d02aa1c9c44a8b991b02186430b8549037e0fe488c825e850320046df425f8fca16ac426882b112a2e8c6698751198e1bcc09185f8837f005404181f10e4e21340aa808d030a20ac00b88951732360430b85ab1746334c5ce8aff037e048cad2825e837f020c0f88015002e03c40d8806b01560c340df425f802e536400a808303e21c9c4268155011a061441580f1112a2e646c08617174a2a1c5cd8c5f1e1e03a47678e19024625cc7ee803f00be0a0437985af10d6118c16885e50032510a0f8c70d23c506fe0468185002a005c3939599198e162c3a8851f0de617d2046c4cb011a005c0f8862b109a005404183f31b6a1c9c0c28e4716be33840df80ab189e5664ace41bf811a005c0f8862b109a06140df84d304bd07c60468083002e0fcc6da8185002a03c416080d30cb21c9c42681550fc6566426586f7060a))))) (q (q (q (ReplayFast.packedGroup 6 0xb041e982cd913a18e2160d1510c9a05ac0d78c2901b2025438e811d1e860f3c39b82c1002904768a8864d208a04747d142c7a30e06ba161c64d1cce1dc423887e519b61c2c4488b9b173a3c3c4ce881f245d0b060fc81a511910a8e2b48200854311942358f2c850b1f3c3ed877c846f0ec424e83ac837f346475b88e8834311042018a0a81531c4405441858cb2028429f81a90b4204d48fd40a98cb2048c5cc8d81012206a409a8d290c2e14fc6c34091802a30a405081851b4d005e00a8155002e2c84393884d010606940d08123047a19640548fe907e60a140df86b1012208dc44a40919fd202441f9428d9b56338430b88950b562ff42fc41bf8eb20efc5af8bfd037d0a1635287110eb2098e5af81bf9b563dfa054c72702aa13a405486a51872435a054c1550e4e213427480a9075e07dc4fd83b1047a06940df87db2756225c3588ba51b9a42dc14e423d8d7656720fbc7f9100a225430b81d396462e8a0dfc2f109d221340aa8b3313a62ed49e68d191b56462a0d2c7e52345068e23e84c281070fe404180ad02be068600b8b21109a1c9c0fc84ce82bf048c32c81b081531c9c5528aa31646298c6698bf50c2e0a748f5898b094e33fa04ec1e116ca3a045ad8c5f0d7a39cc054821d08de3f7c2f2408d916229f2041c0171642213439384cb005b005435d8b212772133a00bc01714ee098a00bc02d002a005c04e83f3034a020c0d1815f0e2a27140df808c810700b404e81a507e6005c041884d00d6055400a82a3174a2a1c4fb82310fca1c34138409d802e020c426802d00d6027461480bd09960054267882b034211c43f288d111220bbc5d289e1150e20ca0d0cd03138e3f9c362847d2b2d005e016801507f2024c8f28ced015a3b3c00b84ca8107132c01681d3015a06848f280931d9e33b400a8017810606b407080170e2a17e20e9c1a1013a198c26581f7034200b404e8c29099602f4426806b02aa00541428b9b174a3c3c54389f704720a341508fe8813b08f432e84cb0fce005441681d31c1e02747f4423d805a005405b8ff5035a04840af81228343213401683f907e606940d0823d164a2e9415181a302be1c544e285f90e625682151c02d034a0fcc1fc828503ef1c5411f827103ee25449fd4285909a4c6a11ec02d034a0fcc1fc884d00d6055400a8a9b150e27dc11c823d185202f4142828d01e20a8623887e528850a364168155109a08e400a84e91c0a27ec02183b105e21df43ed82c320dd0a1611c80150e2a08fc2748e0500860ec4178877d0fb6504c2388271938e1b143ba423f8da64ffa11ec84d00d6055400a87e70346057c38a87710eea1c7434f8e5b0a9a2714274809d0086383c413877c82bf1f9c00a882d03a6383c04e80f0805b055400a802d0cce1974331884d02be0fe41f9808b0fce20b47078ba517322e7454389f71b022bfc17d82310ce61ad484e4231847207c411884651b1d08e626e8c5484630cdc19a82bf057a0bb47d484dd1b1d07c623590d883a720b43f38e0f173a2bfc5cc8d81174a27dc543808b109a055423886bf27fa43a410d88330fc207c48de415f805a199c42686630cba055400a84cb105a020c04587e71c1e2e945ce809d150e27dc57f8fe908e21afc41987e103a63ea407a84dd2885020e33386630cba00548f28017802e271c97d40178e6221340aa86bf0fc6005c03a912a805b00b41f98121036100b6016808302be03a4091820502aa00543f2882d1c1e2e6c787823112a21b4c7ee8e0709d20a92118c7e5105a383c5ce899d1732360423881550e1a1dc485a871d2b161ce4917823284230afc82f420594ee0ffc69541f18a423ea41fb906483a700542388b9b174a3c3c543821b21d20b320afc02d002a020c238815503620ffc42687e502be1afc0458bc7037e074c5d28b9d150e27dc57f899d27fa43a44198335232a3cb41d784dd23fa24620e9c84d23ce133a0dfc7e5013a35ca0d1c0150da60274ad1415f805a057c04181b107fe1f944268155002a068c4a886d3105607dc39884e91a7241ac5d28b99173a429c1058a8713ee36044ce88d71c060ebc30c82a5069e490403f93fc8347005438687710dc20a140c2c4c703ad057e08d8a430351020e4e3802d01060ffc04686c51fd502360788517011903c63869116813b13a43f3808b109a05545d28b9d1b9a2a1c4fb8aff1c0638144fd83b1075e010c1a7941308d6417c7968ab10a56292c2c5821116e9023627487310fce21340aa84cf0a22340c41584351c1e429c54e8ba5173223543dc82eb1b9a27dc6c0919b08c2380c17d8617018a076c68c8b670541020e4e3802d02aa3fa40d781b110b613a40748ecf024601846488d2b105a1f9c70784cf17363c3c40f92a9153a381c830402d87f206bc0d88ecf00be15141fc81b11d9e00fc091812123ca13a442d873102aa00b46b4882d112a429c5d28b9911b2235c46d89f71b020ec483393cc805b0fe40d88ecf007e048c09091e5002a005c53b83fc802f1afc274885b0e62055441687e3112a429c54e8ba517322e7446b88db060227dc6c08cbd133a29cc70180430c2e262c5a28b33155633542378c6c802b005400b802d04e100c64ce922e805b061400a801701e2020c046882b005a0274018884d02161b4c0af86ff021238dc5cd8b9d1e1e317c66592210712) (ReplayFast.packedGroup 6 0x1d147ce824708be345415a8e191936196a0ddcef5143e2e8c50b8cbd1b0221340a387251a02225c4c288950c32209c3d68280804f1aec35886a50d7a1a7c04b8b21137e092471d81bb115a3f4c695864b004e0c4c778833122ce551a198c6f5105633a41d04027937e228c41d823511aa025c9648725099a0e840138b59197a26146dd93d286271aec35e89bf0baa021412481bb1a56192c451883b012e2c847e980ff0dea1a9434f81951432285c61d8f0f18be33bc19881ef1eea0e7450742498d761af44df85d509260e7c1898c0905c6192c12483eb1a550c4e1cf86bd09261aec4df85d5012e0c4c1d08b651c7e0e9c265810120a10e9e04b86bb0d7a26fc2ea839f06260e845b28e3f0926021407f81948627025c1cf86bb0d7a26fc2ea8493074e03fc18988a310de3bd450c8f0f18be0cc43a64313812e1aec35e89bf0baa03fc1898787073e1bcc24986b10d4a0fd476e882b14322a1462f8326874f0c4c3c38097073e1bcc35e8c0309361aec4df85d50926021423186b10d4a132c7f4810120a220ac1f58a1914363c3c62f8a811c0e2b5c2f2832720be00941974313812e0e7c37986bd1806126c59084891f2e1aec4df85d50926021423186b10d4a283c0a381931432285c50d8cb31e1e317c6778ccf15022d7c1d088611d8a22841fa81011056381c19885e51f2a0c4c33987af10b231c41d843a18e4a28f21cfc6bd06bb11f47ce41bb8d761af44df85d5012e0fd408083fb20a2285c6778a1918760fac59086a50d3e06ec41b824903de133c37a835d073b051c7648d011c0a16bcac1435d8c962ffa124c097020241446598b5f1432317c04286bb0d3e20ac3798a3d0bca17849b9871d0a3e16ac124864b0b52160405841bb8d7a1aec4df869f046a175404b83f502020fec8288a1918be3c3c59084ff037623c469f8d0306631bd435d86b10d4a20ac5428389057e0c9e4ba85e486332b8c29c421183e20cdc1088334862700547e28a1b150207c450c8c5f1e1e040441586f30582192c56b82cd0d7a51c47f383eb1fba47dc6eb42cd99662d7c82c42c39f923eca160ccb316be1aec82c42a5802a21744ee42158282063a038c0712659081637f82731e221792047c11d058e081400a81bf01a6042437f882b011e0a9410a8b9b18763c3c62f8ccb194e50b41c28a01185e477c40185e306c6202c5758a8c854b023c0b583e9023a0b1c10281bf01a6042432682a5042e1c743948c110c7a3d944d785670ad24f5418a42a587d20b1c06989c71cce0b0439e4215823a20ac11582c6811f047441582c7037e005406986ff040a2a140848c6b042a2a5454c8f0f152e2a0452b8b1919a62e6c5f3942d011e0a9423887e51bf6510c4488073249d0a964e38e67059a1cf2115c7e51131023e37f808e842b04741638205037e034c00a8215054a08ac3f28318845708aca388196854b04741638205105606fc910801501a61bfc542821518a2053c0848e0718d60c4c42584e9054a271c16682c286270b1c10280150da61cf473384710fca336c6424215840a06fc163811d01a6085400a42058c9a081210ac10910560e2415f881f18ae1bfc6358e0715622f6c8d987cf021220ac37f8c6b11222e6c5d28ccb089630bc4728942837f0b1c08e80d3002a539c1f483ff105a085412d83270626133c3798331037e08ae379822b15322a5c6698be70eb651c41ae422b908e2104379822b17ce2fa46708cd328f61d6c1cdd47118ad0e6608380f518a108ae423884106621bcc416835d161e51c43ad8cc116b61f6c62f89db17b22eb4168822b11861a0c2f285db01ea16ea115c40504550d7642086f3105a46cc168947b11721e5c5cd8ba318be334c2f285db0eae03d47d841bf802a22545cd8ba517463c3c6658cd30eb61a7c35886a51ab22cbc9958bbd17b627dc543801508c6300c24d822b15620bb4271844b076206fc0a7814900fe3412115c2bb12c208ac1c0433190961ca40fc4313899e15040b4832729ce0ffc10a825b01a60474416864d0de60cc404a8569035203a41cc8b9b06ba317c34f83128733225441d934a86bb2e6c5d18c5f19a617843a885ab1b810cc606986f307fe20b41f4800f049e0e544258331112a2e8c669835d0ea10e5627f874913550cc6127816906610d762888c9286631a7c28880151d0a372422f847d04690c9e28d94e68627193406980950ad206a42d080e91e0d096e4e3911c842b034c08e94e707fe20b41f482c7002a11c43f28313223a0d64369884b1a722e6c5d28b99173a3c3c54389f7197a267419384e90662096c09a8e0307620ebc70282a505de0d3c9a793fd24ea22cc10a842084b713a43f280d3105a19340d480e91d9e24947038fdd007e1a7c152891911b6096a198c4e910961f940358c29066e0cd48748833017a0afc177934f1f52505414784a8864f539c88e851502d2094ca364313a9ce0ffc163811d01a61f9400a86bd105a22fc66042c787f202b43268313058d0c5e22e87c7062d0c4e32683130066410218cc6bd045d0c4e00480ad07f219348a89355006a4e6c2b385a2823b0fcc08e430f815a0b6c1a4430d91d6078414d42cd8e3a212c0fc873685834544326816b035e30a4050809501b6036418282c110760b34688430589ea0f3c227851c85834544326816b035e30a406c80db012a)) (q (ReplayFast.packedGroup 6 0x3f14379934114321f3c3ed8c5f19961784140895a830b00dc35e869f135e08d44778e3b030607bc08c802702e21aec39383451ffa06140848216868b20ac04281450326287c5d18313a8e251ec44a82d1908a20fc62b41858cb23f6c216853d11a500de01381ef02e220ac0c181190d761ac435286bd0d3e1ca401b82d129e6212444a8ba517322e8c71f8d8119a645ec949937f07d2048c0c24037806e07bc0c181710232009c35d869f011e38bc0428b7f03eb1c440fa856906233c0c68a41f58c82169c2cf92bf062614f443b8f68806f009c0f781711056060c08c86bb0d7a1a7c11a8e3b03ea02145bf833b03f20c4420588850d7602140fc86410d3e0f0401b43118e224cec46941f5811e53cc7fe41ef830605c435e869f13763cec0f78f6703ea5242124c56f260507d634f86bd03ea009c08c9473099d07d67b381f4830705c408c80270d7a1a7c0c182490d3e1af408c8171030626ec11a88d5004e1ac435291c110961ca427491b526d220b44138bf901a627dc0aa88a91ab1060e01386bb1056060c0478017109a042a0c1c39f030507463e7948483075484a3891b3112a225c40b8e4e82e3046401381710d761ac4352818303a2212c394810f023a005c18884cc83a31af434f82ca83071af434f82cb0d3e1af426684cb02e2046401386bb0d621a940e8884b0d621a9404281831e4e35641fb8ba51c7e06541a281928307212c5018e4702722d940c18e3f01ee06521fbc8952a42071440b8c5683a30fcc08e82d124bd05c634f86bd0596009c35d8171023a212439284cd07ba046435886a503a20b440928f6d22f62d7c6d581858cb206b40c288fa85a3212439286f310520e845ad8b5f16b2332c6708cbd111e1f3c3ed8b0312b626144568d0883a3009c35d811d10921c941ee81190996497c37b8e4710522d6c5af8ccb19c243944b2888f28e21e2c72741718d3e1af416584cd0232009c35d86b10d4a02141fb817105a2190461585a70b5215a429e887703a107e639486f303f228f20b8c119010a009c26686b10d4a0fdc0b882d187fa132a0fcd2ff03f236645b28b5f108620f416843fd90521bcc07f8195268228643e787db199639e21fbc7251092132c188c6f707ee1f3c8c24171899a046401381710e52132c37b807b1c8d05c635d864106220464042869f099a132c37b81710a7a167c2b493e71a7505c61ee878510ee0da40b843118232009c34f84cd07ba1aec35886a50f4e1dfc1e084cb07ee21dc87d86410ace0c4498180b087ef53cc1e5c823102e36fa1e0c7a7010a1aec34f83c10676208c40b839a87831dfc95f88770c82159c1898f68876721dc87d433b909205148a3889486270a1c8aa86410b3d0b4609b8e3f19c230c4a908b6e82e33bfc888411982320b4435d869f0d7a0b2c9b38dfd06ce01ac16f83ed206a0d0416b8f6702e20f3c0b684cb04ca4fe480d42df87da02b499041198d3e1af435d82d105960fb416f8119015a51bc1a3411985be0b4434f86bd059604641f6817106260d1c22e8dfe862701ac7b6937285bf0b4416f82db05ae1a7c35e85b685bf1a7c35e86bb05a20b2c08c83ed225e0d0403580ad01360c5c9b982351eda26ea08cc2d107da1af434f811906920d1c16b82db02e237fc22e8f5482e30b44266411985a2133401386bb05a204746fe80a709960fb408c8171191a54fa08cc6bb021e196c16f86410b82070c2c881190bed070e3a281c285bf1bdc07f882911e90b4635d86bd004e1ac4352869f062620ac16883e307660cec0358dfd01362dfc05e83f71ec245741a0892f135e0ae469e83bd07820f2c32086f31f9a1c7439482de879705c42cf87a310ee40941e943c182e201ac2c985670b2222141e583c108b228641e78f0f21250fde35d833b0d3e1af418982d10766009c0358b7f1eb50f06074810107810f2e0ca8fc501d20f062e087110be90ef64159109174a38fc0ca819301f23f0a19dc69f0d7a0c4c16883e306750ece1f180ad06770d241a383091a8a0cec1d4c4310f42234a19dc92f1c7622144d742d1862620ac013833b109a22545d18cd3174a38fc16886bb0d621a9435e8d59073a0fe492f83a1074f13fcab7433b85a2009c189882b0d761af435886a5058e0cec4d7884b112a2e9471f8d59073b0e7407680f927ee341403681928677009c41586bb0d621a9435e869f1c7622b419d874f16a6212c44a8e5117350e760ca819100f24fda19dce3b115a20ac19d932b1c8e1bdc674433b846a235471d884b03f222545cc8ba3197a334c4c689851c8e1d5c27286eb27a6104c469879f1a2a049c9b742d1804e0c4c41586bb0d7a1ac4352869f073a26bc11a8e3b11de22b41d382c702860cec26d8d1d132a264446587850b8e35641988a19142e332c6a682d10dd61d3c78286e886771aec189802710560e7435e869f135e0cec11a439f8d621a941cf43a7804e20ac35886a5109a042c44a8083073f2e946ac8e3f06610e76087884b0e520b1caca80828677009c41586bb0d621a9435e88d5236a26bc47794711ab20cec44a8ba51c7e0cc41fc8fe702160b1a19dc83b109a46cc3a1878727d2382a198cfab22c63bec076905c86271aec35e80270d621a9434f954722ce0fe40dd8249821e47020ddd54722ce0fe44dd823511aa3cec7cb84cf01fa470419d81bb0c82) (q (ReplayFast.packedGroup 6 0x21343a4883b026a154c15a863d002201940074407802a0214a908407212e225c44a87e5105620a440b8c570a6204ac2b88b651c7e064c0a393448a63101ca908895102e315c5878829112e1f9484b8015010a14c436289c70caa4e24087826502864bf450c8a171876332c6a68cef089a1bac167876b03c21c7439e8e210532033c2dc444daa42101c44a881713b6225c3f28ca7175a2f64a2082730ce2250c2264531802a021401b86f7186633e45b28139027e38fc62880f70a6115c600a812b0ae207bc3ad87590dd61bbc68a871f165d15c636289c70e2a54ca2aec9c72711156e426884b0e7a1b4c88e87e7113220a438a95348aa746cc4208103027204fc0ab4541aa42101c3be8841145514c60c88195027204fcabd44ed8e1613b21bbc82b268222646608afb01da2e945ce86ef1c7e2bfc6cd858925020dda28bc77f07b60b6c1a483410c4201645f745019f3a23c427c8cbe89d70fe428e44c38e5a185a166c73b298d033625180cd19cd0b06261810110561bcc03b8015004e0b044df89b30eb611a44318b651bba38fc1ce42c1898604041608ef5002a009c16642c1802a009c26181010de60b0417283fa8583005459081010de613ac1608fd289d731d40438eec8583487465b82c10c95130e00a8b212a1e0fd401b86f308c61d6c5ad8b5f16b230ec6d58cbd09d6021403c806d0426130c28082732759140603b89bf136611a43928ada89d71bcc00a80370eb62d9471f950f0329134e7778348898701ac04280870c962022038cd1701f606440ca813900e112ce1ed907325c11066398959e80ef105420c84050826118c00a846f08d612cc7cb84c309a60fec03b44d3802a00dc37988291a15130e7cb89c70a3a37c430e83e307f220ac080838915323c3c54b8a1f16322e6c5f38d6d02023e5c4e3874109861bac37f876f25ba397496b44c3820220ac00a85e112c620044a1839d17b112ce00a846b08de104c23184d3138e12cc7b383e30a3912ce269801508d6130c2598667159d12ce231801508de134c4e3846b09860fe428e84131a3a1054259882910964e5ca7e44d388c6105400a846f08d612cc01b84d31641130e20a801508de11ac26144d390521d6c62094fc898702ec4d781431c2220ac08084b7871240040c844b38dd61bcc37f89c71eba12cc05d8e291f9212dc3628234896f00540438829021e4bf47088a1902024a9a259c9c71eba020c95c42c5820e0b12254cc3b049a09ba252c3ff1f3d128609a819102d5125e0409016892b025c01b91831092034c3ac8b5d133a2d7c4f78b651c7e021c2c490771b3647240ca80bf003e49da1e8c9990b360f4447788f10629124609181a8890310442408fd08913212498d40fb81f6400a23ec30701360d1a23dc83f170d11de42683ae88e7140c6d1446da08e2d5c183838d079d119e6a78b9a8863208c218445f887206540c8807902763142226c1b71951112e3be8845145511060088013032619640568d291f410436508810d13c210e60368d9e886f211441f89da8867353c50c443196b62d7c6658ce112b61e2c44c442f8a062512215d1691132225442387ee884f1c7439490f886cb0f6c0bb8307068e0d0c24082db06ca21dc1e94421890224ca207cc031265101e3e78847112d0ff64129478878330ec7878c5f23d20e242f2879b12e90ef6083920a838719042cf93030cb61d146b785eb0bda34520b7c16f03850e6e2f885a4806f00dc35e839b0e990e7e4f4901a87371af401b8493042e02140f7847d004e2dfc7ce43458d7a00dc2498217010a009c0f78c030936118c35d86b10d4a1bd407f81951432286c7878c5f15021d344168f8f0bca17847c98b2f15620c647978c56863320141c189cf057a0c62156cc5715620d4417683ac842f1af401b874d03de085c1568727004e0d147238b5f19c22d6c6658c3b0dee1af435886a510560a04a7991f312c2379c87a81b704d90d1635e835d006d0c4e4248d0e855b085c0f786bd006e124c01386bb0d621a9408e80d3011e1bd44168d6b22f62d7c6708b2f1cad085e35e803709123e5c0f78c0308fa009c35d84b90a2e3e74257925f0212085c38e8caa8503189c7234249801a056c6e441f58dea33d20f7c6bd1fca00da015c1010055060e3db919282e3184430c80cb0b71058641382bf166a383a08cc6f501fe3a1a01bc119004e1aec35e869f02e200dc0c189bb1e76470411a8e3b1f2e133ca399125097a30dc208845f02c21d1431f4161855a34a40b0819f0491060e08c802702e21af434f882b030607bc37b94f3135e38ec456896517ce338418941ef8306009c0b8882b006e046435d86bd0d3e06143928849112a2e8c66981ef074202a20f7c82b109222545d18a1f0d621a9404293830779060e0138171006e046435d818301a619040428b7f03de03a45bb41ef806e009c0b881190306034c0428b7f10561af434f8195143e2e8ca388e57030b26bc9954183804e20ac35d86b10d4a1af43798183037e05a43268109042e1c740c28b9b112a20ec31d85ab0bc22c6c58b8a9b17ce381c6f3418582123c3c62f85e5250e202a0c1c6f3105602140808fc52682286450f87cf0fb6317c5d185e1112a1ff41cd40378232009c0b886bb0d621a9435e869f030607bc4158037135e38ec4568185011e02145bf81f50202) (ReplayFast.packedGroup 6 0x3ac40b81568c0b1cfca3e41ef83b240f441589c709f6005404581ee892b03b409d818e845b15345de9319260107be04b8c9d174a38fcae987e72682064c07e81350e764b720ecc015012e1f9c01b8605092a0764116801510ba07bc50f8ba32a41125604b808b0fce11c424a80d3214a1c9c5af8b5d288e33744f7899d0a96162c48d80231e791256238809701161f9c0948377092a1d6c74c850b174a2f3411589591235142e71f8e8125d112565b28b5f1c7e27bc0c981951b36162c09b850a87971ca424a88d91a85076600a8605012e00dc04587e703b2034c3938759288e2d6c5b28b5f0a9615342a78c3b19963a044f78b930b160f2c4d78ffd1b261bdc04b8f2921c50f2e3ac8b59197a2d7c6708b651d022124447881710460f2c4ed868517760894475846b130a24e46ee41d9802a181404b803701161f9c1bb81d9135e406a0ecc0970fce022c1bb8ee10e522d945af81d9288e33dc71f89ef009604dc0ca850b0b15188648d80251e79183e1768fb8860b059c27d83e90996524c681844f060a0f5c406907e8c0b005401b808b012e1f9c302883b0c4211c431684ff0c56034c42683e902ce3d9430782eb194118ae00a8621012e00dc04587e70c5518b600a8037012e2124069862b8252189e1bb84ca8c43181400a8037012e1f9c31089af0c4e034c4268ffd0a1e406a313c015006e022c3f3837709961bdc1358c33036a33e46608b6516be205c4118e3f13de06546cd80eb02ad1886302883b002a00dc04580970fce2124425883d1086034c1bb83dd21f60bac00a803709961bdc1358c33036a33045b28823150e1df453795228c1f11c404b808b0fce089411181db056a1c7474c8d43288e2d7c5ae86970892153c4f7899d03e6162c79b93e3145e008c5724605812e005401b808b0fce225c8c18ba5173a2e8c71f8e81150e2bfc4ce8cd30b161624619875b0d261bbc310860501a647840c98d9b06ee007c05f8d7e8c0b025c3f38015006e022c2c4869323d6183c6ef86048c4311c493a861b89da0892302c0150116025c3f3858b1fd20fcc68181f1086a13b46e5821c83df050c95d839103dd180641d8849077218ea2f8c65d02ce17be1f481ac819b20ac61d8f0f04de03341c245ed985214fc47d81aa85e7119417983348bd719042fb85c11076025c44b8ba319a61d6c34f80371ba652922f4c6410bf1172ea3b957f206e1df22e1c83d1086276a21dc8ef0ad910c607f8ed8851322b404b86f718662d6c5b28b5f199627dc6708a8d12ca56c44118c572366225c3d7823706c20eb2135c6f719f20a2413580148513333c5ae8c3284d71bdc10e8289052a32ec1354289843a0124112843b0dee0a2407b80ff01d631444ea8097000e2ebc5238c33145e2d6c5af81f31876332c670867104da0304ad88405094e257c6548431121a055c44b42898dee170a135c265051209aa2d0c015006e33e220ac415044915ce3a193f3128913b67ef8685164d0e8e17780730669062e042826503150e46425884d107600541c8857f039e1cf42cd808504ca050c0c58a191436317c57f84ed0746168441486ff0bc217942d5851f0ae61924362863b0c6a15a40bd92bf0b5115ce2bf883b109a212c1c881cf0b3609942768015010a050c0c58a191876286c6678aff0746168437f8ca718be20a42f28a17108e21043f38e610efa46cc2e585730bc7364c5c98d8e8b972ad42c486a91dc516de31d86350a92018455a938102f51686425884d0e7a005432185b70b422ea22dbc6432a610e8e27680151076213442583910afe073c2cd808504ca050c0c58a1b1502333c50b8d4d108e210423887e51d8239cc19a833707460bbc493923d1ce913b600a883b109a212c1c8857f039e166c04282650286062c50d8aff0e7a13b438986430ed616848a189471856311c4cb86350ace23e22d0c69f109a190c042884b0e7a20ec3f385890a92414a276c57f107621344258391039e166c1328015108216dc27687e70b424a52276c391039e2134425873d0b961b1427645cb872215fc0e7883b109a212c2cd82650b6e235400a80850286062c50d899d1502333c23887e51ce60cdc2e5869f1b26089448b81b90f32282a2e5c84d1096171e39e84ec8b6f212c426873d107643022d0c0850286062c50d8aff199e1afc2388e73289a1f8464294b48b371cf432887730ee21c2c00a808f0db21b5c1748c470c7618d44778fb6839f15fc00a884d006e073c06986f50b36023c41487e71981166e42681cf01a61bd4425859b1ad62d7c4f78ce116ca2a1c740884d039e034c00a80370afe210423887e507fa08646428b310239166e00a80370eb5073e00a80370afe0e4442e8cb316be30cc0e78599909621343a18598839f073c2bf4599928e20d22bfc0150722156e42584ff0aa50e4600a884b109a1b4c4d489af006e1bdc3f283a5072233022a9c84b109a1d2441d8835133e1b7c69e86e32a5d0e56a9084072366212c426855b0afe13fc3a4839503de04d42a982b50022003c0fd8d0283df46cc2bf801503de2d54425884d010a064c67b8cf914361bcc57f85310e6a1f9c34985888aff005404281430ae300540f78cf724c233e2298c84d0c8246cc5aa884b1076005404284ff0e9208fc1ca81ef0a62064c67b8a1b199e1cd434a822308e226bc01745319096)))) (q (q (ReplayFast.packedGroup 6 0x1df233dc179263e21dc43e888a8cf331447b9467590fe43ea337ccf7143e1c7c5d191328cbf03f476c8cb3143e2d7c5d1875b0eb21c8489946578c864ea231fc015006e523a31bc82b109622541df8ba517461c8471f8cd3073a11fe908875a882311fc24584108c5b30b46d946219082211c3be4573902e430c41e8d788a773cb41d645058b12246c48c854b083a47f21e5c82b04550ede392884923050dbe5b5883886bb26b4944423dab3614142b9422d82b203dca3041cb8f2a0cda064c1c90c2e032405f838483930314068838480fb2a0457f9523066600942c2401d802a00740e5807d03921c4c4a8865d155d072603e80d3045a00540e584710d7e007404580970fce1c9c74c8cdd16be2d744f7899d237a246c01186850f2e107c916407d845a00540e584710d7e022c04b87e70392321442e8eab142e286c6778ccf15022bfc1128337239201f420d8f930d0a14ec5718aeb139a2aa48d98c72839308b404b8015039611c435f808b0fce07240a281931436333c5408aff1726089419b83352392398c8ca807d1f261a1496341c9839208f400e89510e2600540e586430e7a305211ec22d012e00540e58471003a022c3f384cd047a4a64424833b06fa3c4a11ec015003a072c4a887130c861cdc60a41c9845a025c00a81cb08e21afc00e808b0fce43841e5887f09fa26a41ae8231123223544cf871d2746069457d87b31036209c0e44231979a2f2c2858cd31d3108b600e8097076a08b4069884d002a072c23886bf01161f9c78995a3174a2e745438aff133a46f448d8f93004a08c2116c01d012e0ed41168951047a13fc3a084cd080214747ce84510dbe326211ec097002a072c23886bf003a022c3f3884b1e26425c5d28b9d150e2bfc4ce91c900fa246c7c98231883a1a0c916422d803a025c1da801503961afc116857f099d072e00e80150116025c3f381cb06de034c1ae823d002e0edc89488ad140e505c00a8155109a022c3f380370e4e3aac5e38e5b0a9a08c49a38893104e276c6ee85f1a81e4cd411c4231974a2e8c54389f719a608c48d78752876f034c04b884d13760edc389865d238a488c2fc43b7802a00dc914423d803a26ec11e91290e8e259c28043af9376300c48f8d50847b00541b7801d1376574c0e5809701a62134392823c86df025c0e5801d137600541ae84011f3e135c42e8045143e15cc5d195a286bb0074266422d81161f9c11e9097257647845ce8ba3027e04e457f8cd30b1616243ad801f0d264b2a0e5c01d1376072c1f48f9b03ef0d7428e402189fa26ec0108f9c83b3212491441cb803a025c1da801501161f9c0ec8265032a285c50d8a1f1a9a333c5408aff1746072c26681f103de05149a3822d10921cc40fb8893141a349c2c5879313b637741b5c24509c20a72116d3f310f607a20fbc6b5012e1f9c0458265032a287c5d1934714362bfc0a28a81142e3604a4493cc83df1c4c32181ef0d3e162c6158f0083df190c38989bb1f0507a627e84d48397025c00e83b5002a022c0ec8265032a287c5d189bb006e406c0e584fd27e643840f441d9803a133a0e4d0e118ae2da45c8885f0e5233dc7d680f90205007600a808b012e1f9c0f781d90d7e11c400e80d32b9e21345ce8f1315fe26748de94110c41007604b81d903de005400e885d076e287c5d18394803b00540ec84710d7e025c0f7808b0fce00741ca84cb174a2e7471f8a8715fe267410d8833074647242c48f3712324f8c29d869715c62b844e684950ac9007600a81d908e21afc04b81ef01161f9c1c881c91e824aec44b8f13147e2f24075801d027e2e7411282231236278457f8c7f15da4a320ecc09703de07643f389c7045a197406995d3002e21340aa93f50e6213a4ad18a9d174a2e646e689f71b0232f414e83af05f610649b4824303ee16e44798d18845b076404b81ef06de439a0f7c1d9002a022c04b87e7045a1afc23881ef01a60dac415822b174a2e745438aff133a20cc19a91bd1c12465479b891927c618b429d436b87d2197400a8125036206b405b915506d507be00a822d08e21afc04b81ef01161f9c1db84cb105608acab58ba5173a03e471f8e81150e26748b1822503e24f8c51481cc876f025c23886bf0fce099476c956b1e82513450d881710461ed46678aff133a315c91291c912362bac946422d83de076400a808b012e1f9c4e383b70cba034c7fe903d27ea20ac398884911322e6c5d28b99173a332c7408a87197a2bfca0885f11726162c2c4822d059e2cbc34189648be3025c04587e7105622645ce8aff28222e646c08ba5150e2e6c66588490d3e1ad43ba8d590dd62c34872948902e10ede0ec81ef076e20ac04b87e711322e9471f8fff21cd0ede0ec903c84cf190c39e887f20a507be0ec84fb03de19741f481670be2373c8cf8125023e015c02c8e952b720edc1e741ef802a07bc23886bf012e022c3f38267105608ac5d28b9d150e2bfc4ce83351066162c2c48f3712324f8c704853b00a218b62238ae314e20c0a133c01503de11c435f809709f6076404587e70996072451f8bc917ce08948c7922504463cdc48c81db11aa181413386d30e8218ae36f8cbe84cf11c43f388d710923c4c8f082d504ce299c8728aee839311c435f808b0fce32cc67081c913de3b646ef8d9b0456225ca90833700fa) (ReplayFast.packedGroup 6 0x30ec50f8ba3142e32f46c088490e624f3417d80390a9a153c91386fd059e464c4c2893712ae4564447438f8afa0632104c01d206a0fb432f8643041221fc82b838f2475082600e8dff08f213d421a80970cbe439c00f84cb206a0fb400a8527007204d4646834080731afc3f18265010e063450c8a171436287c61d8d4d199e2bfc4ce8ba3231e162412e888f102e4ab41048ddd1562276c01c85550aa2489a293c83b204e20f435f87e304ca021c0c68a19142e286c61d8d4d199e26748c792ad0a4e08262708245052e0824134465f803e132c1328015006e30cc37b8b5b16ca30ec71f942f04de09cc90a81b71b7639f2293c83d0d7e1f8c1328087031a286c57f899d23924ab42348ddd0b8622bc2938f628caf0ba4492463f802a11a42378aab2019141e09185068b432cdc5f2452b812e1f3400f873122da45645dd8b0f11d6152c0b843ef824a0fbc47d809f2a49141e32e91ee885f1c9c01b8758874f040c0c841eb9ab237740dc81ea845b4fccacd822c854f315c8ac957884fb00dc968422d8e8610ba094c7cd0fb245b48c083bf112a1c8c5d18d5919a61bbc3ad4127949203765d6863e803f005400e812707f204a401b80d3012e007c1da8def219e21344dd87250fc6460a00fc015003a049c1fc8129006e034c04b822d0fc60e9c06e884d2b9e141c5cd8b9d17463c3c6658aff133a334c61984cb105609f40d3806b19da46f4a0885891cc602f41549511165e14ac00f881f18ad09f63f195cf1736332c4158b9d15fe09d44ce8b991b022e944fb8f0f109a04d46949311002209f453789e1054e0d3c2018469070231b4169427da52609f433942a793c627841a781c9075a18542a6830081bb025c00e812701a60fe4094822d0fc60e9c00a803709f6059c1538b9b173a2e8c7878ccb15fe26746698c33024603746b18d03105601ac6768c5b237a50442c480bd0552007ca8843a7802a00dc1db422d824e00741fc8493074e049c0698097003a168442683f90252005401b87252772007409383f90252034c39280970b4221342838493002a00dc26586f729e630cc1db881716b62d648b68c3b197a08b4a0a8ced1bfe02f421a8ddd036e4de413645a189260fe4094809701a613ec0b39493135e1c9442483bb050215ce81a84f08777124ca4989af09f60fe426584bb098e0eea283c01d024e0fe40948015012e03a40928bb9024512fe48e91b884eb01d485540dd824a0f940b381a7097e33b46a2850701b908b61f78f21034d04a632e8dcf184e024c8cf4127812e08b4094801d04ea1f8c09388971b620ecc42589a6824f005413a86bf012e1f8c1168127010e04a400e8ba5173a38fc57f899d1a2e3b640c991c90b1203ac07b80fd13c237c457686d3251a244446c814724ed0ece44b889910960eca13ac097045a049c00a8087025200744e390e71be2496c0a3884d01fa064c79f8a19142e286c50f8c3b19de333c5d1889522d620ac8b687131f3e14447ce843504ea3b24345835c84eb2d345248a33024e005404381291bba06dc13482730e02093433886b5000a09d2278cd1b079d08b600a801d025209ac35f80970fc60f8c27d83b5024e021c11684f1174a38fc76c819301fa04d481a8df1079e146468d44f19ae622641d9c6d3105637c2116c4fb076a00540438179054e2e945ce8e3f15fe3b646cd819301d608b2153c897113220ec4158b7a84d70f8c27d849309e108f64119402827f30ac8d44133891a19ea094c127012e005401b8087076604cc3f1812901fa3b6463a8a1b1966287c3788aff16be2e8c2c48e990d265122094c097024e04cc00a8087006e1f8c09484cc8267025c1d98015010e00dc0938133027e133411e80fd028e3b6433785a0827f021c37b8c3304d633e45ad8b5f036a04fc09c8ccb19c23144ad882a68267025c1d98015010e00dc09381330fb21f342b9865f099915ce37b826b0ae633e40da813f0bff04e44f041338766025c4258015010e049c0998f3f0dee545a1d9c015010e00dc0938097076a0ecc3f18128876700740938097002a021c1da8b7f206a0f8c01b84930a2e17fc1d9463f9f7e03022ffc6f718662d6c61d942f16be27bc6708b651c7e332c043826b19f256c46d081b9027631446828d5922b25042153d15906b5061666c867c824f133c0c28715002a007409384ff0da63d7432b84c70e8218fc9918f02824f061400a8087012e17fc42584cb1a0620ac21a889517362e945ce8f0f1c7e27dc57f899d0d221f8c35f91c90b120a9c09384951d92153c6288f731f6a2ac2093c4c71f2e1c54351812704f6196ca3646a38c86506a348c0970bfe212c265882b112a2e9471f84c71f2e061400a808721ce051c0c780e90e7618fe96e94f51f96075c02e90fc8bff025c0c28015010e007427d83e31eba446c3f186bf099612ec681882b1a8a41245cd8ba5173a3c3c6658e3f15fe47242c482a7055215242ff84952822153c62545ff82f21cfc32189ab0bfe0dc41e74185830a133a313c1470c7d061600a8037010e007404b86910c4e005424986cf03091a4604b8691002a00dc31b84ca8d23005401b8087003a025c17086278fc6189a170c3e309f6005424984cb1a0612ec2638d4506ea12041a08781030e0b841b880b302e60f3a345c8f119051a161ed83468cfb2eac4b245738ae6)) (q (ReplayFast.packedGroup 6 0x54462881b5010208740ef81e1052619120e0c0970072005401b801f23d62d7c670947722da2eec5ec87d9054e2c3c3e68b59197a36ac5b28dcd1d0221243938083279a0bec30b857b262e349c27088eb12822612059c01d010600e400a801f012e021c0e089511eba099476c8a19142e286c50f8c3b1a9a333c57f899d174602cc0a282870fc61afc8c78e6328224a642c49347053a224c41389db1f3a10d40f5429d8fc64d1c00a86bf0c1a349c81b877d16662bbc6c78bb5174e18b46534287803a0704041895104cf0f8c24982099f3614720f7c5cf04d102ce00e81c1010625447ae8015012e00e400f82651db2286c57f871307c6190c05991c90a3e50740f784fd10fe323c4a491b121b507be04181c10e26190c04b8015003a25447ae8039003e099476c8a1b15fe02cc8e4851f0d7e021c3f185890a92333c8c78a1f1746267450b8d4d206e3cfca34883b054e487c72190f3115a46940078911002225fc4c081031c9102ce0e08643003a020c4a88f5d002a007c1328ed914362bfc389808707c607bc6158039002a025c2fc85f3234a00d45f180b32261070600a8037003a0f8c041801f0382099476c9079219d070604184ce827b070448c4129a34e3b82041c039002a007c00e8097105604a4069813d02aa020c426810b04121f8c35f91e717362e945cc8b9d1e1e332c74089f71b022bfc9108a0104720bec13a82670da60a1c2758463244a312a143c7e3002a1afc13a884d010605541fc84db1a3a2a7420982eb084a01ac84f8e6308d2386a133c12901a6007c09e8155012e213401c820923ce2e646c082fb003a020c4158b9b199628047879221174a27dc274841900864bda104c129012e007c01c882b01a604f400e8083109a042c32e8493138e4fd480884ea827b007409483f9027a067632e91ef233e024c0c3c163035d04f600a813d0d7e025c3f1812901a600e4415801f003a10bc5ad8b5f1876332c67089ef111e09d441d884909fa061c0ce86f723d250b49a681bd98a20b420cec01d024605c48f74187908a20fc3f180150d7e10bc5ae899d0e4e118c2428d4327c6246c636849b116610dc6ee88e11b7d05c61fc8d031a8a0f5c0ce8346827b007409483f9092604f432e89c723de13ac8cf8f6701263c7a09ec01d092604a406980391056005400f842f16b6332c09e89af1ffa1bdc4b288ad1d5d04f604b801f0252034c00a842f16be33846d58b5b199630ec393803910562124447813d030e1bdc8f4942d21ca45645878c510a9e05c20c3c0d3003a025c091818723dd04f604b80391056007c09480d3002a10bc5af8ce11092223c3e687d916b232f45b28dcd1d021c9c01b84db027a262c6c681df126e239c21e829f22b22c0c10f814b02a206f4628418787f2340c25d84c71a8a12047a9819d07ae1e043bf8880827b025c01c882b003e04a40698015085e2d7c6708849111e2d6465e8dab0e4e136c4c58d8d126e14aa094c0391056005400f8097010e04a40a192fd1432285c50f8c3b1e1e36045d182670412383c42687d90f9a0bec09e82652462503209ec039012e007c00a808702524bf450b8cef028620ac1338209109a08e450f8ba31c1e061c50d8ccf1b0228647878715050e04f4681881f071210d48b68ddd0836105209ec1870e2a007409e91e5012e00e44158129003e0054043814304ce124c36980e90a22131c7e4892b0e7232fc371949d03ae234c2a185fa850f1a7c2bb95c10c31099e3f1952c8413439c0c3c209025304f404b8039002a021c00f882b003a0f8c27e812923ca09940ca8a191e1e0e141c4834b057255ac1338015010e065450f8ba326822254898883b030e0a1c1ea426789fa1b4c00e83e310fe1cf4133919d0876267a094c4fd07c60054043882b006e2dfc870837710fe04a43f884bb1a06351486d413d812e00e400a8087003e20ac19d829d21ce1f8c35f956b2a5a226407c80ed027a2e744e68aff133a2b8c8e48589251a49dc46c8910853b0054043882b006e3b84394837716ca2d7c67b83bf0fb238fc6708137027a20f47a382a68073133401c80d3012e0d6c426801f003a020c0aa80151bfe11e414e84f9056e0bf436984ea856f0a7400e9160853b0adc14e8039024a19748c480d3003e0d6c00e83ed036248d47fa42b79bfe10d400f803901a600741ad8083024a005404b82b70cba271c3849204856f1cc4274884d02aa391c37b8b5b16ca2d7c5ac8ccb1b9a27dc6d58cbd21ca503c86b8419279a26342a682b685fb1afc3f187271c8e3b5c5af8b5d1046205c6d5899d05f618642a693ea853b005435f80970fc600e4069801f0e620d6c274801d010621340aa8e471dae2d6c5b28b5f16b2208c40b8dcd1b5627bc65e8e2d053a106413a81b905fa14a4a0442b791d60adc5df435b803a37fc23c84f5206a00e41f683ef09e100e62668097003e00e4087801d04120b3e3698e108413025c00f8015010e4bf450f8ba319662d7c0a180370eb21d6c61987230dde15c46ac835b0fb245b48d98b868073133400a8087003e025c1048145099609940c68a19143630ec6678aff133a37fc21a80390a2e1f8c35f8e632392504413a918f134a489c0f58269059e2ba40da8bbd251a306a28bc01d08f213d481a83ed002a007c28b88f1239645046a3403984ca0514043818d1432) (q (ReplayFast.packedGroup 6 0x33846d58b651b9a3a040818727006e0074424828128f652cca3b877d18ae2ccc57b8bb5054e01cc03f89e10296090c9e6829903c2158a153c7271b262e4c6c784e1048a363414d869b11d50a0603d83e9003e007415340a1812e007c00a807b01a610bc5af8ce116ca3a045ad8ccb1876040c39380370dee0284415942d23d2259415b947b02660a0421b89e1175a07740398fbf04390ade03d83e9003a19640698493015a11f41a3919f061215bc3aa85a30a7e23ea153c493015a11f48cf815e814301ec00e8659024a0284153887b0a7a47e460e42a78142039e4d784fd1bfe131447893cb1331028603d801f002a034c21780a1026a007409286590bdd028603d80d3012e212400e812516be36ac00f87270cb2185c2d582a7014230a447d836701ce1b6c2fc42a780f604941f4815f003d08b65b28dcd16b630ec1f4801500d601cc03f81ab13c204d41218299040e09b20afc01d0cb2034c04b81ab026a05749e685ed20b5040e1f4801d0cb253b4921815e80f7025c03d801f002a040c132803725a20a9c4dd822d28e6099a104c3e304110a9e04b807b003e040c1328015006e1bdc4158b7f18660b940358b5b07c62874897407b803e00540818265006e025c00e83dd203626ec37b8c3300f62d9424990351c7e15141a0806b1bfa0b5c0c683671ece4b32081c01f002a00dc00e82a7010a4384081822d0e321ca47c88fac8207007c00a8037012e132c153808521c220ac0818ee10eb21d6c27e89af10fe1c7439186ef1c162cbc6ac8935175e458c50c8a1f1e1e332c5d1947b112a22640e887ff0702257415d88c28207007400f8015006e025c26582a7010a43843208b6516be38fc67081c10326225409a81031076395c2de42a7854e0f8c00f8015006e43840358fe2854f007c15b82a7099d0ade00a80371dc21d6427e89af10fe1c7401742a7803a0f8c249847d002a007c15384fd0563340c0fe88f11a8d0a9e265882b012e2d7c670889511321ea400a801f16ca38fc0e08b5b19963c3ca3b82a70e5200545b28e3f03822d6c787882b07c600dc67b8191056201ac03680ed080a44bc4ea82b915120d8c1c042b18e522d9471f81c116b232f46e68cf7032201b40768c511f9e2762153c13702062a3462b878b0f1e25741c0829d92720d8a149d24303610a1e00e9344803f007c0164039803a19549c8402d803a157200fc287002a00dc04b83b5005a20ec00f8039105622541df8ba517461c7c71f8cd3270610e40e092130eb500e600a8037012e0ed400f84cb052630cc5b28b5f1c7e338401c429387ba13ec00e90350a8a0ac46fe402d805a0a1e1f480b2805b00b404b83b51056005401b801f03860a1c6198cd103390a1e04b801f002a00dc01683b51056070c4d78f5d050e0b0c3ac428796ca2d7c71f8ce126fe04ca0e1c8490e4a0efa0cec82b006e4e0c21c81c11a0a31444f0819d17b2070c949871f077e2bec3ac883f05a22d6c4a1878f1e1e359a0e1ccc10eb62d6c5af8ccb19c2259444a878b05a1070603c80f90329067609f8c5113c24a4c38f83bf15f61d641688b5b0f16332c4ae413f98ba1d6a099d47b08f6112a016c097003e00541da803707ba02cc265802d18662d945af8e3f19c200e42499035204500e6042847b2966548421c81950556315a016c09707ba02cc2658015006e0ed400f91eb16ca2d7c71f8ce1005a05cc0b6800f0072124c81a82d92a3500b600f8015006e025c1ee80b323d62d7c6708b651c7e13ec1da802d0072132a059c01d24bd00e6424808508720fdc1558194805b0f6c98f928517de123200fc01d02f2007c362901d10ee1c240e186252355007e00e8641005a007c09f402d812e0ed4016882b002a00dc27d8179107622541df8ba30e3a334c61992dc803f025c1da802d1056005401b801d0c82007c01c83be805b00b400e88770a7a02cc099402d802a00b401b8097076a034c00e8641099630cc5b28e3f032a03a4a104133803a19048fc8d1481672dc45f74083a35621da01ccc2b1edd00b6069806b010a04cc1b28bee803f025c00e864118561d14300401d812e007400f80150072020c05981c1033a00b414383f9219d0a1e42681550d7e1f8c04392fd178e285c50d8a1f19de333c57f899d174608e47318e0f268e209c3be8b33176a40e46c788ed08de089420f8916805b0674041802d134d08a66c7877d0aaa1eec29d419d838202cc00a801f01760ba40ce41c1810600b44a880b30072007c00e8493038202ec1fc944f09d50706041802d008a251c94a8952833b020c01689510e2619743ba402d812e02cc00a801f006e06743f18229012e06743f1802d002a007c01b80390166034c04381432a5a45247e092fd104e206c4238723143646cc4ed8aff133a2bdc60c419d810600b44d48015003a124c7ce88f11f3100b600a801f006e025c01c80b30176212c39493ab01a646b40e0802c816700741f180b3033a02cc069801d0106005400f8097006e1c9c143842f16ba2674149813d107646b209ec4fd0fc60f8c09e91b1053a038c676413d88c604f4242429d87c65552149c097003e005405980d3050e10bc5af8ce10fc635ca143c083003a124c00a80390d9e551a0e0c0970f9a1f6400a8037003e47ac5ac8cbd16be33845b28e8110921c9c01c9477054e45b45dd81c10296) (ReplayFast.packedGroup 6 0x9a41039572862f07f400f8377029a02a4016912912da26bc4b385010dba0d6c8cf803f002a0a2403f80d3008a098c0aa8727012e213430b91dd069e186408685f1115a0c5c1d681e120be0c8418e9573036e298c5044377805a02a48e7432582aa213403f8fa905420e5c18e837e8543055442683ad29d60de415081b714110c5e1448097003e07f40a680d3003a00b40549129008a098c0aa884d002a01cc03f936a8617043400a8037029a034c01680a9225201141318727012e0c2c3a986f10512007c0aa884d0c32185c1928aa1154a333c531940f062d0c960a680d3003e00b40549129008a098c0aa8727012e213430b8619021a005401b830b0ea61bc414481fd04720c5c51d8a391e1e35341bb81d1064a2cbc001800503c255ca1bbc351075a0c7c1c04325812e4edc0e843179b262e4c18b43239d0237346938d93062f2ac46c78b2f050a07842d985a086230a2404b801f03fa0534069802d015244a4022826302aa213400a807300fe0c941888b2513ee0eb41a8834f06f50c460a680d3003e00b40549129008a098c0aa8727012e213430b8619002a0a2403f8073021a1bc401b87db05560cb4ab28aa1154a35646678a6303c23a7a185c289012e007c0fe814d01a600b40549129008a098c0aa8727002a0434426803716ca2d7c7408dcd13ee36ac670940f0c32185c70782ab1a4e364c5588d8f161e0a1471c85b3075a0c8c84f42ab8512025c3ed801f03fa0534069802d015244a4022826302aa213400a807f064a0eb41a8834f07910a260fe802d015244a40a6801d015a0fe4897896d1bee3daa0fec0a90999043626780a9803e025c0a680d3109a005401b80a903a60534069801f012e213405481fd0166055400a803718662d7c6d587270c2e2d946e6940f19c227dc7408e3f16b6332c61d86f7005a0a242a0844d2b9e11ec54780c506c204341d681b500260c8c1124289803a00b44d7801f092602b418785451bfe1314469830b062e24aa0fec015006e074c1f940a9812e007c0a680d3109a007400b925f07e620ac44a80a90e3a1c44016814d01a6007c00b84ff003a048c32c89af0122340c69488f10a7e32fc37185f4829b005401b8097005a26bc00f814d232e0114426814705120aac07e8191142e286c6598cef1b02333c5af83110e4e186430b87530dd61bc40fe840103ed07f62d5801f005a465c0a38097109a0c4411c80452252005424991c1123a3e7421a835b234a07f423082eb075a0d441a7836525ee07842d0436580f201b48ee435b803a165c2fd4311805a011489482638e8e0ebc13191c0855705342664289899e053604b801f002a00dc0a682ab05120cc441d884d06210cc64158895077e2e945d187231c7e334c198847e862300743208097003e005401b814d055600b461587430c6a15a47819344855720ac61981d316b6211c61d8f0f199635c2144c02d09fe26bc00f801d012e3fa42008493098e340c7e4954b0e224c8c49586e31e06234c29e85fa829b007c00a8037005a05340a184cb0dee45840428cf8829b025c00a8037003e132c6198b5f19c205340e78406829b005401b84cb18662d9471f802d003e26bc249814d028e3bd421c8dff01d60aac47882891255098e4d184be83a720ac0ddcd79186506a623d81d082df36c40e98614829b00b43a48365003a19045f78c2b272a527a016c14d0e120054016816f01a6007c398815509d205343758097109600740d4917a805b05bc0698015029a1bac00f8097109600b405980370e4a0fcc3a88b5f19c22254415870e82df00540a686eb003e025c42580bb005a00dc17e875b16be33843878631080e0d941f68bef02de44bc0dd82d90cb505be00e86411bfa05bc2e094a08377007c04b884b017600b40a68015006e0bf4375875b16be3384318870f080e0d945f783ed003a1904615912f0bee0b64007874502de159c4f6414d803a06ec32c82710376034c00f8097109600743928015029a13a40aa842f03532d945af8b591b9a36ac65e829f21ae4f349b481df03ba1edc86e414d837602cc1f983f9002a00dc0698725012e007c425801d038647ac8c1882710362d6c5b28b5f0f9e37dc0e882851d0227dc6d58d2915d628d404881a901d2467c01f8263029a314403f81b5056e089410e853308ca19c40f942639c06381430c8d8f13a611ac0db8699043d06a600e8df71a5219642fc81a90b8a30a2048c01d0cb2024424841bb803e025c05d8015005a00dc0dd837728e618dc26741bb803e0d6c05d802d002a00dc131801d06ee0c4407e874507de06ec0c8813518560fde31d861f1add06ee00f80bb06b6025c0168015006e098c1bb86370622124c00e8cb316be51d43ac8721037630ac2f9853f0b1e109a1f7c01d1a290dde00f80bb06b600b400a803706ee098e3928147012e212c62191eb01d2098a1bdcc5103a10c461b2801d06210dde1b2801d17de34521b2c01d16e10d6e00f8097003a195432082fd828e1c944258015006e189c0e183b7188647ac03c878916be36ac30c82c386f6185a15bc2bd036a279200fc01d003e2d4214dccbd1a9a2eec6ee824512720a6c0f08cb0851b139c6ee428187520d02050c3df024a0074926407b812e32cc9ba828c80432a241b1401f8142008403d80a1099a025c00f801501a610bc5ac8cbd16be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51c04b884d006e007c072871f00ce285c6598a1f1b022d7c5d186150eb636c444a87f70f961f5c05f40678132025c01b80e5028e213400e84391dea11040b78b5f1b563384033861482df026438f801f270a132a072c2071b061d62071c3db003a40d427d89eb01c612146fe8346808f2bd44ed85630ff2011c02881931ab60eb205fc36f0956315a033c0c5044d006e04c8097003e00742a4801b0b56019c05f865902de1c9c00a8e9916be36ac3088613109a212409a83df035630a404a80e503320f4c28487c9062905be05f816187e602ca05fc161017e00520b0c097003e02642a4801b0b56019c3f280a1002a00dc1db80c38a1a1b7437286e313421f14ac240a1909a051c0b74067803600740338659015a3e8403080e1001e007436b8df680cf005405f8037003616ac2a48099012e007c00e80a100ce21340a38615164a360471f8b5908723bd40c98e990eb6004c035871f0dd64e147218d7f0b1e4d6a033c015017e006c00e83db206a13ec0718dfd00cd02fe00d85ab0a92026400e94a3028a49fc21740a1803a164c00a8037003616ac2a48099012e007c033884d028e18545928d811c7e3a044fb8b9916b210e477a81931b623a643ad80130f961c7c9c28d7f01860eb423b82eb087e0c045398a79157a28d4340848308c60fb470b406787b6072c98f806101c2003c16c951d0685006e033801b002a02fc05041579ce623b2050c037003e025c3f28099003a17dc2fc858f0b221bac050884d1aed02fe00a801b00ce026404b801f006e02143f284710bf21bac1d28cc10eb633e4387882316ca2d7c0a088171d022a1c6708223066a52cc22290fe803700742c685fb012e019c00e8659003e1f9404c86eb002a00dc042847118ea1d6c6608cf921c202fc5b28b5f02823a045438ce1044a0cdc44b801b0f2a20fc0ab406783aa05842a48099012e00742fb85f90a7e163c2c881c7001e31a42b5806700ca0184388870f1f421b5436d86d9102a0d2c1b4836d1e1608ec01b8c3316ca38fc4fb8ecb08ee136cac2423b9e8a104411d41c78dd6026404b82ab109a0a0c7d0813502b61c9c0e3875685071bac00a80370eb62d7c6d58ce1056d075600a8037003a19642c6859302c2152404c80970bf61bac3ad8b6516be38fc6d58ce1056e075442681471dea10e467c88950c2a004c062928e83ab0f6c0e5847300c2003c16c803d03aa0a0a15bc099012e02f4155884d028e089c30a42ab87b60d9cae585032ab1089e04b801f112e14dc44a4207909a051c30c41618a92026404b801f003a1c944248161002a081c0568fa1026a18646c18e98840f005404c809710921c942a4801f1d322d7c6d595390c3204d40a384c5263d058604c809710921c942a4801f003a19642c981611d322d7c6d595390c3204d40a383db263e072e16b8ed282c3007432c858d0132025c392854902c2072c6c08b590eae1bac2fd41cb909254e430c8135028e4c7c24584b282c3007432c858d0a92026404b88490e4a17ec375875716be36aca9c8619026a051c1ed931f05ae4e3a04cc097003e0074069864102c21f9410380e917de15a40e580991856089c41d85a7112e1a7c5d291831c7e1c740c881351add089e00e8569044e0aaa0e5c20701d2007c04b81610fca034c04284711e82513463a819526821fcc3da8f5714360dbc54081ca855700743208586844f00742b480d30c8209a47b44207803e025c0b087e5003a1904103822710e614f492e85ea84c704d4a964161803a1904131816117de026c2b482a117a221ca150c01d0ad24f220b0c263003a19040b08b7310e505861318c2b02c1098e00f826317de0a843688014854300743209434851300743208f1884d305dc05d817484c7081c113cc2b003a190406985e90bee14fc29e887701761d1432d8d6f0ace15a44f64207985600743209377293d07f60a6810c82c300743a1949e829b1b4400f410d803a19042df85c11bfa31a2054c01d008b1c442f4402d8286062c50d8ccf142e33bc6a6808504ca387c710940f04c20eb4177905f13a61a346c9401f805a0074815802d135e005400f801d012e00dc0a680d30cb221340549129008a22b408682630e4e05540fe82891f3a259c4b684350a0217c41bb86dd06b617cc074919f0a3e00fc0b08b1f164a36045918f0f1d0227dcac692a910360c9415b8d9320be0a820b0c14d015200b4894896d06ee26bc4b38501003a1b741ad919f007e007c04b80d3109a043400a804504c61c9c0aa81fd0be20a2401b86190c2e081c0b087db0f9e0c2c40d842f13a62d94338832282c3081c054802d225200740a6865912da26bc4b3850106ee1b742f9851f06b603a400f809701a621340868015008a098c393815503fa17c47ce8435051222b401b816115062ac46c78b0f04d21c9c30b86190efa16e42ab8003235e089a103c14d01a6007c01680a92252011413181550e4e025c42686170c320a2400a8037040e1f3c18882ab19e21d4a103c0a9005a44a400e814d0cb225b44d789670a020ddc36e85f30a3e0d6c0748f9d086a0a240fe88ad003e025c069884d02c2081c134c77b1036466a103c015051201fc0a680d3003e00b40549129008a098c0aa8727012e213430b896d06ee26bc4b385010dba0d6c8cf803f01d204348ee8243062e2a7c5528c3b14c6) (ReplayFast.packedGroup 6 0x4548cf88fb060e01047b240a1803a006c32c83e5001a0054056875502ba17b409a80d30e4e10bc5af8dab0bee16ac82d8612808b003400d80d3002a10bc5af8dab008a047c00e80ad07ca196447d81ae808b0f94006801d015a057a00dc00d00361c9c022801480cf36b430b401b80ce00340098097003e005401b801b04ca3eac6598a1f16be2e8c93195570eb5006e00680bb014207f438c801d0035028601b800d0026025c198883b03fa003405d80a10151006e00d8f03054202fe8d5887280371c6400d4067801a005403387270089019e04b800d0026007c00a80370252019cab48013012e007c0e9882b0dee143c09f87cb0fae1fec8c0406783fa21fc00e806681430a8478140678e861c44aa0400d801a01961fc80b2808321d4906400d802a004c00680fd00ce028400a800d00ce010401b8065003a190400980fd017e04d432d81910a7e32cc5af92650eb502fe3a4801d0c82004c04b8f151ade20ec05f88728083004c07e8097003e038c5b28b5f1c7e33840e08191032a172c02085fe81c7007c74c94750e420262061c01d0c820fda033c00d012e0054033801d0c8201948d4800d002a00dc3a28179003a190400980970c7635bc3008877017f074c95140a1808a3bd438f8cb301322d7ca3a4067876a004c07e801f012e3164513819c80cb019c086400d812e004c00a801f003a00340748f03007e019405f8045109a051c77a80470e3e285c50f87cb0fae33bc5d1916b18ae274c5998b0f014229cc2dc8e3901ca35ea05fc01d013619042b48175017d019600e800d1e06026c08b80e9002a004c00f8097060e05cc061804518b21c7428682b500ca07ec07186d1003a0e6c63440e38a1a1e0c43a88f907b220444d040c382e6007404d86410ad202fe1448f308133025c009801f1ab25124754839c808b025c0098037003e3a645b28b5f1c7e33840e09383087240dc62882d1077e517c8c1400d803e005402286d10019011604b8013008a005401b801f003a01ac6fe80bd013221340a38e8d0326452467c871f1436287c3e587d7199e2e8ca24916b044e1a04050821d009e274a04cc09700260114610801d1bfa05b404b801f0026005404c850d049e02f4035803705661c749b68afb1d1a0efc07c87cb0fae050441f8b6e801b005404b804501c6007405f800d109a05342d385e705fa1d1c0618097002600dc00f882b23ce0efc5d28ba30e3e38fc66981c1270610e493e414d803a15242c68f7d01410396a8a83ac801b007405f853d0a7e025c0098045002a02643a3800d0b4e179c04b8013002a026407182530dd2252c3c2830907c64322006c01d017e005402280e30b1a0e2c2fc800d237d02fe00a804501c6007405f85a481c7025c0098037003e1bac5fe81890eb61f5c5b28b5f1c7e33840e09383087206f444a40bf8a92011400a80bf27be02860a38097109a004c00f80a10c2a1f2c3eb8b251b0238fc5cc81c1270610e48b58b6e8187094c4a386e8817f025c0098045002a17ec04c850d01861f044944099806e30840e14045808a019e0a68014808b00740868044803700742f440138132004c0748125003609f400a401b812e007c04c801301d2049400d87e5008e00540428c751eae0ed2023cef51d5236c200dc013024a03a404c801504fa00540098125025603a404c8097003e007400d884d028e3bd40338cb3143e02fc5af8ba30e3e51d46d888951ab21f2c3eb804680372fbc00e809b060e0f6c0b9842507b6123c81483ce8027026404b801f002620ec00a803701c6006c0728099002a1c9c0aa80131076007c01b875916be36ac30c80bf003a02b432c816f8a923c6a072c3ed0026026404b801b110e005401b883b003e00740b080e500ce051c6598a1f017e2d7c5d1871f02dd006e00a8037002620ec04c8097003e006c071c7e50406005400f8471012e1f9401b8013107602640b08085034a225c8a4871f174a2e7409d81411d022674111822512321124a13401ba3aa004c07180990356051400a8037003621ec8f58b651c7e4d9c035838e8357475427d903507ba00742b9816d1bfa1a12071c01d0cb202b47d083cd11f60b64834401b87b6007416d938f072637f46e340138132038c393801d0026196404b801f002a00dc2178b6516be2d747408ce1133a006c3f28471034a52cc6a183b715f6246c426883f0f22040c1b7844b086e3db41168bbb02af2e4c0ab401b803e0054009801d0cb2006c0568f1a81c70584009c099003e007407194a3028a004c74780148027007407194a3002a025c00f8099085e2d7c6d58b651c7e0fb40a2827d1d1a3b2c21c80131afe031430b884d206a27ac2428e1681c7026404b801f01c61f940d5884d028e452404280148357025c071801f0fca026400a803708e20edc28681ab16ca2e945e68e990eb6225ca59889912361c7c41f867f0f2236fa0d5c085003e11c404b87e51c7e2a1c0c98335026a0bac1ee83d681c7026404b801f003a005401b80e3109a051c1f682fd00ce02fc38f80e51966287c5af8ba302df1d6c6d888950f961f5c0238d5928ea1bbc4d493ac81cb026403380bf0e3e025c0a3801f003a10e477a844102de2d7c6708db10f961f5c4e9847b099902fe0a38097109a00dc00f91a30eb20efc67b87d716ca2d7c03c8e3f1b560b0c77a40678132)) (q (ReplayFast.packedGroup 6 0x488450080398746028200dc00d003a006c051800f008219540b0812507e646240d88a431852038406f801d001a19542fb95cb072614f4173401b8146025c007801f0fca0054020884d028e02148a4400f80360034384800e803700740068655003602b41fc81b1035e467c08f806100be2f44864401b812e028c020884d0026051c07e9574801f034c02080a30036055400a801d001a19540098097003e2134087826503023b2c3698047142e287c3e587d719de36045d1847b0efa278c547800f17de00fc04d80a90e721dac2c78039075a08dc13086150986274a01cc03f05d60c04034843503fd003e02080970146004c7658a171b0200340aa884d003a195472185f90a7e16ac2e286150986003c01f89d28037007c04b801b0fae1f2c02080a307da02cc0a3801d001a19549039389002a004c01c869f0ebe03940748bef0322026c50b8a1b143e33bc667899d174611ec3be89db146e03ac27284df1bba22cc23781b7122a236424140eb8082028c0598147012e003400e9389109a0ec41758519068d02a602080970146213400e800d0caa02a2072c4c51f2e039201cc00d0071006e02080a307da02cc04b801d001a4e2402380e90a26006c072c01d001a195472185f90a7e171437293c481c71adc91740d3803a02b40068655024a3e32051c0a3003a003411f40a98be616ac82d8614814700740068655014602a2061c07300fe3142051c041018600340518713012e212400f8013003a19540a28265099a3ab402a8ecb0f961f5c40d8a171b020d7c2d585f30bf214fc09680bd078d030e05183b5012d028e00e800d0caa028c054c3e9015204548cf80bf9852061a054c01d001a195492340a38026028c4158041012e212400f80fd23ce01545cd8ba5173200547878ccb1c7e32f421c8f41070a28049c181c10322117c27d83e30696341409a8a8d1ab246ec39588d90fe20a744c240a381460f7c092801d001a195414991888147028c00a80410e62004c1328145003e025c02a8ecb1046205c50c8a17143e30ec6a68d8117460d7cabf8c5713b62c3c98b84e109ce37740db81ee8147010404b8849003e004c00a81ab08e202143f291c71e823b048a48b9d01ee03ac0a0899d01433414aa1407b907a551449b8e8880cb39cc6ab8f7680830284069801300ca003439b870907de01ec8d280408143007400686550e121cdc1f78c2b0186196c29f85f280cb0034615870900c902663558b2e812309141218e0c81070a644c1829680f730ac006870901a6007432a8bef0ad2456c31a8269017d019600e8083001a44b2020cbed001a007438483ef185619541fb4013803a003432a801f012e004c3f2804101d2048c0958f03007e019400a8471010a08fc8e39299174a2e747f98e3f150e26744a8818f092a20cc7bb814713c2314453c8629280d01960208f030246003400e8569047e09a48ad40418082003438a801d0caa4cc2020c01f012e004c3f2800d0e2a007432a8287047e1db442480410122040c0a28c0f2291010600e800d0e2a19543b6869f050e025c11f884924b21dc4009801f002a11c43f294f50366132c28d8513105602cc7e58891181e076c5d28e810441004e006801d012e004c11f807b01d2048c0958f0301763d744a8957700ca010203dc01f012e003400e823f0026005432a82870e62212404885071eba051403d8950812302ec00b407b8996479cabb882b00f62e6407c80ed06762fd46c0806d2a720d7c4f092ed06ca2be43bd856280cb003439b4041803a026c00686550ad205dc1448d6e8017002c0eb82548027003439d8065003a003432a8ff300260054129804101223c0c28993068123094ca7a84c70a26075c159800921f9010600e800d04a6005427d83e31f960acc0b9816d212a3c0c1008dfd29ea351423c87ea8037003439d4013801a007432a873f18560a1c781856902ea35ba006c0970026003400f87e5003601043938015006e11c421781d915f62d74415899d123622b47a440418036025c009800d003e1f940698015006e11c40428231123602445b28ba50082498c3ad947b150630d2048c085006e38fc543850b20a20cdc1be8afa8083007c04b800d0fca005401b84710036004c06980850462246c5b28ba524c61d6c44c867f1056028a00dc0970026003400f87e5002a00dc238801b0a1e010406983b7076a21340d288970e3e2e945ce8ba3150e2674669891b123251d459781a1177a1ddc15f906d11d9010604b8013001a005401b801f0fca006c28780fd1e82073c1da401b801a007c00a8471006e025c00987e50312010400d884d034a225c38f8ba5173a2e8c74089f7133a334c48d89190eb619fc04c80a31ab22af44e7809124ea3cdc5178a23026a34a4454801108860734241401b8206005404b8013001a007c3f28085076a006c41582628083003400f801508e200dc04b80130fca034c0428041074a02845d28e3f1d022a1c0e0839d044a07c45148681039902860698041012e004c006801f0fca0074a3d8531112d0106006801501a602140bc801b801a007c00a8471006e025c00987e5076a13ec415822b15f62e9438e8e8119fa0ad2006c00d012e007c00e801b01a619640568727008205544268015085e2d7c6d5804582de1862020c01b003a02b432c801f07ca005402280a1023e) (ReplayFast.packedGroup 6 0x27741238ff087cb04a43f28015010a0f8601584cc87b719849ce4129825235a42ec43d9936a421a1e4c66112e24452109c177187650bc07f82730e4a0f240c686190c2e01b410990631eee4b121e4c0ff02ee30ec1378141027631444ea8c57148e235c6c6849f09510dd60bb942f01fe09bc0d281410c164b144ea88d9148e4aac6c64049809204b2094c375025203fc0bb8139802a00dc63a875b00f201b45b28b5f1c7e33840c8837b0272278462883c907a71f2c3eb8c56815f01ac63a80ae82530dd400a8037076a0f8c867812909990f2644b889902e618821e3cb010c76159c9a4437581fe25441ba83b51be2057c1e083c3909a3afc77a43c192a2192438593a886eb0f041f184cd02be3e7425e84c909ea351423c8375107622541a38ba500d638fc1304375a1b61e041ba43c1802a254407f810f02863eac50c8a171436287c7878d4d133a2e8c1bd84cd02be40dc9dd8fdd113222543108b550f9621344ed8bad0b32136c68e84131b1e077c234829f0e6619c435588e1182d0036877800c80ef01dc0064119823200321dfc3fd00190b06160800c877b543c00640fb81f600321ccc39900190816102800c876f0f0400643b3a8320032162c2c50019027604e800c875f10ac00641f583ea003213fc27f00190be617c800c87430e8400643a589120032055c0ab00190c9e193800c873b3fdc006439b892e0032015c02b00190e5e218800c87270ef400641f983f200321c7cb8d0019065e0cb800c84330864006438b8fc200321bece5f00190dee8b4800c86ef2984006436f958a00321b6d0bf00190da6971800c86cf2b5c006412f825e00321b2d5b700190d6eab0800c868b241c00643319c6e0032192ca5b00190c8e61e800c83db07b40064321ab16003218bc54700190c56698800c86232e14006430ba00a003217ecc2f00190bae510800c85cf4f4400642e18ba2003216ccc5300190b5e837800c8587416400642b79cc20032155d4e300190a86957800c853b28f40064297a8660032149cadb00190a2ea57800c8513535c00642878af20032141c8bf001909f67ec800c84d32c5400642659f7a0032131ce07001909867e2800c84ab37b4006423fa07e003211dce59001908de810800c846342a4006422d9cda0032115d0850019089e891800c826304c400642079e560032101ce91001907fe336800c83fb19a400641fb980e00320f7ce130019075e6fd800c83ab29ec00640ff81fe0032080c1010019074e2eb800c8397174c00641c78df600320dec6f9001906ae290800c81eb03d400640f381e600320d2c5af001903be077800c8343148c006419d8b6200320cdc5ad0019041e083800c820b041400641938a5e00320c4c5250019061e296800c8213042400641818de600320bbc6f5001905ce412800c82df2074006416d904200320b0c8190019057e416800c82bb176c00641598bba00320a6c5df001904b62f2800c82571bfc00641258bc20032091cc7b0019047e417800c822f20a4006400f801a286c57f8ccf0dfe1afc8c78e632762003a08ac3f1068d043665e83e128b1040e3e888550a9a2cf207ec00d0dfe3a9440e94af18ae363c49c943912bd03e6006818f14362bfc50b8d811c3e185438e85cd163a1dba038c54b0e56387a024cf9d071209cc21a8f10805f003400a8049005e0d1407c807116be52fa07cc00d002a00bc1a2808701f203fc37a92cf0eb503e60068015068a176482c8b651c7e3f1426540f7938e3fcc68184c711e20b741298623297103b671f818f026a03ae28892dc805f003400a8087009200bc07f80eb1db2287c5d180ed0fc6271c6f8882d0ab62252076c00d00560ecc4a88df081d7003407f8015010e01241fd88f71bde37c437f882b1f8a286461d8f0f18be50bc139826f071239840db82d30516299a017c00d002a021c02480e501d6271c6f88ff3105a3f143368a1f0e7e2e8c44a883b109613fc01740eb801a039400a80870fc600ac26540e587f623dc9d640b3810e00dc1124071801a32cc67080b300e245a441291b322b2225a070c087282219ca06fc14701a7003450b8d811432317c3be85ad2b16177c2f086150d2651fa059c00d19663384038889922d24562054c70b128e1354a5488608147564455840a18e160ba43b7409b801a20ac7878c5f070a37b41a794de8097499c0064049801a007c0808015010e006c41683b500922dfcab582e08093003400d882d002a0404ab5826a80370f8c024801b25490126006826b078a26fc438866b2229006e006882b002a021c08086bf00361bcc82c8e5516b62d945af8c5f1c7e3a044f794190bc2063429280cb0136050402580490b12088c3e8890d0335026e00685e10196275450a81591cc640fa00dc00d002a1afc04384fb07c623dc7ae851d1bb61bfc2318485095e12b404d80a1026a006c0c68dd51cc5028672583ce81371cfc0bc82b2812f0e246a28f3480d307241b1401f89f6007c020c3db1bfe351423c84f0803f0f6c84a82d909720e4c24283c30681007600685ad126e2cfa00dc00f0319004e00686bf0a4631b471189de801f003450c8a1b18be333c6038d2120410036006800f12a200749fd801e801f0054020809701462134009800d003e007400787e508e208fc00d882b112230fc5cd8ba5173a3c3c6658a87133a))) (q (q (ReplayFast.packedGroup 6 0xdc85290e116be51546708172803b051408b83c3045606441f18a19142e286c50f8e3f23ca30ec62f8d4d199e2e8c6538325024a11ec0b9889508821f5c0d28607086e51545ec818b1166242c6938d8e8017026401d812b037a00a4005884906622e744ce8ba51c7e2e6c787801501a6045c07d801d07a60bac21c83c303224d0409d806b00f24bcc4f084631eee19ca00ec84906622e9471f8b99022e1fc400e834b05d60f0c0c883e309f604d48dd417f804a0e0a01dc0290132002c4248331173a26745d28e3f1736332c00a8117087203ec87283d3007603fc1929341001a04ec03c80d593c22bb41038c570a72235c5f9403b85d600a400a8099001621241988ba51c7e03ec5cd8c5f199643941e98439173a267478780d3022e0f0c9a0800d024a01ac03c92f308c600ec917400b802a034c04c84ff042a1bac0c0812b0da61d047ae932304a64cdc159820102fe0354205800a842b005406980990052045c10a88991746334c5cd811704261b4c7088101078602ac7ae42158fae1f2c08b821517362e945d18c5f1c7e334c07d821318ae1b4c0cd8df10202049210ac11702e6225407d884d143232cc1f18b5f04261b4c8f280ab23ad03ee21c80fa842700dc16140fb81f6117a0e4c83f033618520e0cb1717ce25920c5c117174a2fac44a895b1092250a0a0c73f0c92094c15140d381a6047e08083bc82330da417b81ee81a7026401481170fca00540429340814f2bb4817406f80de085201dc677034a27841b48aed0d1e14e445789128053034c00a82ad014e192c014865b007623dc39f93a9015f1b5c36d82a28077029c01d864b0232040400a8037013206041618b5b18be0ecc28f80af20e9046626580ff0076029c325811901320604057411998de146440440a780760fec0e48099023220ac080803b01a60ab400a803703020e8421d8b5b16ca2d7c5ac8b5d0336332c71f8dab197a2674053934d0316084a053c09901a60e845ad8f0f055a050427d81191056040401d83fb023e118c6818d45068e0d0405382b9212a33241c3411f81a6046404c810107422d6c62f83b316ba26744158015006e060421d819b245e1e3408f418b834a066c42a860b18ae51540c6411f81a602641d08b651c7e2d6c62f8f0f023220ac0808015006e060421d81a503360504392803b26da10e40e0845f25e62784546848515da126c21f41198076034c156811911ee37c208cc0d3055a00ec0a084cb003e03a404c80d307422d744ce8b59197a2d7c6d58b651c7e2d6c392801500760ab408c8439032201e409d89e10316047c0b7828b10aa084a0c5c0150132034c1d08b651c7e06445ac8cbd16b630ec0c08037055a0dd421d41418132034c1d08b5d133a2d7c6d58b5b19961c940c08015006e00ec160885b028e075c0c5403b81a60ab404c8141055200ea156c0bb13b900ee00a82792a0a23dc325873f27521b5c36d82a30076196a151c63b055e35bc22b82a28553050400a80d3013209e447b866105520fac4ee84fb215e3fca154c09901763fcc09583fc84f3040400a803703020b920a0c3f502823bb413c88f682830fd40a081c991ee27420a0c015010a11c40698099006e06041d08725178a2d6c5b28b5d18be38fc740899d0896132c07f8419036a063409d814113c22bb429c812d02de526414540219056332c01082a9029b20ac78780210712098c1c9879b286d00864158f0f18be098c1c2814d081207240cd80208317185c30c819b20c648ba069c09901a60054156866107ca11346b489dd010a11c4415812b01fe050c0c58a19143630ec7878ccb199e09bc40f82fd140239cc87a444d8cc2005490384ff0e821b6c36c82b31cee266c02ec05d1a790f964d98dbc855b034c00a8099025603fc01b8b2105862d6c5b28c3b18be332c71f82ad105647a41d982fd269a09bc3f6843b0a72129c067896a855b26cc1fa92091dda03fc77a42a5836e39f2069c099002a26cc1f295050cc23fcc0a28e2913ba0a940428d2b14320fd4787810110563f7413180d31076507a069c47114362a0410d8ccf1ce6101c50b8cef01a60ab46c78b2f0d6e2e4a1f2c015030238a4265810107c9112e01b80850449112601b822288630f9c4514173886205cc20a82d12851110644c88950f961f5c41f877c887f0e1418a80d106c510ee3ad8c61024910c644c88950fae0b42217c27f165d0f1e09a81452a321cf432483c6885755fc20a8899112a1f5c934441582e6058462b40998132133a203c7df229d0fde1a78384848f25447ae412998be04b204cc0ff0252101c12383f70252026433084150e16481a20ac129048e02643309113002a021423883f701fe050c8038a171436287c6778ccf150239cc10d8415283e20ec43082390f0e106459781ef17b6315c49f816d06a22d0a20cc1b90d6e089220ac73d265d026600a808508e203fc3f28391032a513450d8a1f05e2333c5408ba3112605cc0af81611f0e315c11286b70131104621b8ddc87ef04a407f83f7080f05dc1f2801487ef0fdc05d812901fe00544a883c11dea287c5d191c70cc2444c1fe86eb1fe10ff607f8ef5142e33bc764808508e2286c540821b028e216c7028a1918be30ec1b393db042209cc3ef81b720bd0fde094824702ee03fc00a83ef806e0b921f2c08518e9091e1f289710cc2) (ReplayFast.packedGroup 6 0x1b4695882b0cc2192c03c80271faa3bd203cc493078a13ec00f80411c320f3408a406d8002015409589bf1a561984013875b16b630ec62f8ccb025a50bc13987ed040e259429c922b1f7d01560008055013201b400a8117025602149a081950f9e1f6c50c8a1f18be2e8c09288950ffa26bc1c884ff230202ac1ee8b8080db005402a8117025600040368079112a020c44c4079822e0f0c0958b9b174a2e8c62f80ab1c7e334c09281910c12391c167406d8002015404c874900da20ec08b812b135e13fc705893512c2020c5cf406d822e04ac006889517362e9462f8ccb1c7e04940c88195019601e403689d5139a2c2c57185bb0ef2200471385388133029c00a408381321ea404140998ffa02648f940a780aa045c09580a7010a4d040ca87cf0fb6286450f8c3b18be2e8c6538125112a1ff44ed8bd9128610ca053c1170256000405880a7028a03ec7658845064a03bc0948a18814f02c441d8055022e00040639341064a01ac09a8143014d031e0588055022e04ac00087a9018e00dc21d87fd0105031e3d489af1076045c09586c50c921cf43b580830db2210427e8e0a8163000402a8117112a2e9471f8fab0322065476584a12a3201ac053c3e309fa44bc1ea8041095a10a426c405580aa0052041c0ef0fde04b43c581c080ab015408b8001010621241e1833129e62e941358e3f20a1020e02a81170256020c62f8125025a16ac0538085032a32cc50f8b5f1746225441d83b9016200dc61940b18e7e192431d40a78a3e00040538a1f1746225444c8843107a03ba053c00103220654065806b28c60c8c053408380aa045c095800114322e6c0c88195112a22640428843109620f4a3180ef018e04b458d8a5904dd015600a811700aa045c095808318be04b428f8c3b0002034c421883d026e02149a081f90f1a0744362864915d6167c2d480030ad202c400880d4826f147c00080ef11324d045d1806b19a645ec05340ef8f1a1fba069c1170256020c62f812d0a3e000444a8ba5174638fc669819522f601ac053c6491fc102665f38b170249020e000812b16b645ec3628a1909ae065403580850926271c1f1912f075238ea014c5bb0007000c01440639086170c1469362805303bc29c400b88f24862000c11f01a6018c0058015013200a408b80012ac6431c0c88195026e01e4a2a800713aa10ac5788b0b17362e8c62f80830eee1de42b085bb024a06f46ac8e7b0d562364397869c810700a406980630002065400a8191026e51542158b9b1996317c787956300f227345718099022e0c5409c8083014d04e60318029002a0004ab1819500f2064409b89cd15c6034ca2a842b1736317c04c81171fae0c52053c117100a0e1426540838256029c096400180c600a406980150132045c50c8a171436287c61d8f0f18be35345d18899112a55fc21587d7107a170c5758001000604dc18a80cf01a2020c1c281e1099607b4597400180521f5c031800b002a026408b8af7161e03540008561027206f47158d5903c21aac3978b28827316ec09240d595d62c3c2dd831481a7047c03180150052026406986d301aa0f1c0c840d58132002c014801500c6034c0c5812b0e7a192408b8a19143e317c5d18125113222542d587fd0f961f5c1e9883b0c7618d48c08b0f0ad205ec05e85ba81a7045c0c080370426072463a8cc116ca01e41e98e3f074d018e08f8062814f24dc0ce895b13c2029a031c01500c60264095800b01a600a408b814102ea06440ca8139026a01e403686490e7e085444a800d17362e7462f8ccb133a04942d580cb0c7635bca3194550ace220c3f883d301a9085639f86491076212c31e83e309f618142b483d71a8a08020bac117143232cc50f8c5f16be2e8c0928213112a16ac324873f0c01050604c8029002a018c095800b022e13fc0a08191026a04e4324946d0db6481a09cc191006e04e421d80cb28c5050627f812b022e28646598a1f18be2d7c5d18125042622542d586490da6154c8d44063813208540c0800b0e7e094c88e801501a600a408b822b054622545cd8ba51e1e38fc0ba8135028251b415785c91f2e13dc28a8dfd0402018c212417584a61cfc0c7806b0a2651b47e58175040211e422d84cb0a364bba115c099042a060400586eb0c92481a10ac02901a6002c10a82a30132045c1158894854720ec42583e31eb643ea115c00b002a0264014811717362e945d18c5f1c7e334c0928191042616ac09a8140842b002c00a80d3013200a408b84ff0316084c09c8b5b07c605e443f84cb1b523c3c8ce8c5b0401072608b8037042610ec5af87fd22ad062e369911c80771cc446b8557007626120b9d0a50e4e361209dcbbd17b6045c0d289e115da04ec5cd8bc3111e2114301860705a222bc0b986710d6e306a0b9cbc314ba27843398e7b0d562b4414c891b11c201dc73e413b825630ec6658ca71286256c458836c81f71dec41f81450336049458d8b131c7e29646c09563031a072426180790ac62bc40038abd01df090c0f6401d840e14e2005c01501a6026401481170016051400e833b10921cc403c806d06622e945cc8b9d1c7e360465e899d01f60644a9c835f01de066c4f083d315f24904ab888d70aae00ee49c8ea709ce263200ec11700760f0c115801d07c604ac8f2403b81de040407f83ed23ca)) (q (ReplayFast.packedGroup 6 0x11c435f87e90112286450d800f19962bfc2028e63282203f206ac0cb000200bc03788f701ca04bc6f840cb81f6005400080cb0fd2022406a92fd14362a049fe810121d22bfc6678a191e1e30ec35f847107360e8c73982250b16086c2768e7d04de074c74540fb81aa032c00080890fd24bf450d8a8115fe333c00a86bf08e20e6c2c5838b1ce6089419b81ab08363ce2065c06f1642035407d8101017601bc4d8801507f638a47b880cb219d03ee03780d5017626c45fd83f1002a479407f80cb0999035600a811f00de2c8406a847100021fa435f808701f60654a268a1b199e2a0457f8b93044a088c19b91051c12077420d83031fbe2894539411587d613f4437851d1a06131c2658453089e322c4cc8811211903ee06a84710002021c03783eb14ee40240a2818d142e286c6a68ccf2412000435f9225010e463c0a2873101f6138472440d580de2c8406a824700de03544b88d9d0002021c03780d512e20f9c7b88145031a285c6a6873106d601bc06a897107ce3dc40008087028a063450b8d4d1436333c07d86bf0e62349c8c78ab115fe0454a08858b03562cba08ac06f01aa0004043897107ce3dc40a2818d19661f74486843106de20ec0ea40fb80021afc0a280870e62349c8c78ab125a6526a06ac06f01aa03be53b8f5c81ab01bc065864f01a729dc88a40cb8256000435f8087028a063450c8a1b1876317c6678aff194e0adc8c78e632072031e6ee8d8f13b60a2c058c19b024901e60e993a680df000400a80870fc60f8400a807905d601ba055c7b32301021610e81dd03c2159203cc0ff00df045cab5800080bb0acc02e8e7680ab251c280404998be12a40d28158808f1b1402387390a01011e4a4840e805b09cc788812c80530a64675829e804f0f7488d4001823e005401680550052000401382e3028e011c01b8049010a33e40bb84ce8093000402a80270052011c0378cd100f1011e4d186c507b6218494a9512805b01540148001004e268c779402980aa133c00a802902ee0fbc0148015006e05dc3ad8b651c7e01540008027134600b427f83b5099a16640cb402d9f5655a2014c049002a02140008055004e00a43628195143e2e8c1df94b30156011c1e1837b02be10541428a8f016200b43a094c6805b02140ca8a17109a051c6778a19187600b43968b2f03da0914148824306c211da055c01500021b1402a8027076a133405580b183464702055c00100aa009c0148145009202140ca8a1f174652cc1df8a1b199e285c6a68a1918be3c3c61d815f00562254053883f05a2071c1428b2f151e07843968299053e127c12183630709029e0af8367194e049409681d1050a178c0d2867715d6554c0bf85388093015401380010d8a10844a4840d005201241e1815f098101264d1850318ee1c2c4b740298d8a268c2e34027814e00a40248cb316be0a0c01340498092414400a40a780aa00a43308001055a325a024c0a719662d7c0148001009201e603c8177004d012602a802900020f2405d8048814f0154014806f80020f641fd8ef5136e34ac249806f236216741a340298052015405384cf002a00dc1da884b032e1332053c02900aa0004024c6c5059900a6014800100aa005401b8ee116b630ec7878c5f099e26ec00a8177073e329c0af9473009100a600086c509ae015400a806f010a065450f8ba300520d641d2903c8053000402a84d70d8a01bc00a8085032a287c5d18029074a1332014c00100aa135c362806f002a02140ca8a1f17460efc50c8c5f187626e4266815f28ee395c5878aeb00521bac2ac4029825a00a4092406f8926551c266405580aa01bc05380b100de2c8400080ab00aa1b1486840ab814e01bc02a80ab017602c600089bf099609e43308ff2815701bc02a8001137e0ab41f5900a814f01bc02a800100f326fc1fd8d69275901be02a8001002a01e4042809904b601bc1ca8147226901be037805500f200540428099000240f412d86c5022e4d040ca8a1f17460cc409980a70e1a0d72053c7db05a22bac00a8085032a286462f8f0f142e045c0a28393070a0e2418a80d1063e180c4f081dd13e101be02a8079002a021404c8001207a096c08b8849074a2e6c5d28b991e1e317c71f8cbd00de063c24a839325520e144f089d515da2a2418a819b0c120d8c24e9248813300540c08037211d01e608b8055000201e404c83c3135e3d7204cc079002a045c02a80010316060401b875b16b62d7c62f8ce1025a02641d7878d198102664d78493002a13f41f1847d05624eb203cc0010926045c02a80791092026436289c7046a3d740a380bb066237c45cd8ba51e1e38fc0c7806b1a060e2422e929a813301e4041c015022e00dc0e14079802a045c02a800100f2212c44a8ba304b6334c10940798002005408b805507c6446c0c080370eb62d6c5af8c5f19c204b42658cc1112a51dc3d480ee80db1cec3b9405580f201b40008055025600544df8085032a286450b8cb31e1e317c6658cef16be020c04c80270cc222841f2886110560e2409689650572147ca864027802a009c3ad4099828e3c3c0368015010a015400089bf02560ab442d93731c0a198469583f504c60332041c3eb1a56228c33083a110dd01e603680550c9600044df82e318120ab413c873f1d7901b600a800100aa04ac4df83fb1ad2) (q (ReplayFast.packedGroup 6 0x400d882b002a04040158027001e3fa476f8a1918be04b40d58189056e287c5d18a1b199e021c01e889306ee46cc35481e11bc6347c10e403d802a000400d81010056009c0078fe91dbe20ac50c8c5f024a0adc78787cd24f2207c518402b803604040008015010e0264007802b137e009c00d882b0202000400a8087007a013405d8ff30c9e051c42d818f00e2286450b8a1b1e1e33bc57f831104c63f747028ab11b1e2cbc06f81ab0d6a15342c1404d87d6446a01ec00f137e3d7405d80e48057006c0008015010e00f43f3802a807b009c00d8101000200540438099001e271c4158f5d0176212c7f993ad112a07fc5d2873f01d9009e00d882b0202000400a8087025e04ac026802700de06545428a19143630ec7878c5f199e09cc137838504c604940dc80cf094600f45908ce7049a11945238449157e07944ea403d803604bc41580010256040400a8087009a009c03781951432317c096851f017230ec13981b31e1e0e2415c803d070a0494402826f0946033c12081b90622286c57f807d049a13fc3a08a47149a0acc5b480e10cb501f600d8101105604bc00a804d004e01bc0008087032a286478783850256317c0928805187609bc25180cf04e606e4131831114362bfc50b8a851cf63f5c03e809101aa119407d40918b56193c39e84d10b7616dc588407d900a128c06791df2aa6024493782f713e901be00789af003604040008493005e0f141fd8d9d10ce546425b851d057213e4269404d801e009c4df80270256006c00a882b02020004043804d032a2a1450c8a1b18763c3c62f8a81062209bc1318385024a033c251880500de339c1268a4716d227543ea82f280df0b8405d91de809b009c00d812f001e000401783c5017601bc43840278256006c00a882b02020004043800f04c2286450f8c3b19962e8c5db401b899a132c0008015003600dc1618b651c7e0e5a00dc00f138e006c80f83f5009a132a00dc4cb002a000400d802710ba287c5d18a1b1432317c61d80bb010e003c07f80cb07ea3c9432784cd02560adc06a8ca708ca11ac6ee80c714d61f54178854d00f90356000885d1436333c04392d301fe2bfc50b8a1918be30ec0a1812b194e035432380fb80020adc6c780c701c31f5407040d58256077c1768b9304ae1aa491340cb800201461c89096804f003c4e383dd004e014480480cb099a01be0008015010e03fc0a2818d143230ec0958eb300dd014600a801b00a211ac232800f004e03fc00080871db2286450d8a1f1876317c5408ba3099a00043f380ff02560adc08b8ca7024a04b44498ddd1b1e06243fe8a6b0efa1ed4a914051801e009c07f89c707ba000400a808700a240240a2818d1436333c96980cb00de1332065c9c71de501be00080ff002a021c0a2818d1432317c09582b703aa20ec6894051801e009c026c01b002a133400080ff1db2287c5d183648037003c4e3801b1be202ec708401b86e6003e00780010d72013400d80510202065450d8aff1502032c00a806f0fd211c4882945d0c1e0b9c1d181ab020501be00780010d7201340288101032a32cc5af82c3019601bc2ec40cd825e133a026c001010e005200dc001001e1ae4065806f002a021c0288101003641443f48a1b05ce5174a268aff0d320134704844524ad0146037805101fe330a04dca5f0b11014602884cc811328dc1454051802a000400780870131003e00a800f00020144065806f13621d04050400f81aa11c400086bf0136014400781010fd20224065806f105603340948147031e286450d8f0f15022bfc4ce8fdd0265033606580010d7e026c06a800f02021fa4044826102562864541944d05da033204dc0d500de032c00780510e8221bc4d8850d133e00541f581150a3a42bc2298f9c80a303ec06a800f020200043f48089019601bc00a88f708e2014404d87170e761dc4327814710b6063c50c8a1714363c3c6778a811c0a3b2410d821102da3a2a04dc0d5002a11c407d800f020200043f48089105642cc09c814710b6063c0388a191436026c54083a282730054028801500de00043278656826f43a4a09819d0421014606a847100021afc07d800f02021fa404480cb04c2286c173944d199e014417684190446040e34c8e3481f701bc07d80d5001e040400087e90112032c00a81030d7e11c42678f9d04c210d450c8a1b15060b9ca268ccf15022bfc2a6854f0a96106491284071c3a43fc0f78a5f12760d4c0b6942a81f7032c07d800f1056035408080010fd20224037801511ee0fac27d86bf08e202e428e8d031526113c22882b902722bfc09b9105056a39dc28f909504ee09ec01e413982022a5450d838502fa063a09bc0cb0e75040e438864f0e7e05e431d83eb09f6508ca368813096903ee007882b01aa04040008089025608b41308a19143638fc7878c5f19962bfc1c98385024a280417e93b301a224e4aa991df020603ec08c4133866e141419a412993621d04327811f8e1a1dc207dc0010fd20224353854b0b11003e06a8015001e132c23880010d7e1fa404480cb01fe3b64a268a1b05da0bbc6678a8115fe463c1119225066e0e2c2c482d50d320c6a007c06f07ea032c47b8de5002a000406a808909f6402426580ff099a37fc262843508a2114ca7b8135031a003c43782dc801f000407f812b045a) (ReplayFast.packedGroup 6 0x1843f3808b212e082c5cd8ba51876332c543896512c2183c49c806901e604146288ab100ee10747894069801a09bc139818905490186000803d00de0fcc4e38b81207a13a44258015022e04ac05184931bfe12e4262873102aa10d422a845900c2223c5cd8ba51732332c6e68d81197a259414f940f05f64f34978854d1a9222f40c1406185024c1201ec117025600f43f28069109622445cd8ccb12ca2584459893900c101a6000803d0fca0054238811702560fcc02f86bf0176022c633809900d2426c45980e909b62fac03c8a59194d017e0008663012e044c05f9046807b000400a83f3014602ec331803d015a017a05dc849022e04ac35f87e3111e2e6c5cc8b9d18be332c6c08aff133a075c4b090e504ea0e6c49c835b0cf24ab205cc00107e6271c80f40b388d24262054c0f318a101be00089c70d8a198ca6440618002045c42584e9002a018423887e5112201bc5d28b99023a3a0465e86bf0116106445b807080c3045c42584e9002a018435f87e3111e2e945ce8dcd15fe0e6c05181550e623922051c0010ca240ec821904080c300041f9808f015a198c02fd03b0362290c823806100be0004056834305b60c5a04cc00102d619440d640978002198c92340878002198c826407d825645ec5af89ef16ca3a045ac8729011601345c9829a80f3000400a847107e6045c3f2806f023a05ac32886bf011606b40d780651d82411c02d8071111e20ec7b44071974a3a045c98ab280df045c3988849111e2e645ce8cbd133a26344c588b711b624dc07193d280d300043f2801508e20fcc08e816b0ca21afc04581ad035e03a4823823100b2147c1eb83cf229a20ec1c6888f0f4a4fb45ce404d822e022c3f3838b0b863b5a01ec001015a198c74e81b0805f20ac40f8e8b0faa0842016c1bd0ce500ae47784d2804f0e14092836700d1006e0958ca70059003e08b8ce30539000601384cf003604040008015010e003c0ca8cb316be00dc0bb875a801f003c013802b005e133c01e84ff015100f60078027137600bc7cf801b0202000400a808700560fac64b864f028e063c1fd8a191e1e0c4450d8a81007a11ac7c782bb036e05b41bf832f058a3c3201ec02b001e009c4dd802f1f3e0fac64b864f028e000400a80870036040442d807107f6063c50b8cef1c0a3b2450c8f0f062232cc6c78bb10ce623041b7402f804e133c013802b005e01340a1801b0202000400a8087007a065450c8f0f0622286c57f8a81142e33bc61d807d02da01bc3ea82f10c1e0cd419982bd06f20eb43d98ab500f21612037c01b0202000400a8087032a286c6678a1f004e315c3be89db17b201bc0e38b2f127a1aa42f184dd069a091455d406f803604040008015010e065450d8ccf143230ec6598ca70c8e01ba03ec00f004e00ac017804d0286006c0808001002a021c01e8195137628647878311142e33bc7ee807d06a20e0c15e80971f520eb427182ef269e067475c40979076214c32788a080fb006c0808001002a021c0ca8a191e1e3f747c7814314362a046678a1719de32cc013800f20be01bc3ea860f06662aa415e8ba711820dbc03e87b3045101f600a801b02020004043819514362a043078a191e1e3f747c780a305cd01be0008087001e1df44ed8d8f0bc62eec24386a911d1013643781e8807b0fec867402f801e00ac01389bb003604040008015010e02ec1f5804d20120514398818d142e3534017836b05c100be4dd82668057003c01389bb003600040158f9f24020334017402b801e009c015803c80ab057c8ac8b0f07ee16ea01ec9bb0e720152015c001003600540438261143e2e8c0af8c9d0002043c00d8015010e098450c8f0f004e040400783e30926057c04b8f9c804f006c0808001002a021c0078027005626bc01e806f006e060408a8e290582065450c8a1b19663c3c62f8ccf16be098c1d9844901661d4c34a84ec80df00f4007802b135e009c00a8fe900de13fc3a08ff3113e267c129805c80df003c013802b007a01bc714804d1fd226bc00d882b0202000400a80871dbe050c50c8a1b1e1e333c1888fdd04c601f437581bd16f249bc048885901f1024662b877d165e363c3548b9280fb006c080802b004e00f4714800f009a00540008fe91dbe2864787826310563f741888a1b15fe333c50b8c5f028601bc043812d024a0d9c0c481ab034a417c07d8e7b26122e4c354825480df193c078403d803604040008015010e0264007802b135e009c000803d1fe607fc07b403d8056009c0078fe9003620ac080801500023b7c50c8a1f1e1e2e8c01e87e708020c44449807d0dd6445c1c281ff0ffe01ba03ec001003620ac00a81010056009c0078fe91dbe287c5d1803d0fce224c50c8f0f0622100450d8aff18be021c096812503561ff40379411108a07ba037c02b004e003c4d7801b002a000439e91810e1a1ecc3b7869f05cd00f600a8001003604040158027001e3fa476f8a1f1746285c6c08a1918be26bc4158f5d028600f40ff884d1c1e0bec88b87cd0dd607ea01ec00f005626bc0138f5d002a006c0808fe91dbe287c5d18a1b15fe333c50b8d4d0e7a00f437581bd0ede1a7c0a1801b004e20ac0808001002a021c007934122d645648b68de3165e2b240f0821d0446105c23a8fdf1a4e1a4c2c1403d8056003c4d780271eba))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc47186a90aa21a72024c06300ea046c0804031803e20ac00a817f0206020402480fd01da060401b803102264eb44e5818d109622545cd8ba51746317c66589f719a625843a8871d0e4225f40d186c301c500c6040804901fa0604076801f105645ec5af8ce11ada007c4158081009203f40c0801501da45ec5ad8ccb12ca00dc09f8939126e3c3c081817f1eba031c4e5849300ee022407180bd006220ec28980cf82064af46814031a2f62d6465e8b651b9a3a043948d75131a1eac3ec916d14922eb45dd824b00620c32044c0c700f203a4080843b060e477c19f82b9070d01de7ae89cb127224dc00a818122f62d9474080370206007c41584e712f635d425d84c722da12046ee806b00ee107c112408182fe005400f882b021204ac0408037027e1d6c21d893712722d6c5ae8c3b18be332c4ce87ed04de09cc15b8965019e06dc2dd8b0b16c610245b488c30fa202ca040c103002a007c07e815901021cfc089807504ca024c06b88cf28d902060818081011223dc7b84089802a007c084882b025605fc4258895001a2e6c0c481a118763c3c62f8273285a207c1c48125036e3b92040c0fd02b205fc00a801f01a6031c0b3806b04ca024c04080db01b2022426d81ad035e1afc0d341af81fa05fc4e38fed0daa35bcac0863a834f04ac00f810910561f8c11682310356223c0d38b9b173a1cbc61d899d0166264a0d6c0c7020605fc41d8d110c720c242b641a7803e20ac4478e251c59022607e8159003e059c13280d900d6031c0958109020605fc00a882b01120f3c1ea833d067221dc28e89c70fc61afc118888f0a3e2e6ca8387a4834701e41138101025a049401f8d7b024501260818159013e0404071811b00e900766658c3b03021fb413981b5036e363c5588aed1496007402440c5818a05720cfc2750245065607d80ad00c5064655a824318a1063e70482f50d6a4f4a000c0011ac505c60008170831b00041dd413d800204f20c5c0010b35023e000808e823b000408e4183800212920bfc001058d05f6000830e82f70004124417980020b7a0bac001060905be00081be82d7000427540178002005a0b4c0010739059e000935482cb00042ea41638002573a0adc001045d05660009040828f00048fa4145800253b20a1c001185105060008f84827300042ba41338002524a097c0011b1104a600091ee824f00047fe41218002412a04ac0010129046e0008164822b00040b14113800205a2088c0011a51043e000811a821b0004090410380020fe2049c001012502b600080ac8203000476740ff800232aa07ec0010ca103ee000866281f3000432640f78002199a078c0010cc903b6000865281cb000461340e3800233b2070c0010359037e00083f281bb000447d40d580023432066c00107fd032e00083e8818f00040b540c18002059a05fc00119b502ee000815a814700040cf409f80020442044c00118f10206000809e80f300040d34075800206ba031c0010361017e0d586b50b150136040807518a1010608b80b4807b00041ef805e803f007c26540318806077c21e8b8f1185007e0008015007a085c0c083f300c6007c80f89bf022e04fc619893712722d6c5af8c3b199633844f789650062223c4258849023a0104045804d0716049a018c00107e6407c4df80150f1600c48ac916d14960372018c00107e6407c4df8015042e070c08e401f8002018c01e8015042e06040188ad520fa2d7c5ac8b5d1b5627bc65e899d003e01e41cd80b3010e02243928275052502260008015007a085c031818100622b5483e8b5d133a01e404380b316b6332c0eb81690ca640ec2388f771232235c07e408780ee3ed203ed459282208347bb40798002007c01e8181002a018c0188ad520fa2d6c66581d716b232f45af8dab16ca3a0461d82170fa21fa482586530e4a216ca0a807902de0a2c4ed8a37149a01f404388db09ca3632043cddd00ee06dc241407d90b632f4a0a810d28b2030427281e5036a06dc14940799e460a840f39458803f000401e80150302018c0188ad520fa2d744ce8b5f13de2d947408b5b1996085c00f807908e2022c7bb89190b12112446d88d7009e07cc04482a080f3000427d8167209637c444d8b7a803f000427d816707e61fa4236801e80630004031803d002a085c0c08117139630cc09f8df116ba24dc23887e50061018e000803d002a085c0c08b2122f6045c5ad8b65027e30ec6658e81126e2594031807900fa212c6ba87d922b245b45d68fbf04da09cc121810518a201d40ee821c80fb000403c8063002a00f410b81811642045c09f917b16ca3a040438ed7109225ec020807d0116364a043cb210fce0c4c020c00102d637fc27a804080f3000401e8b21022e0604189808e80c7000401e8b21022e060400a917b16b6332c4b28217027e24e449b8b5d133a2d6465e8b5f19c2334c3948a0103ae22cc76180791092210c031897b023a0a840f087e308d214d455b4079822e223c71687cb121a139c9ac403d8996000401e83f3189101a63548bc6807b00041f98015007a021c05c806102d2194439f81af035a411c02b94ab0b0101863f186bf022e04ac424888f17362e645ce8ccb15fe26740eb896512c243945008939255a3b0c93784691d4e16241069458807b045c0958015007a40f4037884b09d2) (ReplayFast.packedGroup 6 0x3c3c415839301962e7457f8b991b02332c62f8c3b002a1cc406480210fce022ca0880252236042409582fd04e60df44b286870fe9009600a801b01161f9c0078849003e0cc45ce899d15fe20ac35f80b301362342010c0cb001e212400d801f06622e744ce8b99197a2e6c6658c5f1e1e30ec00a882b012e00c4074812b00de329c50083672552020401087e51c5600ec17a8b3880370054007801f1056040c00d81810e4a00dc3a88b5b16be2d6462f8ccb1b5632f40128b21006a01844b288ad00ee124c1e289bf1bb630044954077803e20ac0c08961126e2594007885b0e4a4d34459807b1162041c9378e2d00ee186203dc00f10b61c940c0801f10560ecc15b8189035638b411d807789ca054c1494061801e040c00d87250302005401b875116be36ac0128b21006a27bc5ad8ccb18be30ec5ae8b59003e20ac06084fb12c2259449b893900b63d744df934d11623b0c9378061044e01ac73182aa80c32674007801f105601843e8827500fa0952030c2a103f608dc0f18b2880b704248f4827304de049420f8241034a339c1268435148e34bc6e4403581e202b40728075026a0304088885b006a416c30c405982123efc1394025801e020c00dc103003603dc91b401b801e016c42d801b0206005400f882b06622e6c7878c5f1996018402c8493138e3f4c0b5810902563e5c1c4800d12ca0df4209802503560b4c8d088c280c3040c41580ad032a014c07481110022043c019812b225e0e249a6800d12ca280420e82d325ca14e202dc01b02060054060826b09f6014c02c80f711ee187403a8ddb090a024c07182591b91016635f800f003e20ac42487e3111e2e6c5cc8b9d1e1e332c57f899d04ea01f41cd80b3010e3a940de802d27a629bc4f08d8f047a03d41a982d3070d014e07d80ad00e9006e0818015001e007c41587310036005c077911b0062212435f87e3111e2e6c5cc8b9d1996360457f899d04ea01f41cd80b31d4a06f4016836913c201260a586168037012400d80f7159d006e007815509d2216c00f81090e6220ac1988d65214e2e6c2238c3b1e1e317c00d83888093012407b80d28093007c084882b002a04ac00787310206212402480610926271c28e84db1ece13bc5ef8413085a24dc49c80591876317c665942d04e647a41be89650d0e3efc9378e7b174e2ebc4e68aa9139e2bbc02681510d52239c59582ff00a501665cd8bf1111e263446a93048093003c424801f021220ac00a812b020603ec056809700de01d409a80dd002200d40248c3b18be332c139812d140225949a6841f0a722b8c57589cf1f9e3aea024c00f163e416c9e6403181f6025c0a2810f01b9004e49b88b1264a48ba007c00f01da004c0c080770062007c4158015164200dc0b780cd025e044c04587e901c201240a380e9021e016402d8231253e06ac4318089024a2c6c62f8a9b04c601ea044c4710b56109c3a88b65150e04da03dca7f16b643a44b4400f8062007c009818100ee20ac00a803702de1f9c64e808b17362e945ce8ba319962a1c57f8cd303e2162c3a881ab0e42003c30793d312c1003e0098181002a00dc018801f105601dc0b78c9d1746334c3a8808b0fce2e7457f858b03563c9c5d7871d07162e9454381f11736332c00784fb135605d44e58db6801f00c400980770e52003c3f3816e802701dc009808901fa005432b816e802700c400f801301fa01dc415801502de1f9c03d8c9d0116212c5cd8ba5173a2a1c57f899d013211c446886bf05f23ccc1d194b50b164e7c0ce81228133271c7f94091829e3502044c0fd137a3fba040c385024a0344aa9401380ee03f4018801f10560054047808b0102033447b812f114e402409c847109d2004c0448f0f1996340c21a80910dd606f43b8871d0c6638b40708bf901d22a1c7ee802e8123340c21a80150d7e1fa400f882b12c2259475282ab126e3b0c39781e10aa20bc434e87bc811313a435f87e908e2022c53f8a9f15fa2f0c19a839b0b123ddc7d481491bc1020600a8031011e022c00f882b0fce32745cd8ba51e1e332c54389f703e201ec274884b0c1e082c1c98f2d050e0e141d582bf01ea3ad49cf81cb21c901ee018801f105632745ce899d15fe2e945438b9b0fce0054045807701fa032c04c911b0092027c080847110661afc17c8f77028200fc19a94b51bc20d5c0ce807a80ef0224076807702260204095801f021200c44158015006e0334097875b027e038403a847116b62d945ae8937127201ac1328c3b18be332c740899d245e088c05e91e90766081c6c987d32b750226018801f00ee02040958015006e1d6c0cb8b5b0afe022203bc08100ee2c82040c01f00620204048873f022603f400a80cd1c7a038403a826501b602dc2ca8d6e81230204095801f021200c44158015011e033447b812f011640243f486bf08e2319c755806518d63a82044c12b003e04244158f0f18be332c1c2812505fa24e48ef408180ee00c400f812b021220ac00a808110c6212c44a800d17362e747878c5f19960e4c1319221103e04944b285bb0d062c2c5888b6308124e84a1d82d88103044c07e84fb019651b4070807501ae099203bc031003e04ac084882b002a023c0458c9d150a2e6c5d28ba318763c3c62f8ccb1d0209cca168ca704c64aa4092896521ca1a1c73d8faf0122)) (q (ReplayFast.packedGroup 6 0x18c06680f70069018e0328109004a0554274885b0e6200340af87e7212e429c6b28b9b173a0bb41788f0f15fe3e3c0314087801e003407d870b1391020e0658f9b00f726ec0fb407586a205b41c24065801a00940078015025e01943f3806f00e200dc10c84ce80e326ec07e90ec80cb003c00689bb025e00540b7811d010600dc0bb815f004a04240078219032e1d6c3e787db039e20f45ad83b518763c3c62f8ca70101013e09a807880770584058400d801e133c006803b1642005401b802508e205dc03287e9011641f45b28b5f16ba3a044f7899d089210642c48f330166013c71a40658076033400789b501a900ee00a800d006e01bc0128471001e1f940af8899174a2e745438aff133a3ddc48d806501160e2c0f8803b2379019600a806f001a00dc01287e5043211c40af8899173a267448c8f771746334c5cc8d81174a2a1c007816f1092076439283b504fe10bc1d18e310c22066c1b4807f1bad01860708075016e0992006c00d01ee033400789511a55003600784cf004a1f9400a847100de057c007800d076a212c4488b9d133a3ddc5d28a8707462bfc5cd8c5f1e1e04247ee8f8f00ca022c35f839b288608443078f2d00c201ea032c02500de057c3f2800f001a0ed4425889112a200541e080650e7602fa032c06f021200943f2801508e22e744ce8f771736317c0af891b1232021c46b812d024a1a0c3cb81ee801b003c267806f02be00943f2801508e20424006808b0d7e3274541806517362e940438c3b1d02329c20c8070801b0094037800f12a2020c119800c810703ec876400d81f6003c4a8800d0d3e302a006c0250fca0054238806f02be22645ce899d1eee04245cd8f0f1f1e30ec5d280cb123602cc041808710920032043c0250fca00545ce899d08e2246c7bb806f02be04245cd8f0f1f1e003c0e392a914150036084815f194e00345588683165d020e5438e8101f611c4063807500d6050c20c8833017a2cb201dc1ab1415009600780250bb2020c01d884b00de00940078015020637bc4a88037032d01ee0ce880680c305840304025801e040c0128087136a01b607b8d2a804b020c01d884b004a1ca40fa806e800b001445540258206003c4a8802500de513c01d806f02be005442584e9001e01b43988155112a429c2f88d65174a2e6446b88db1b9a27dc65e829f0086262c0ee8941060229d45eb406d80de042401d815f001e254400a884b09d203f40bf889521761f8c5cd8b99173a30ec7878cbd133a3f7445b80b307120e141a8806c8077003c1f1803b00f6021e59092a480f701ec041c00f099d01f606383e300f20404183919d084a3d9a03dc06f007601ec424872503e901ee00783b5007605dc037810902be003c8bd8015006e2d6c21d8c3b1e1e317c653812d1f3a09cc21a91df1e220e1a03bc1090c8d01be00784cc80db04244c981c705922aca033c109132607ac0e389db165e0d54558403b801e00ea024c1a50091018e6c78ab1177e0134a0888ea80c32ac42048b2f17ae06ac0e38cd502b901660d2923f0296019a01dc3e312a200946568208804f009c0968a8903562afa012c9510a3a11e47ce401f90563c3c62f8263101e009a00ec1190669006e1f18129013e0404071811500e9004e415818112ca042402c82070765003e007801f1056005400d801303021c9401b875116b62d7c61d8f0f18be36ac4f78063164200ec066885b003a022c036838b137e37e41c98d0302121fb4134823b0faa054c11f401d8076003c00987250302005401b875116b232f442d94150036007c03180cd16422d6c61d8b5d105603c401281090fda00741db846505da13940f388e7155900ee00980631642003c3928181002a00dc3a88b5b1996317c61d801f1056018406084fb00da26fc01d812680db003c00987250302005401b875116ba26745af89ef16b6332c5ac801b003e20ac3f4807d01663a92031c00f0106004a030c0cb001e004c3928181002a00dc3a88b5b1996317c61d801f10562c8407880c109f6009401dc2fd12ca24e402d403983420afc1854035802a005c0b480b71fea09940704013802623dc016c0f700430334695401380360054007801f105621241988b9b174a2e747878ccb150e27dc57f8021072600ec00987e70116504430781f1006a258401689e11b1e137c4fd403581165044415893927a60b5c35a91948027007c415801b001e21241988b9b1e1e008401d8393173a26745d28a87002a03ec00986eb037a09c423887e50071004e01a80fb0042004c36289c700d900ee07a83f68027003c424801b003e0cc45ce899d002a1f942388f77174a2a1c5cd8ccb105625844b290e5269a3a9449c80130422083ca1d40358042003c424801b003e0cc45cc8cbd0e62005c0aa9415021204ac1a2806e804b051405d81110286043c0314021801e212400d801f06622e7457f8ba5150e2e6c6658c5f002a20ac0658021004a1f9c04581f1282200d44e3911b0266042409582fd08c607ec0c78334806b005400d808b001e212400f8331173a2bfc3f39411133a20ac35f80b313ce398c468827525b200b2012c02109f60304065800f1092006c00f83311736332c62f8015105603ec04b803100ea03a409582fd0286025409689651272035c3418dc9086a0532010c01b001e212400f83311736) (q (ReplayFast.packedGroup 6 0x5f2023c007022e060466087e323aa05e201cc00d1fd100860068007092626bc1f682cb004224ac1d483490d9e02b2010c00d1711001e006802101ee001c4d89138806701fc8f6402180420052016c39918a20d4c1c24021801a001c01087410da600c442680fd005900860068007107600843698033109a1cf407e811e8067003427e80cb0a3a132c68184bb089e114cab64021801a00cc003883b00721b4c1c884fd01961474211849908a6008201ec105015100e60068007107600e4369818a807300340198007107621341f186d309fa05ac24284790962357c2568c810f8e415a01ac10902be30ec7878c5f194e0df40404033801a26b4003883b031600344d680071076213401984fd0196147460184b1095a0f42019c00d000e21344d684fd092605aa015cd45060e0802013c21d04e609b40ee81051cf90096006862a80030034060850d01c60004080810d060e4a141e7887506e1008600690f0803f003401d8942800f003400a86d3000e007c0388083008e0174045802501be03343f3815f11262e6c5d28b9d1e1e2a1c57f860f00be009c0f89411192e1d040318020804f00540458155002e04240348f8f00c5009600690d300f5007e00680070da6005400f80b90e8200b4019882b006203dc07e80fb01161f9c4498b9b174a2e747878a8715fe183c0f8941100be018c7f48021814603aa00fc015003e03dc07e80fb004a037c0658103002e04ac0104025801a007c07b811701f603f400386d3002a3fa4029812b0212009404587e7112600845cd8b9d18763c3c62f8aff194e50440134025801a1b4c00380531fd2042400a812b003e03dc08b80fb01fa124c0b584db09fa13e42798d1d02aa10b42148c6b0056224c1448b9b174a2e6461d8f0f18be27dc6c0820504e650b440f812d07620bec63e82ff0095007e0068007002a445c375803d003e037c06680cb02061c34010c08b0fce20ac4498ba5150e07c43078b9b18762e745cc8109004a31ac8cd826f13262ac42a88190803f003401e8007222e1bac36980151fd2012400f8053105604240308035150a04d439e812f0ee61f9c36c8039112600845d284db13ee3ea2029c00d17023fec6f54021801a1b4c28e892312a5007e006803d002a012404580071fd2445c37586d309fa40f4010851d1056042403087e7180604d4063889300d2126c5cd8ba5003e30ec54382f3244d012600680071fd200f4369801522c2124c02c882b021205ac27e84f909e634742168429009205540b4806b01c602f40158e0f00d22e7457f8739001a445c37586d3002a1dcc34f819f046100ae006802b2609012600686d3092605ac68e842909f213f40c5887909a500f600680070da61b147c040078092001c006803d0e821b4c0508014807b03ec01e4049800e0174032805301ee03ec00a808b0d7e1f8c23884cf099a3e74084815f150610d44498ff917362e945ce8c3b1e1e3a0457f83851ce6012202ec00d0206433a029c007007901267318066807b1c2c0364007801a01943698015000e1d0405f802d01ee03ec08b87e3111e2e945ce8a8715fe2674018803308e2022c9f189192822398c30792968067003427f87410da600540b5848508f212bc07f4031801a13fc09980c1056a108c22895ac805b003427f87410da60054903800d0db61b64005c05d197d001e00686d3005a003403286d3002a045c00580fb0d7e1f8c4478b9d15fe267413a8007002e3d74238808b1cc6340c21a88d10bfa0c0c4f18bbe800f00543f186bf022e223c5ce8aff04ea0e6c5cc8d811736317c095800702aa00ca005c11700ca005400586bf0fc6223c5cd8b99173a317c6c08aff073609d4018801702aa04ac019c2fb04aa03cc4f08c7d02461a243394031801a005400586bf00ca1f8c08b888f173a2bfc1cd8b991b022e6c78786d3000e1c347ae84cb1a061dc404584350e3a16240648a5f11a1001e00680150d7e045c3f1888f173a267406584fd0a3a118c48c88d5123622cc6368aff04ea0e6c5cc8d81174a3a045cd8ccb1e1e04ac4b08935197e1c74024800718a22ed45ed8a6d0062022c5c9920e80630034708848505a6042424d862f070d002e032800b002e032c018400b801a01b408b8065002a04ac00584710fca223c5cd8ba51876317c543803302aa0e8c01e8109285a47a4092836718a204ea01ec00d01be1b4c6f586d50db232646ff4033801a1b4c00a84fd019642bc01e400b801a01b436981031c2202b40ca805302d2037427e803302d6002c24284b1001a1b5465f8e0b0f7e23e2036c00d23c5019600686d30e7a03f43b8870b001a03f4369873d0ee60054174800d0da603f439e8771002a023c08980ae80b3040c0364025836a0b12007c54b0d421622006c065001a003c00a89bb00b2060c4248025006e01bc0cb84ce80df037c80f4025801e00344dd8059030600941da8065002a02e464b815f074a03ec5cd8ba5173a022c3f38f0f150e2bfca08860f03e2017c267806382123f745594059802a019402c8037164201bc031801680df01645908015006e003c00689bb024e018e0bb806510921cc43ac8b5f1b5601245ac8cbd19c22d946e68e81001a00941899183038a0efc0b0828516662ed4153807f22150166032800f001a020c0aa84e910b6005c3988015004a01bc2f8808700b2) (ReplayFast.packedGroup 6 0x84084817702be000c01b875b16b6317c0968c3b194e01dc5ae899d16be33845b28dcd087600140bf872700760694009888f0c16007c00c8e490c7e350c48d84430f2e104200fc007001a00140bf80370042057c0018177021210ec3ad8b5f19c22d6c62f803b034a004c447860b108a1c9c0968c3b194e01dc5b28dcd1d02427c693863f1b1e39240c9877c8027001c010810902ee057c00180370eb62d6c62f812d1876329c03b8b651d021f5c3e583d313b62bac6ee846903be427c10f801928c90016003800d004204240bb815f000600dc3ad8b5b18be04b461d8ca700ee2d744ce8b5f19c22d947408ccb0fc606246ba8203107604f417e942d12862f5c20489d508d20012001c0350082000c00b816e8007001c02080210026057c01b81770212073c63580030ea62d945af8e8119c2224c021834f06a2074414280c30bc5000e0038021002601040af8177021231ac0e780350006224c5cd8ba518763c3c62f8e8113ee04b4092801f008a01cc6d2827c808b001c3918021021205dc01b85e3159a06e4339401f800e00840bb80770e460424635877b0ef20d440ce8319070601140f6831d008d000e003800d0e461c9c01080130082057c0bb810918d6073c01a87cf0fb6007c3be81d116662c3c5758bb511d2013409681250b760d3c00185b514aa363c54b8f8e809b001c0bb802116362c5c52c848700ee363a00fc021003e0102023c2910755011600387230e4e00dc5c985e315622be4339855f030e23346284043800e00840bb810918d600dc7408a9b13ee0e0c18f832906560eb40a4909e8083001c0068035135e00840af812702ee04240208b5b18be04942d5804301f2031c43f93e08087001c00689af024e05dc010815f021201045ad8c5f1876329c5af8ce11e1e004c01d8043112621149548007004204240bb815f0101010e0068007135e049c0bb802102be04240208b5b18be04940d2803b16ca3a047878c3b006a004c3e787db014e030c0e84041800e00344d7812702ee032c01b875318661c743938c11018e01047b24035800e0084009815f006e1f9c0458043006a0114025804716ca2d7c7408a8719c227bc0f88893071616242c588472366378c57b8fdf0109012e1418006808f001c02287e7011600dc0108eab02be1d4ca4a8047046206ac1bb867311262e947408a8713ee07c42768d8f043a0a5411c4047800e01143f3808b006a00dc0108eab02be03d40838047112621041bb858b071e2c142dd8a8713ee2c2c0f8840913aa13741a68090808f001c010810701ea022c01b8ba5173a3a045438aff03e2017c2c584ed1cf60872022c0070fce022c01b80211d56057c0bb81091506073c1188c6b112606ac5588ba319a652545974035806a005a021c007001a004c04587e7004226bc0af80370196049c0bb81090a1e08c40d08035018e21fc7b280410e3a1d4c5ad8b5f18be33844f78125112616243fe80aa808300344d793d51f3900d60038021021205dc0af80370e4e09a43a9401f800e04240bb807515222a646778a5704de0a4414780428027001c0108103007204240bb815f006e1d6c5ad8c3b18be332c653803502fe02b42a280a523620bf4009801f179e2e9a01ac0070042040c01c810902ee057c01b875b16b62d7c6708f0f087600d4020916b00aa0862020c007001a00840818039021205dc01b875b16b630ec6538ccb18be057c21d80c710fe3d948d882fd002620045d38bcf128500d60038021020600e4084817702be00dc3ad8b5b18be04b40d5837d08761c9c052803b034a49bc02087cd006901060038037251635d402682d0804300842664027800e05dc3ad8cc500a100860038021006e060459081170eb62d6c5b28b5f16ba317c7408ce1133a009c23887e51e6e246448d804b111e1ec44588041008a023c168843715d62eec023807f047e314429c80c4808f001c0068471006e055a022c007006e06043ad8b5d133a49d42388b5f13de2d94740808b0b1639cc30d4041800e2c8408b8181006e1d6c5af8ce10fca223c5ae899d08e224643d88b651d02012c79b8b5b18be30ec020808f05a220fc01e877d194e04b411f80190bc50106003800d0f622d94740847100961f945af89ef006e022c7398b93008234b42c44027800e060459080370eb6045c06f80210072011404780270722042a013c00700422c840c080370eb6011404780df16be338408b8027111e20ec00680e6804f001c01c8181164200dc3ad8b5f19c22d9474080270096011c0d4404b800e00dc03992f8808f001c08b8181006e011c01e81a50875011e0038181006e1d6c5b28e8116b6317c61d803d18a200ec653807f0bc60a12013c0070072060459080370eb62d7c6708b651d022d6c6658c3b022e1194235832d030a009a022cb5f19c20d92020cb5f13de0e2c3f3919504d200f41684021899a001c0c08021008e011400b8b21008205ba022c007008e00840c08b21022e0114025884d016a03e2025c00d000e2c8401b8c3316be33846d58b651b9a045c0c0825d111e1f8c3e5808f02aa1c9c190940f13b62f644a1813e808b001c0108047164200dc6198b5f19c236ac08b8181008a213405a808e808b001c5908117111e1f8c04780ad02aa1c9c0224047800e008401b804716410126006800707da21fc43d81fd23aa)))) (q (q (ReplayFast.packedGroup 5 0x60c01c851d030220ac08484631806126c25684af0962004c005871d0ea62d6c5b282691e1e317c7408a870faa00bc22481e3046d002e006800309fe002a004c00d000613fc0bd8e851b92002402b813100f1004e00680cd0006030443791108023003400380010116000c4d7806f006e057c3f380110096049c7078b9b173a317c57f85890b160e6c13a838b001e153411f80f50245004600380010fce00dc10c4001801a000c27f810300021d240898013002226cc6ed851d084656b2009c00d020626bc249851c8023001c006800300ba0604000817f022e1d24089801b0fc635d400884ff006e30cc5ad8ccb16ba267441d825f115e46cc61d82b304820ad409f826f126a00f44d0803f1a790046006800300021d2408984ff056a040c015867480030034003800300ba060408180370002004c01c8e29022e005c5cd8ba31e1e332c66987510e3a1c7c00c801b02220044003800d030225940eb8961116622c45978bdb14da0b4c1c0834d0c5d006e006810309fe0acc12780e304f601e200cc0130995005e006805d002638a408b94450001004e003800d000601740c0810309fe00dc00989b31c221474084882b090a30cc24d843b027e2d6c0d2819b1876250c1378ac117b5004e003800100ba00dc4268117037500060068103000613fc06080130002428c4c780ce8027000c009800d0182040c27f89b310de04cc1ea84ad0909004e00680070006017401b82c316b6332c62f8c3b0182060427f8117027e2594009810904de129c02d4013801a030427f8b7b00920482000c00d07c6030428682b3049e09440004003800e000c590400581da2f82001c007001a008401b815f00060014009801702de1f8c05a889915f60604a288ba5173a1c8c02e8e81150e2674597847112322ef48f84013800e057c0bb815b016a02943f2817e800b001c001802102be00dc00287e505063302002c007000a000c010815f00ba06041098b5b16be332c6708013111e20ec00d817f269a0034003800304262d7c670802102be223c01b8181003e10ec3058b5b18be0ecc422883f0e4e2d744ce82d127d62bac6f18671013a006429c401f800e000c1098b5b199606040eb801f05a1006e003800d003613f406581fd02e2031c03e833d1ec9004e0038003000a01741098b651d022d6c6658c5f030200840af80370fc61f5c3e5817f015a004c1e98aeb011a007c21d83b303de14e40f080190046087200fc00714961c9c1098b651b9a008407a839902a207740144013800e000c1098b5b18be06040658021107e066c1b3817301d2013a002c0070006008401b80050fca0862002c00d000e) (ReplayFast.packedGroup 4 0x1d2401884ff006e154c0cb4009801a000c27f800b001226cc066851d1a06114499b40098016133c003800f001200dc00084710fca00440af8899173a267448d8ba5150e00cc5d18cd31736317c0c08f3711621d4438f86731ab20c9c57480f50a7227840ae80730039003e003800d001200dc00084710fca00440af8899173a267448c8ba5150e00cc57f8b9b1e1e022c0078e6304ea0cd40f8844711da2ed45de802d15550046265800b801a000c27f800b019a26cc28e80010012108c24c845308a21d1c012400b800e05dc0048001000600dc3f2875b16be33846d883b507960034003800b001200dc00084710fca05dc3ad8b5d133a246c5af8ce1052e2d6c62f8c3b000613fc06083b5022e3cdc458888f03320b440a18aeb00f203a409690ad0a71002e003800900021f940bb80370eb62d7c670829713de2d6c62f8003011607f400780271cc6017c1c580c1076a07bc070811701d20492004c00d000626bc037801102ca057c004804b024e2134009800d0012000c3a3800d135e005c0054013801a26bc0b289350026119c19840178006094a004c007001a00444d78165006e000c0378009109a065a009c00d128d00260068003135e01bc06080cb026637e460184af001100460068007000626bc03784ff000200dc0458011019a)) (q (ReplayFast.packedGroup 2 0x7c419a805f0b1224640e684470f761a5c5118bb311d9003e0048001023a022c265800d000e002c0008471000600243a484ff02260ad40ed803702ee337a005c00d000600243a484ff000226bc097806f0062057c005816f00961f9c26781631a062e6c4788ccb1ca5002e003800d001204bc00189af00de) (q (ReplayFast.packedGroup 1 0x44d980048003001c0068001001611c400180090e9213fc08982b503b600dc3f2800f02be086444c816f174a2e740458e81150e2bfc4ce82210066) (ReplayFast.packedGroup 0 0xa800d0012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok688616 : (runProg 6 (evenMask 217) (s688616,get4 s688616 0) p688616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3898 := (m.filledC 14 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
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
  intro h16 h24 h32 h40 h64 h80 h94 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u45 := (R u109 Z2276 109)
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u96 := (R Z3904 u32 32)
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s688616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u49 Z2698 49),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z562 u73 73) u107 107),Z3349,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,⟨Z1250,Z3898,Z1250,Z1250⟩,Z1988⟩,⟨⟨Z156,Z2834,Z156,Z156⟩,⟨Z715,Z3510,Z715,Z715⟩,Z1429,(R u41 Z2124 41)⟩,⟨⟨Z263,Z3055,Z263,Z263⟩,⟨(R Z960 u17 17),Z3656,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1593,(R Z2350 u45 45)⟩,⟨⟨Z350,Z3229,Z350,Z350⟩,⟨(R (R Z1117 u24 24) u30 30),Z3792,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,(R Z1839 u40 40),(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2744,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z589,Z3399,Z589,Z589⟩,(R Z1314 u30 30),Z2011⟩,⟨⟨Z180,(R (R Z2887 u116 116) u118 118),Z180,Z180⟩,⟨Z750,Z3539,Z750,Z750⟩,(R u25 Z1460 25),Z2228⟩,⟨⟨Z287,Z3084,Z287,Z287⟩,⟨Z997,Z3684,Z997,Z997⟩,Z1723,Z2388⟩,⟨⟨Z391,Z3263,Z391,Z391⟩,⟨Z1165,Z3830,Z1165,Z1165⟩,Z1866,(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2791,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z618,Z3437,Z618,Z618⟩,(R u25 Z1353 25),Z2057⟩,⟨⟨(R u1 Z199 1),(R Z2968 u57 57),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z897,Z3577,Z897,Z897⟩,(R u94 Z1535 94),Z2245⟩,⟨⟨Z307,(R (R Z3130 u45 45) u57 57),Z307,Z307⟩,⟨(R Z1037 u116 116),Z3719,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1754,Z2418⟩,⟨⟨Z476,(R u96 Z3306 96),Z476,Z476⟩,⟨Z1184,Z3858,Z1184,Z1184⟩,Z1901,(R u113 Z2613 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2815,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z676,Z3464,Z676,Z676⟩,Z1392,Z2073⟩,⟨⟨(R u65 Z233 65),Z3009,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z925,Z3620,Z925,Z925⟩,Z1569,(R u109 (R u105 Z2315 105) 109)⟩,⟨⟨Z331,(R (R Z3182 u30 30) u64 64),Z331,Z331⟩,⟨(R Z1067 u17 17),Z3762,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R Z1788 u33 33),Z2469⟩,⟨⟨Z519,Z3327,Z519,Z519⟩,⟨Z1231,Z3874,Z1231,Z1231⟩,(R Z1948 u40 40),Z2644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2718 113),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z568,Z3363,Z568,Z568⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3907,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1992⟩,⟨⟨Z160,Z2838,Z160,Z160⟩,⟨Z735,Z3521,Z735,Z735⟩,(R u96 Z1433 96),Z2143⟩,⟨⟨Z267,Z3062,Z267,Z267⟩,⟨Z969,Z3663,Z969,Z969⟩,Z1597,(R u109 Z2357 109)⟩,⟨⟨Z354,(R Z3234 u64 64),Z354,Z354⟩,⟨(R (R Z1121 u24 24) u30 30),Z3803,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,(R Z1843 u40 40),(R u49 Z2523 49)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2748,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z595,Z3417,Z595,Z595⟩,(R u94 (R u89 Z1319 89) 94),Z2017⟩,⟨⟨Z184,(R Z2891 u116 116),Z184,Z184⟩,⟨Z768,Z3553,Z768,Z768⟩,(R Z1471 u30 30),Z2232⟩,⟨⟨Z292,(R Z3099 u116 116),Z292,Z292⟩,⟨Z1004,Z3699,Z1004,Z1004⟩,Z1727,Z2392⟩,⟨⟨(R Z401 u80 80),(R u96 Z3294 96),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1169 u24 24),Z3843,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z1870 u116 116),(R u49 Z2576 49)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2795,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z640 u9 9) u45 45),Z3446,(R (R Z640 u9 9) u45 45),(R (R Z640 u9 9) u45 45)⟩,(R u25 Z1357 25),Z2061⟩,⟨⟨(R u1 Z206 1),Z2985,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z901,Z3585,Z901,Z901⟩,(R u96 (R u94 Z1539 94) 96),Z2268⟩,⟨⟨Z314,Z3135,Z314,Z314⟩,⟨(R Z1041 u116 116),Z3729,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1765,Z2428⟩,⟨⟨(R Z480 u9 9),(R u96 Z3310 96),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1190,Z3862,Z1190,Z1190⟩,(R u109 Z1912 109),(R u113 Z2617 113)⟩⟩,⟨⟨⟨Z139,Z2819,Z139,Z139⟩,⟨(R (R Z692 u16 16) u30 30),Z3491,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1404,Z2077⟩,⟨⟨Z247,(R Z3020 u57 57),Z247,Z247⟩,⟨(R Z934 u81 81),Z3637,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1573,(R u109 Z2326 109)⟩,⟨⟨Z335,(R u94 Z3194 94),Z335,Z335⟩,⟨Z1072,Z3767,Z1072,Z1072⟩,Z1798,Z2478⟩,⟨⟨Z529,Z3332,Z529,Z529⟩,⟨(R u96 Z1235 96),Z3878,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z1954,Z2648⟩⟩⟩,⟨⟨⟨⟨Z35,(R u113 Z2725 113),Z35,Z35⟩,⟨Z575,Z3380,Z575,Z575⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3911,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R Z1998 u40 40)⟩,⟨⟨Z172,(R (R Z2862 u24 24) u64 64),Z172,Z172⟩,⟨Z740,Z3527,Z740,Z740⟩,(R u96 Z1437 96),(R u41 Z2174 41)⟩,⟨⟨Z275,(R Z3073 u64 64),Z275,Z275⟩,⟨Z981,Z3670,Z981,Z981⟩,(R u96 (R u94 Z1634 94) 96),(R u109 Z2364 109)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3250,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u94 Z1138 94),Z3821,(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z1848,(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2752,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z606,Z3425,Z606,Z606⟩,(R u89 Z1323 89),Z2022⟩,⟨⟨Z188,Z2958,Z188,Z188⟩,⟨(R Z773 u80 80),Z3560,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u94 (R u89 Z1480 89) 94),Z2236⟩,⟨⟨Z298,(R Z3103 u116 116),Z298,Z298⟩,⟨(R Z1011 u24 24),Z3706,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1732,Z2402⟩,⟨⟨(R Z405 u80 80),Z3298,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1173 u24 24),Z3849,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1881,(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2802,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z647,Z3452,Z647,Z647⟩,(R u89 Z1370 89),Z2065⟩,⟨⟨(R u1 Z213 1),(R (R Z2996 u106 106) u121 121),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z906 u17 17),Z3591,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u94 Z1543 94),(R (R Z2272 u106 106) u107 107)⟩,⟨⟨Z318,Z3158,Z318,Z318⟩,⟨Z1046,Z3752,Z1046,Z1046⟩,Z1773,(R (R Z2456 u40 40) u64 64)⟩,⟨⟨Z497,Z3319,Z497,Z497⟩,⟨Z1196,Z3866,Z1196,Z1196⟩,Z1932,Z2636⟩⟩,⟨⟨⟨Z148,Z2823,Z148,Z148⟩,⟨(R Z696 u30 30),Z3498,(R Z696 u30 30),(R Z696 u30 30)⟩,Z1414,(R u41 Z2085 41)⟩,⟨⟨Z255,Z3032,Z255,Z255⟩,⟨Z943,Z3644,Z943,Z943⟩,(R u96 Z1582 96),Z2342⟩,⟨⟨Z342,Z3211,Z342,Z342⟩,⟨(R Z1093 u81 81),Z3774,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1818,(R Z2485 u80 80)⟩,⟨⟨(R Z536 u9 9),Z3336,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1240,Z3882,Z1240,Z1240⟩,Z1963,Z2681⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z585,Z3393,Z585,Z585⟩,(R u25 Z1292 25),(R Z2002 u40 40)⟩,⟨⟨Z176,(R (R (R Z2866 u24 24) u40 40) u64 64),Z176,Z176⟩,⟨(R Z746 u16 16),Z3533,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1444,(R u41 Z2185 41)⟩,⟨⟨Z283,(R Z3077 u64 64),Z283,Z283⟩,⟨Z989,Z3677,Z989,Z989⟩,(R u96 (R u94 Z1645 94) 96),Z2375⟩,⟨⟨Z383,Z3259,Z383,Z383⟩,⟨Z1160,Z3826,Z1160,Z1160⟩,Z1857,(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z614 u80 80),Z3432,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u25 Z1343 25),Z2026⟩,⟨⟨Z192,Z2963,Z192,Z192⟩,⟨Z883,Z3568,Z883,Z883⟩,(R u96 (R u94 Z1528 94) 96),Z2240⟩,⟨⟨Z303,Z3109,Z303,Z303⟩,⟨Z1018,Z3713,Z1018,Z1018⟩,(R Z1736 u33 33),(R u109 Z2411 109)⟩,⟨⟨Z472,Z3302,Z472,Z472⟩,⟨Z1178,Z3854,Z1178,Z1178⟩,(R (R Z1896 u33 33) u45 45),(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2806,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z658,Z3458,Z658,Z658⟩,(R u89 Z1380 89),Z2069⟩,⟨⟨(R u65 Z226 65),Z3005,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z921,Z3610,Z921,Z921⟩,(R u94 Z1551 94),(R u109 (R u105 Z2308 105) 109)⟩,⟨⟨Z326,Z3175,Z326,Z326⟩,⟨Z1056,Z3758,Z1056,Z1056⟩,Z1783,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z3323,(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,⟨Z1200,Z3870,Z1200,Z1200⟩,Z1943,Z2640⟩⟩,⟨⟨⟨Z152,Z2830,Z152,Z152⟩,⟨Z704,Z3505,Z704,Z704⟩,(R u96 Z1425 96),(R u41 Z2120 41)⟩,⟨⟨Z259,(R (R Z3049 u107 107) u121 121),Z259,Z259⟩,⟨Z953,Z3651,Z953,Z953⟩,(R u96 Z1586 96),Z2346⟩,⟨⟨Z346,Z3225,Z346,Z346⟩,⟨Z1102,Z3784,Z1102,Z1102⟩,Z1827,(R u49 Z2491 49)⟩,⟨⟨Z546,Z3340,Z546,Z546⟩,⟨(R u96 Z1244 96),Z3886,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z1974 u118 118),(R u49 Z2688 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u49 Z2699 49),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z564 u73 73) u107 107),Z3351,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,⟨(R u25 Z1256 25),Z3901,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1989⟩,⟨⟨Z157,Z2835,Z157,Z157⟩,⟨(R u94 Z716 94),Z3512,(R u94 Z716 94),(R u94 Z716 94)⟩,Z1430,(R u41 Z2125 41)⟩,⟨⟨Z264,Z3056,Z264,Z264⟩,⟨(R Z962 u17 17),Z3658,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1594,(R Z2351 u45 45)⟩,⟨⟨Z351,Z3231,Z351,Z351⟩,⟨(R Z1118 u24 24),Z3793,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R Z1840 u40 40),(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2745,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z590 u16 16),Z3412,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u94 (R u89 Z1315 89) 94),Z2013⟩,⟨⟨Z181,(R (R Z2888 u116 116) u118 118),Z181,Z181⟩,⟨Z761,Z3540,Z761,Z761⟩,(R u25 Z1464 25),Z2229⟩,⟨⟨Z288,Z3088,Z288,Z288⟩,⟨Z998,Z3686,Z998,Z998⟩,Z1724,Z2389⟩,⟨⟨Z392,Z3291,Z392,Z392⟩,⟨Z1166,Z3831,Z1166,Z1166⟩,(R Z1867 u116 116),(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2792,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z620,Z3439,Z620,Z620⟩,(R u25 Z1354 25),Z2058⟩,⟨⟨(R u1 Z200 1),(R Z2970 u57 57),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z898,Z3578,Z898,Z898⟩,(R u94 Z1536 94),Z2247⟩,⟨⟨Z308,(R (R Z3131 u45 45) u57 57),Z308,Z308⟩,⟨(R Z1038 u116 116),Z3722,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1757,(R u109 Z2422 109)⟩,⟨⟨Z477,Z3307,Z477,Z477⟩,⟨Z1186,Z3859,Z1186,Z1186⟩,(R u109 Z1905 109),(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2816,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z678,Z3465,Z678,Z678⟩,Z1394,Z2074⟩,⟨⟨(R u65 Z237 65),Z3016,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z928,Z3632,Z928,Z928⟩,Z1570,(R u109 (R u105 Z2319 105) 109)⟩,⟨⟨Z332,(R Z3183 u30 30),Z332,Z332⟩,⟨(R Z1068 u17 17),Z3763,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1789 u33 33),Z2472⟩,⟨⟨Z520,Z3328,Z520,Z520⟩,⟨(R u96 Z1232 96),Z3875,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z1949,Z2645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2719 113),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z569,Z3368,Z569,Z569⟩,⟨(R u89 Z1272 89),Z3908,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1993⟩,⟨⟨Z161,Z2839,Z161,Z161⟩,⟨Z736,Z3522,Z736,Z736⟩,Z1434,(R u41 Z2171 41)⟩,⟨⟨Z269,Z3066,Z269,Z269⟩,⟨Z970,Z3665,Z970,Z970⟩,Z1598,(R u109 Z2358 109)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3235 u64 64),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u94 Z1126 94),Z3806,(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R Z1844 u40 40),(R u49 Z2524 49)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2749,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z599,Z3418,Z599,Z599⟩,(R u94 (R u89 Z1320 89) 94),Z2019⟩,⟨⟨Z185,(R (R Z2892 u116 116) u118 118),Z185,Z185⟩,⟨Z769,Z3555,Z769,Z769⟩,(R u94 (R u89 Z1474 89) 94),Z2233⟩,⟨⟨Z293,(R Z3100 u116 116),Z293,Z293⟩,⟨Z1005,Z3701,Z1005,Z1005⟩,Z1728,Z2399⟩,⟨⟨Z402,Z3295,Z402,Z402⟩,⟨(R Z1170 u24 24),Z3845,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1871,(R u49 Z2577 49)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2796,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z643 u9 9) u45 45),Z3447,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,Z1366,Z2062⟩,⟨⟨(R u1 Z207 1),Z2987,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z902,Z3586,Z902,Z902⟩,(R u96 (R u94 Z1540 94) 96),Z2269⟩,⟨⟨Z315,(R u109 Z3145 109),Z315,Z315⟩,⟨Z1042,Z3745,Z1042,Z1042⟩,Z1770,(R Z2433 u107 107)⟩,⟨⟨(R Z483 u9 9),Z3311,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1192,Z3863,Z1192,Z1192⟩,Z1924,Z2633⟩⟩,⟨⟨⟨Z141,Z2820,Z141,Z141⟩,⟨(R Z693 u16 16),Z3493,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1408,Z2078⟩,⟨⟨Z249,(R Z3023 u57 57),Z249,Z249⟩,⟨Z936,Z3639,Z936,Z936⟩,(R Z1575 u32 32),Z2329⟩,⟨⟨Z336,(R u94 Z3200 94),Z336,Z336⟩,⟨Z1076,Z3769,Z1076,Z1076⟩,Z1801,Z2482⟩,⟨⟨Z530,Z3333,Z530,Z530⟩,⟨(R u96 Z1236 96),Z3879,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z1955,Z2650⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u113 Z2726 113),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z579,Z3384,Z579,Z579⟩,⟨Z1288,Z3914,Z1288,Z1288⟩,(R Z1999 u40 40)⟩,⟨⟨Z173,(R (R Z2863 u24 24) u40 40),Z173,Z173⟩,⟨Z741,Z3528,Z741,Z741⟩,(R u96 Z1438 96),(R u41 Z2181 41)⟩,⟨⟨Z276,(R Z3074 u64 64),Z276,Z276⟩,⟨(R Z985 u81 81),Z3671,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u96 (R u94 Z1636 94) 96),Z2369⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3255,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R Z1144 u118 118),Z3822,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1851,(R u49 Z2528 49)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2753,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z607,Z3427,Z607,Z607⟩,(R u89 Z1324 89),Z2023⟩,⟨⟨Z189,Z2959,Z189,Z189⟩,⟨(R Z774 u80 80),Z3561,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u89 Z1486 89),Z2237⟩,⟨⟨Z299,(R Z3104 u116 116),Z299,Z299⟩,⟨(R Z1012 u24 24),Z3708,(R Z1012 u24 24),(R Z1012 u24 24)⟩,(R Z1733 u33 33),(R Z2403 u45 45)⟩,⟨⟨Z459,(R u96 Z3299 96),Z459,Z459⟩,⟨Z1174,Z3850,Z1174,Z1174⟩,Z1887,(R u49 Z2587 49)⟩⟩,⟨⟨⟨Z113,Z2803,Z113,Z113⟩,⟨(R u109 Z648 109),Z3454,(R u109 Z648 109),(R u109 Z648 109)⟩,(R u89 Z1371 89),Z2066⟩,⟨⟨Z218,(R (R Z2997 u106 106) u121 121),Z218,Z218⟩,⟨(R Z907 u17 17),Z3595,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u94 Z1544 94),(R (R Z2273 u106 106) u107 107)⟩,⟨⟨Z319,Z3163,Z319,Z319⟩,⟨Z1050,Z3753,Z1050,Z1050⟩,Z1774,(R (R Z2457 u16 16) u40 40)⟩,⟨⟨Z499,Z3320,Z499,Z499⟩,⟨Z1197,Z3867,Z1197,Z1197⟩,Z1933,Z2637⟩⟩,⟨⟨⟨Z149,Z2827,Z149,Z149⟩,⟨(R (R Z697 u16 16) u30 30),Z3500,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,(R Z1415 u32 32),(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57)⟩,⟨⟨Z256,Z3034,Z256,Z256⟩,⟨Z944,Z3645,Z944,Z944⟩,(R u96 Z1583 96),Z2343⟩,⟨⟨Z343,Z3222,Z343,Z343⟩,⟨(R Z1094 u81 81),Z3776,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1820,(R Z2486 u80 80)⟩,⟨⟨(R Z538 u9 9),Z3337,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1241 96),Z3883,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R Z1971 u118 118),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2738,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z586 u16 16),Z3394,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u25 Z1296 25),Z2003⟩,⟨⟨Z177,Z2874,Z177,Z177⟩,⟨(R Z747 u16 16),Z3534,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1447,(R u41 Z2186 41)⟩,⟨⟨Z284,(R Z3078 u64 64),Z284,Z284⟩,⟨Z991,Z3679,Z991,Z991⟩,(R u96 (R u94 Z1647 94) 96),(R Z2381 u106 106)⟩,⟨⟨Z385,Z3260,Z385,Z385⟩,⟨Z1162,Z3827,Z1162,Z1162⟩,Z1859,(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2787,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z615,Z3433,Z615,Z615⟩,(R u25 Z1344 25),Z2027⟩,⟨⟨Z193,Z2964,Z193,Z193⟩,⟨Z894,Z3569,Z894,Z894⟩,(R u96 (R u94 Z1529 94) 96),Z2241⟩,⟨⟨Z304,Z3120,Z304,Z304⟩,⟨Z1021,Z3715,Z1021,Z1021⟩,(R Z1737 u33 33),(R u109 Z2412 109)⟩,⟨⟨Z473,(R u96 Z3303 96),Z473,Z473⟩,⟨Z1180,Z3855,Z1180,Z1180⟩,(R (R Z1897 u33 33) u45 45),(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2807,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u109 Z659 109),Z3460,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u89 Z1381 89),Z2070⟩,⟨⟨(R u65 Z227 65),Z3006,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z922,Z3611,Z922,Z922⟩,Z1553,(R u109 (R u105 Z2309 105) 109)⟩,⟨⟨Z328,(R Z3179 u64 64),Z328,Z328⟩,⟨Z1057,Z3759,Z1057,Z1057⟩,Z1784,(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨⟨Z512,Z3324,Z512,Z512⟩,⟨Z1228,Z3871,Z1228,Z1228⟩,(R Z1945 u40 40),Z2641⟩⟩,⟨⟨⟨Z153,Z2831,Z153,Z153⟩,⟨(R u94 Z705 94),Z3506,(R u94 Z705 94),(R u94 Z705 94)⟩,(R u96 Z1426 96),(R u41 Z2121 41)⟩,⟨⟨Z260,(R (R Z3051 u107 107) u121 121),Z260,Z260⟩,⟨Z954,Z3652,Z954,Z954⟩,(R u96 Z1587 96),Z2347⟩,⟨⟨Z347,Z3226,Z347,Z347⟩,⟨Z1105,Z3787,Z1105,Z1105⟩,Z1828,(R u49 Z2495 49)⟩,⟨⟨Z555,Z3341,Z555,Z555⟩,⟨(R u96 Z1245 96),Z3893,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R Z1975 u118 118),(R u49 Z2692 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u49 Z2700 49),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z565,Z3352,Z565,Z565⟩,⟨(R u25 Z1257 25),Z3902,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1990⟩,⟨⟨Z158,Z2836,Z158,Z158⟩,⟨(R Z719 u80 80),Z3514,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u96 Z1431 96),(R u41 Z2126 41)⟩,⟨⟨Z265,Z3060,Z265,Z265⟩,⟨Z967,Z3660,Z967,Z967⟩,Z1595,(R Z2352 u45 45)⟩,⟨⟨Z352,(R Z3232 u64 64),Z352,Z352⟩,⟨(R (R Z1119 u24 24) u30 30),Z3794,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,(R Z1841 u40 40),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2746,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z591 u16 16),Z3413,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u89 Z1316 89),Z2015⟩,⟨⟨Z182,(R (R Z2889 u116 116) u118 118),Z182,Z182⟩,⟨Z763,Z3542,Z763,Z763⟩,(R u25 Z1465 25),Z2230⟩,⟨⟨Z289,Z3090,Z289,Z289⟩,⟨Z999,Z3688,Z999,Z999⟩,Z1725,Z2390⟩,⟨⟨Z398,Z3292,Z398,Z398⟩,⟨Z1167,Z3832,Z1167,Z1167⟩,(R Z1868 u116 116),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z621,Z3441,Z621,Z621⟩,(R u25 Z1355 25),Z2059⟩,⟨⟨(R u1 Z201 1),(R Z2971 u57 57),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z899,Z3579,Z899,Z899⟩,(R u96 (R u94 Z1537 94) 96),Z2266⟩,⟨⟨Z309,Z3133,Z309,Z309⟩,⟨(R Z1039 u116 116),Z3724,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R (R Z1762 u97 97) u106 106),(R u109 Z2423 109)⟩,⟨⟨Z478,(R u96 Z3308 96),Z478,Z478⟩,⟨Z1187,Z3860,Z1187,Z1187⟩,(R u109 Z1906 109),(R u113 Z2615 113)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2817,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z680,Z3467,Z680,Z680⟩,Z1402,Z2075⟩,⟨⟨(R u65 Z239 65),Z3017,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z929,Z3633,Z929,Z929⟩,Z1571,(R u109 (R u105 Z2320 105) 109)⟩,⟨⟨Z333,(R (R Z3184 u30 30) u64 64),Z333,Z333⟩,⟨Z1070,Z3764,Z1070,Z1070⟩,(R Z1791 u33 33),Z2473⟩,⟨⟨Z521,Z3330,Z521,Z521⟩,⟨Z1233,Z3876,Z1233,Z1233⟩,(R Z1950 u40 40),Z2646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2720 113),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z573,Z3372,Z573,Z573⟩,⟨(R u89 Z1273 89),Z3909,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1994⟩,⟨⟨Z163,Z2840,Z163,Z163⟩,⟨Z737,Z3524,Z737,Z737⟩,Z1435,(R u41 Z2172 41)⟩,⟨⟨Z270,Z3067,Z270,Z270⟩,⟨Z971,Z3666,Z971,Z971⟩,Z1599,(R u109 Z2359 109)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z3236 u64 64),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1127,Z3808,Z1127,Z1127⟩,Z1845,(R u49 Z2525 49)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2750,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z600,Z3420,Z600,Z600⟩,(R u94 (R u89 Z1321 89) 94),Z2020⟩,⟨⟨Z186,Z2946,Z186,Z186⟩,⟨(R Z771 u80 80),Z3557,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u94 (R u89 Z1478 89) 94),Z2234⟩,⟨⟨Z294,Z3101,Z294,Z294⟩,⟨Z1009,Z3703,Z1009,Z1009⟩,Z1730,Z2400⟩,⟨⟨(R Z403 u80 80),Z3296,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1171 u24 24),Z3847,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1874,(R u49 Z2578 49)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2797,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z644 u9 9) u45 45),Z3449,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,(R u89 Z1368 89),Z2063⟩,⟨⟨(R u1 Z211 1),Z2990,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z903,Z3587,Z903,Z903⟩,(R u96 (R u94 Z1541 94) 96),(R (R Z2270 u106 106) u107 107)⟩,⟨⟨Z316,(R u109 Z3147 109),Z316,Z316⟩,⟨Z1044,Z3746,Z1044,Z1044⟩,Z1771,Z2435⟩,⟨⟨(R Z484 u9 9),Z3317,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1193,Z3864,Z1193,Z1193⟩,Z1929,Z2634⟩⟩,⟨⟨⟨Z146,Z2821,Z146,Z146⟩,⟨(R (R Z694 u16 16) u30 30),Z3495,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1409,Z2079⟩,⟨⟨Z250,(R Z3025 u57 57),Z250,Z250⟩,⟨Z941,Z3641,Z941,Z941⟩,(R Z1576 u32 32),Z2340⟩,⟨⟨Z340,(R u94 Z3203 94),Z340,Z340⟩,⟨Z1077,Z3771,Z1077,Z1077⟩,(R (R Z1815 u97 97) u107 107),(R Z2483 u80 80)⟩,⟨⟨Z531,Z3334,Z531,Z531⟩,⟨(R u96 Z1238 96),Z3880,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z1957,Z2651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z2731 u118 118),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z580,Z3385,Z580,Z580⟩,⟨(R u25 Z1290 25),Z3915,(R u25 Z1290 25),(R u25 Z1290 25)⟩,(R Z2000 u40 40)⟩,⟨⟨Z174,(R (R (R Z2864 u24 24) u40 40) u64 64),Z174,Z174⟩,⟨Z742,Z3530,Z742,Z742⟩,(R u96 Z1439 96),(R u41 Z2183 41)⟩,⟨⟨Z277,(R Z3075 u64 64),Z277,Z277⟩,⟨(R Z986 u81 81),Z3672,(R Z986 u81 81),(R Z986 u81 81)⟩,(R u96 Z1641 96),Z2370⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3256,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1148,Z3823,Z1148,Z1148⟩,Z1853,(R u49 Z2529 49)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2754,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z612 u80 80),Z3428,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1341,Z2024⟩,⟨⟨Z190,Z2960,Z190,Z190⟩,⟨(R Z775 u80 80),Z3564,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u89 Z1490 89),Z2238⟩,⟨⟨Z300,Z3105,Z300,Z300⟩,⟨(R Z1014 u24 24),Z3710,(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R Z1734 u33 33),(R Z2408 u45 45)⟩,⟨⟨Z470,(R u96 Z3300 96),Z470,Z470⟩,⟨Z1175,Z3852,Z1175,Z1175⟩,(R (R Z1892 u33 33) u45 45),(R u49 Z2588 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2804,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u109 Z653 109),Z3455,(R u109 Z653 109),(R u109 Z653 109)⟩,(R u89 Z1378 89),Z2067⟩,⟨⟨(R u65 Z221 65),Z2999,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z908 u17 17),Z3608,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u94 Z1545 94),(R u109 (R u105 Z2303 105) 109)⟩,⟨⟨Z320,Z3164,Z320,Z320⟩,⟨Z1051,Z3755,Z1051,Z1051⟩,Z1775,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨(R (R Z508 u73 73) u106 106),Z3321,(R (R Z508 u73 73) u106 106),(R (R Z508 u73 73) u106 106)⟩,⟨Z1198,Z3868,Z1198,Z1198⟩,Z1934,Z2638⟩⟩,⟨⟨⟨Z150,Z2828,Z150,Z150⟩,⟨Z702,Z3501,Z702,Z702⟩,(R Z1416 u32 32),(R u41 Z2118 41)⟩,⟨⟨Z257,Z3043,Z257,Z257⟩,⟨Z945,Z3647,Z945,Z945⟩,(R u96 Z1584 96),Z2344⟩,⟨⟨Z344,Z3223,Z344,Z344⟩,⟨Z1095,Z3778,Z1095,Z1095⟩,Z1822,(R Z2487 u80 80)⟩,⟨⟨Z543,Z3338,Z543,Z543⟩,⟨(R u96 Z1242 96),Z3884,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z1972,(R u49 Z2686 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2742,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z587 u16 16),Z3395,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u25 Z1297 25),Z2007⟩,⟨⟨Z178,Z2875,Z178,Z178⟩,⟨(R Z748 u16 16),Z3536,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u25 Z1458 25),Z2195⟩,⟨⟨Z285,Z3081,Z285,Z285⟩,⟨Z992,Z3680,Z992,Z992⟩,(R u96 (R Z1657 u80 80) 96),Z2382⟩,⟨⟨Z386,Z3261,Z386,Z386⟩,⟨Z1163,Z3828,Z1163,Z1163⟩,Z1862,Z2548⟩⟩,⟨⟨⟨Z87,Z2789,Z87,Z87⟩,⟨(R Z616 u80 80),Z3434,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u25 Z1345 25),Z2028⟩,⟨⟨Z194,Z2965,Z194,Z194⟩,⟨Z895,Z3570,Z895,Z895⟩,(R u96 (R u94 Z1530 94) 96),Z2242⟩,⟨⟨Z305,(R (R Z3126 u45 45) u57 57),Z305,Z305⟩,⟨Z1023,Z3716,Z1023,Z1023⟩,Z1750,Z2416⟩,⟨⟨Z474,Z3304,Z474,Z474⟩,⟨Z1182,Z3856,Z1182,Z1182⟩,(R u109 Z1899 109),Z2600⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2808,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u109 Z660 109),Z3462,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u89 Z1382 89),Z2071⟩,⟨⟨(R u65 Z231 65),Z3007,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z923,Z3612,Z923,Z923⟩,Z1567,(R u109 (R u105 Z2313 105) 109)⟩,⟨⟨Z329,(R (R Z3180 u30 30) u64 64),Z329,Z329⟩,⟨Z1058,Z3760,Z1058,Z1058⟩,Z1785,Z2466⟩,⟨⟨Z517,Z3325,Z517,Z517⟩,⟨(R u96 Z1229 96),Z3872,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R Z1946 u40 40),Z2642⟩⟩,⟨⟨⟨Z154,Z2832,Z154,Z154⟩,⟨(R u94 Z707 94),Z3508,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u96 Z1427 96),(R u41 Z2122 41)⟩,⟨⟨Z261,Z3052,Z261,Z261⟩,⟨Z955,Z3653,Z955,Z955⟩,(R u96 Z1588 96),Z2348⟩,⟨⟨Z348,Z3227,Z348,Z348⟩,⟨Z1114,Z3789,Z1114,Z1114⟩,Z1832,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨(R (R Z560 u73 73) u107 107),Z3343,(R (R Z560 u73 73) u107 107),(R (R Z560 u73 73) u107 107)⟩,⟨Z1246,Z3896,Z1246,Z1246⟩,(R Z1976 u118 118),(R u49 Z2693 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2705,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z567,Z3361,Z567,Z567⟩,⟨(R u25 Z1261 25),Z3903,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1991⟩,⟨⟨Z159,Z2837,Z159,Z159⟩,⟨Z724,Z3515,Z724,Z724⟩,(R u96 Z1432 96),(R u41 Z2127 41)⟩,⟨⟨Z266,Z3061,Z266,Z266⟩,⟨Z968,Z3661,Z968,Z968⟩,Z1596,(R Z2354 u45 45)⟩,⟨⟨Z353,(R Z3233 u64 64),Z353,Z353⟩,⟨(R Z1120 u30 30),Z3801,(R Z1120 u30 30),(R Z1120 u30 30)⟩,Z1842,Z2522⟩⟩,⟨⟨⟨Z61,Z2747,Z61,Z61⟩,⟨Z593,Z3415,Z593,Z593⟩,(R u89 Z1318 89),Z2016⟩,⟨⟨Z183,(R Z2890 u118 118),Z183,Z183⟩,⟨Z767,Z3543,Z767,Z767⟩,(R u25 Z1466 25),Z2231⟩,⟨⟨Z291,Z3097,Z291,Z291⟩,⟨Z1003,Z3697,Z1003,Z1003⟩,Z1726,Z2391⟩,⟨⟨(R Z400 u80 80),Z3293,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1168,Z3842,Z1168,Z1168⟩,(R Z1869 u116 116),Z2575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2794,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z626,Z3445,Z626,Z626⟩,(R u25 Z1356 25),Z2060⟩,⟨⟨(R u1 Z205 1),Z2983,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z900,Z3582,Z900,Z900⟩,(R u96 (R u94 Z1538 94) 96),Z2267⟩,⟨⟨Z310,(R u109 Z3134 109),Z310,Z310⟩,⟨(R Z1040 u116 116),Z3726,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R (R Z1763 u97 97) u106 106),(R u109 Z2424 109)⟩,⟨⟨Z479,(R u96 Z3309 96),Z479,Z479⟩,⟨Z1189,Z3861,Z1189,Z1189⟩,(R u109 Z1911 109),(R u113 Z2616 113)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z689,Z3488,Z689,Z689⟩,Z1403,Z2076⟩,⟨⟨Z244,Z3018,Z244,Z244⟩,⟨(R Z933 u81 81),Z3635,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1572,(R u109 (R u105 Z2321 105) 109)⟩,⟨⟨Z334,(R u94 Z3191 94),Z334,Z334⟩,⟨Z1071,Z3765,Z1071,Z1071⟩,Z1797,Z2475⟩,⟨⟨Z522,Z3331,Z522,Z522⟩,⟨Z1234,Z3877,Z1234,Z1234⟩,Z1951,Z2647⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u113 Z2724 113),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z574,Z3375,Z574,Z574⟩,⟨(R u89 Z1277 89),Z3910,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1995⟩,⟨⟨Z165,(R (R Z2861 u40 40) u64 64),Z165,Z165⟩,⟨Z739,Z3525,Z739,Z739⟩,Z1436,(R u41 Z2173 41)⟩,⟨⟨Z272,Z3068,Z272,Z272⟩,⟨Z979,Z3668,Z979,Z979⟩,Z1605,(R u109 Z2363 109)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3245,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u94 Z1129 94),Z3813,(R u94 Z1129 94),(R u94 Z1129 94)⟩,Z1846,(R u49 Z2526 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2751,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z601,Z3424,Z601,Z601⟩,(R u89 Z1322 89),Z2021⟩,⟨⟨Z187,Z2957,Z187,Z187⟩,⟨(R Z772 u80 80),Z3559,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u94 (R u89 Z1479 89) 94),Z2235⟩,⟨⟨Z297,(R Z3102 u116 116),Z297,Z297⟩,⟨(R Z1010 u24 24),Z3704,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1731,Z2401⟩,⟨⟨(R Z404 u80 80),(R u96 Z3297 96),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1172 u24 24),Z3848,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1875,(R u49 Z2579 49)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2801,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z646,Z3451,Z646,Z646⟩,(R u89 Z1369 89),Z2064⟩,⟨⟨(R u1 Z212 1),(R (R Z2995 u106 106) u121 121),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z904 u17 17),Z3589,(R Z904 u17 17),(R Z904 u17 17)⟩,(R u96 (R u94 Z1542 94) 96),(R (R Z2271 u106 106) u107 107)⟩,⟨⟨Z317,(R Z3153 u121 121),Z317,Z317⟩,⟨Z1045,Z3749,Z1045,Z1045⟩,Z1772,Z2436⟩,⟨⟨Z496,Z3318,Z496,Z496⟩,⟨Z1195,Z3865,Z1195,Z1195⟩,Z1931,Z2635⟩⟩,⟨⟨⟨Z147,Z2822,Z147,Z147⟩,⟨(R (R Z695 u16 16) u30 30),Z3496,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1410,Z2081⟩,⟨⟨Z251,Z3030,Z251,Z251⟩,⟨Z942,Z3642,Z942,Z942⟩,(R u96 Z1581 96),Z2341⟩,⟨⟨Z341,(R Z3205 u118 118),Z341,Z341⟩,⟨(R Z1090 u81 81),Z3773,(R Z1090 u81 81),(R Z1090 u81 81)⟩,(R (R Z1817 u97 97) u107 107),(R Z2484 u80 80)⟩,⟨⟨Z532,Z3335,Z532,Z532⟩,⟨Z1239,Z3881,Z1239,Z1239⟩,Z1959,Z2652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2736,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z581,Z3392,Z581,Z581⟩,⟨(R u25 Z1291 25),Z3916,(R u25 Z1291 25),(R u25 Z1291 25)⟩,(R Z2001 u40 40)⟩,⟨⟨Z175,(R (R (R Z2865 u24 24) u40 40) u64 64),Z175,Z175⟩,⟨(R Z745 u16 16),Z3531,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1440,(R u41 Z2184 41)⟩,⟨⟨Z282,Z3076,Z282,Z282⟩,⟨(R Z988 u81 81),Z3675,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u96 (R u94 Z1643 94) 96),Z2371⟩,⟨⟨Z382,Z3258,Z382,Z382⟩,⟨Z1159,Z3824,Z1159,Z1159⟩,Z1855,(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2757,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z613 u80 80),Z3430,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u25 Z1342 25),Z2025⟩,⟨⟨Z191,Z2962,Z191,Z191⟩,⟨Z776,Z3566,Z776,Z776⟩,(R u89 Z1491 89),Z2239⟩,⟨⟨Z302,Z3107,Z302,Z302⟩,⟨(R Z1015 u24 24),Z3712,(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R Z1735 u33 33),(R u109 Z2410 109)⟩,⟨⟨Z471,Z3301,Z471,Z471⟩,⟨Z1177,Z3853,Z1177,Z1177⟩,(R (R Z1893 u33 33) u45 45),(R u49 Z2589 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2805,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u109 Z654 109),Z3456,(R u109 Z654 109),(R u109 Z654 109)⟩,(R u89 Z1379 89),Z2068⟩,⟨⟨(R u65 Z225 65),Z3004,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z920,Z3609,Z920,Z920⟩,(R u94 Z1546 94),(R u109 (R u105 Z2307 105) 109)⟩,⟨⟨Z322,Z3166,Z322,Z322⟩,⟨Z1052,Z3756,Z1052,Z1052⟩,Z1782,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3322,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,⟨Z1199,Z3869,Z1199,Z1199⟩,Z1941,Z2639⟩⟩,⟨⟨⟨Z151,Z2829,Z151,Z151⟩,⟨(R u94 Z703 94),Z3503,(R u94 Z703 94),(R u94 Z703 94)⟩,(R Z1417 u32 32),(R u41 Z2119 41)⟩,⟨⟨Z258,(R (R Z3046 u107 107) u121 121),Z258,Z258⟩,⟨Z946,Z3649,Z946,Z946⟩,(R u96 Z1585 96),Z2345⟩,⟨⟨Z345,Z3224,Z345,Z345⟩,⟨Z1101,Z3782,Z1101,Z1101⟩,Z1826,(R u49 Z2490 49)⟩,⟨⟨Z544,Z3339,Z544,Z544⟩,⟨Z1243,Z3885,Z1243,Z1243⟩,(R Z1973 u118 118),(R u49 Z2687 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2743,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z588 u16 16),Z3397,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u25 Z1298 25),Z2009⟩,⟨⟨Z179,Z2876,Z179,Z179⟩,⟨(R Z749 u16 16),Z3538,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u25 Z1459 25),Z2223⟩,⟨⟨Z286,Z3082,Z286,Z286⟩,⟨Z993,Z3682,Z993,Z993⟩,Z1712,Z2387⟩,⟨⟨Z389,Z3262,Z389,Z389⟩,⟨Z1164,Z3829,Z1164,Z1164⟩,(R Z1865 u116 116),(R u113 Z2556 113)⟩⟩,⟨⟨⟨Z88,Z2790,Z88,Z88⟩,⟨(R Z617 u80 80),Z3436,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u25 Z1352 25),Z2029⟩,⟨⟨(R u1 Z195 1),Z2966,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z896,Z3575,Z896,Z896⟩,(R u94 Z1534 94),Z2243⟩,⟨⟨Z306,(R (R Z3128 u45 45) u57 57),Z306,Z306⟩,⟨Z1036,Z3718,Z1036,Z1036⟩,Z1751,Z2417⟩,⟨⟨Z475,(R u96 Z3305 96),Z475,Z475⟩,⟨Z1183,Z3857,Z1183,Z1183⟩,Z1900,(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z671,Z3463,Z671,Z671⟩,(R u89 Z1383 89),Z2072⟩,⟨⟨(R u65 Z232 65),Z3008,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z924,Z3613,Z924,Z924⟩,Z1568,(R u109 (R u105 Z2314 105) 109)⟩,⟨⟨Z330,(R (R Z3181 u30 30) u64 64),Z330,Z330⟩,⟨(R Z1065 u17 17),Z3761,(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R Z1786 u33 33),Z2467⟩,⟨⟨Z518,Z3326,Z518,Z518⟩,⟨Z1230,Z3873,Z1230,Z1230⟩,(R Z1947 u40 40),Z2643⟩⟩,⟨⟨⟨Z155,Z2833,Z155,Z155⟩,⟨(R u94 Z714 94),Z3509,(R u94 Z714 94),(R u94 Z714 94)⟩,Z1428,(R u41 Z2123 41)⟩,⟨⟨Z262,Z3054,Z262,Z262⟩,⟨Z956,Z3654,Z956,Z956⟩,(R u96 Z1589 96),Z2349⟩,⟨⟨Z349,Z3228,Z349,Z349⟩,⟨(R (R Z1116 u24 24) u30 30),Z3791,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,Z1833,(R u113 Z2506 113)⟩,⟨⟨(R (R Z561 u73 73) u107 107),Z3347,(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,⟨(R u96 Z1247 96),Z3897,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z1977,(R u49 Z2694 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688616 ok688616)

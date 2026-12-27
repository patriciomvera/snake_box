import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s700048 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7986798663) (lf 90117) (lf 90117)) (node (lf 101715094446217) (lf 3293463) (lf 101715094446217) (lf 101715094446217)) (lf 1532087) (lf 61028197556239)) (node (node (lf 79791760605869319544422404) (lf 1080992568731861164) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 52231030431759) (lf 3424567) (lf 52231030431759) (lf 52231030431759)) (lf 106115288703129) (lf 1744981)) (node (node (lf 1171471) (lf 2023543) (lf 1171471) (lf 1171471)) (node (lf 57728185999399) (lf 3375457) (lf 57728185999399) (lf 57728185999399)) (lf 21475369016) (lf 136904298930389)) (node (node (lf 46731190542357) (lf 208915598884980) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611185293) (lf 3391869) (lf 11611185293) (lf 11611185293)) (lf 12101532535098123534344) (lf 123710025195727))) (node (node (node (lf 10000343173) (lf 66528037642341) (lf 10000343173) (lf 10000343173)) (node (lf 50031738724379) (lf 3490077) (lf 50031738724379) (lf 50031738724379)) (lf 16443220149) (lf 122609439695047)) (node (node (lf 110512261243017) (lf 132507192090799) (lf 110512261243017) (lf 110512261243017)) (node (lf 29140078370853) (lf 3522881) (lf 29140078370853) (lf 29140078370853)) (lf 8254906427) (lf 16443416725)) (node (node (lf 43433863667727) (lf 16577781975) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716705222793) (lf 3408231) (lf 101716705222793) (lf 101716705222793)) (lf 125907840344261) (lf 6376087579)) (node (node (lf 954862087250813060) (lf 16779231454) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11142328850567594819598) (lf 1671244) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1663051) (lf 8265145767599913156766))) (node (node (node (lf 2617434119) (lf 7449960491) (lf 2617434119) (lf 2617434119)) (node (lf 981886983952629915) (lf 3309863) (lf 981886983952629915) (lf 981886983952629915)) (lf 93696104730989123407757334) (lf 114912858317001)) (node (node (lf 10403029131) (lf 202317723713640) (lf 10403029131) (lf 10403029131)) (node (lf 125905424130181) (lf 3195211) (lf 125905424130181) (lf 125905424130181)) (lf 139100906021021) (lf 14967038151)) (node (node (lf 113811198697607) (lf 13872496542763149099064) (lf 113811198697607) (lf 113811198697607)) (node (lf 10994736881380318601226) (lf 3408241) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 47833655336967) (lf 123709890977997)) (node (node (lf 100615985504407) (lf 3424517) (lf 100615985504407) (lf 100615985504407)) (lf 1071952929991475342) (lf 129206509461643) (lf 123709958062288))) (node (node (node (lf 13745036271623) (lf 16175161517) (lf 13745036271623) (lf 13745036271623)) (node (lf 121508719730837) (lf 3506477) (lf 121508719730837) (lf 121508719730837)) (lf 66524816023605) (lf 132506252353737)) (node (node (lf 86321394720901) (lf 66528305913909) (lf 86321394720901) (lf 86321394720901)) (node (lf 100617059377319) (lf 3539279) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808193998979228) (lf 53332287332377)) (node (node (lf 97316511015049) (lf 1702428286225432634) (lf 97316511015049) (lf 97316511015049)) (node (lf 164929764409380) (lf 3277175) (lf 164929764409380) (lf 164929764409380)) (lf 127007486173319) (lf 9298167940976811344076)) (node (node (lf 31337759285257) (lf 3522827) (lf 31337759285257) (lf 31337759285257)) (lf 132503030833297) (lf 112713566560397) (lf 6778560549)))) (node (node (node (node (lf 1138821) (lf 16040911047) (lf 1138821) (lf 1138821)) (node (lf 828746454143238280) (lf 3473689) (lf 828746454143238280) (lf 828746454143238280)) (lf 3825639445) (lf 12322920488879339946054)) (node (node (lf 92919001325703) (lf 1957999) (lf 92919001325703) (lf 92919001325703)) (node (lf 10551960982613777399822) (lf 3178809) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 136901614280857) (lf 7852433477)) (node (node (lf 17043571204103) (lf 65427854778423) (lf 17043571204103) (lf 17043571204103)) (node (lf 57728185999369) (lf 3490145) (lf 57728185999369) (lf 57728185999369)) (lf 12953551024) (lf 136903762026649)) (node (node (lf 46732801187861) (lf 16980599005) (lf 46732801187861) (lf 46732801187861)) (node (lf 25841409253391) (lf 3506557) (lf 25841409253391) (lf 25841409253391)) (lf 110514274869385) (lf 15101321431))) (node (node (node (lf 11074117765) (lf 66527500738601) (lf 11074117765) (lf 11074117765)) (node (lf 10404369013426366930954) (lf 3473695) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 9002857885867424645268) (lf 122609439694991)) (node (node (lf 7379454317793297612932) (lf 16175194319) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 55528894308389) (lf 3260741) (lf 55528894308389) (lf 55528894308389)) (lf 12685107371) (lf 5973401671)) (node (node (lf 113809185431691) (lf 1117028512710705334) (lf 113809185431691) (lf 113809185431691)) (node (lf 828755251310133384) (lf 3539303) (lf 828755251310133384) (lf 828755251310133384)) (lf 125907571875973) (lf 12765696389844702937114)) (node (node (lf 30238650343447) (lf 3162371) (lf 30238650343447) (lf 30238650343447)) (node (lf 131403519221931) (lf 2031736) (lf 131403519221931) (lf 131403519221931)) (lf 58829979623499) (lf 193520556818520))) (node (node (node (lf 9597689991) (lf 13355992209000575352874) (lf 9597689991) (lf 9597689991)) (node (lf 156132597514260) (lf 3424553) (lf 156132597514260) (lf 156132597514260)) (lf 12282290327) (lf 123709085573321)) (node (node (lf 11476787339) (lf 202317723713640) (lf 11476787339) (lf 11476787339)) (node (lf 1026919682631049348) (lf 3342667) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115557073053) (lf 14430036119)) (node (node (lf 7600842263877932630150) (lf 136905641107641) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102815948431499) (lf 3506545) (lf 102815948431499) (lf 102815948431499)) (lf 56630687883271) (lf 121510733389981)) (node (node (lf 118209782161559) (lf 3514795) (lf 118209782161559) (lf 118209782161559)) (lf 132503030849709) (lf 1053962173398212746) (lf 876647))) (node (node (node (lf 40133852209159) (lf 16980517093) (lf 40133852209159) (lf 40133852209159)) (node (lf 990895282651873428) (lf 3457327) (lf 990895282651873428) (lf 990895282651873428)) (lf 35737953443865) (lf 8855446076609906966728)) (node (node (lf 112710479126669) (lf 13724936101521842143284) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875314855) (lf 3277139) (lf 127005875314855) (lf 127005875314855)) (lf 35738356211743) (lf 66526963769417)) (node (node (lf 114908697043081) (lf 139105067163867) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879686315) (lf 3424633) (lf 11879686315) (lf 11879686315)) (lf 1035945575865442438) (lf 9298167940976408625308)) (node (node (lf 10330428896601853558792) (lf 3408145) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 132504104607889) (lf 114912724033677) (lf 1876133)))) (node (node (node (node (lf 1409359877) (lf 15503777959) (lf 1409359877) (lf 1409359877)) (node (lf 972878684850667656) (lf 3244315) (lf 972878684850667656) (lf 972878684850667656)) (lf 7852171285) (lf 12322920488879339913230)) (node (node (lf 92918464454789) (lf 62129856897071) (lf 92918464454789) (lf 92918464454789)) (node (lf 122606218076303) (lf 3277119) (lf 122606218076303) (lf 122606218076303)) (lf 136901614182553) (lf 14564368581)) (node (node (lf 43432789811215) (lf 13798705064517816729654) (lf 43432789811215) (lf 43432789811215)) (node (lf 10920940896786378440712) (lf 3195235) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 46734412161093) (lf 136903761928345)) (node (node (lf 99516339658901) (lf 16980353213) (lf 99516339658901) (lf 99516339658901)) (node (lf 61026049810447) (lf 1245208) (lf 61026049810447) (lf 61026049810447)) (lf 119310502109321) (lf 15101321375))) (node (node (node (lf 13221798021) (lf 62129453998121) (lf 13221798021) (lf 13221798021)) (node (lf 120407194837147) (lf 3195173) (lf 120407194837147) (lf 120407194837147)) (lf 3825655831) (lf 131405532684431)) (node (node (lf 1812062219) (lf 16040943791) (lf 1812062219) (lf 1812062219)) (node (lf 10773348923201055662084) (lf 3293511) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 16845856939) (lf 6376054807)) (node (node (lf 96217938927759) (lf 66528306077753) (lf 96217938927759) (lf 96217938927759)) (node (lf 32438747504683) (lf 3342697) (lf 32438747504683) (lf 32438747504683)) (lf 1026937276964864197) (lf 14832853147)) (node (node (lf 47832447000599) (lf 3227907) (lf 47832447000599) (lf 47832447000599)) (lf 96218744414351) (lf 12175328519691929477130) (lf 123710025212121))) (node (node (node (lf 10134610055) (lf 1925291) (lf 10134610055) (lf 10134610055)) (node (lf 156132597514260) (lf 3244331) (lf 156132597514260) (lf 156132597514260)) (lf 1515577) (lf 123709085573265)) (node (node (lf 13624500363) (lf 132507191877809) (lf 13624500363) (lf 13624500363)) (node (lf 56628003282983) (lf 3457357) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971885) (lf 53332287348809)) (node (node (lf 149534722342920) (lf 1121531563521802424) (lf 149534722342920) (lf 149534722342920)) (node (lf 129204361715851) (lf 3228021) (lf 129204361715851) (lf 129204361715851)) (lf 118211393167559) (lf 123709890928797)) (node (node (lf 819742003801809030) (lf 3424519) (lf 819742003801809030) (lf 819742003801809030)) (lf 106114751783057) (lf 182524098199620) (lf 1925351))) (node (node (node (lf 40133315338245) (lf 16980517037) (lf 40133315338245) (lf 40133315338245)) (node (lf 1302559) (lf 3195187) (lf 1302559) (lf 1302559)) (lf 94300641405253634983526424) (lf 712789)) (node (node (lf 112711552835717) (lf 136905641205973) (lf 112711552835717) (lf 112711552835717)) (node (lf 1035923583082487942) (lf 3211609) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 11732417495893935570974) (lf 103972048106303450790821912)) (node (node (lf 936828446616682632) (lf 16846250171) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103915460059277) (lf 3539321) (lf 103915460059277) (lf 103915460059277)) (lf 40136939708425) (lf 53332690001999)) (node (node (lf 10330573028832560988168) (lf 3522833) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 8855301943827497320592) (lf 13758931085) (lf 1892455)))) (node (node (node (node (lf 4630683653) (lf 62129454243881) (lf 4630683653) (lf 4630683653)) (node (lf 32437673631771) (lf 3375389) (lf 32437673631771) (lf 32437673631771)) (lf 12416622741) (lf 131405666967751)) (node (node (lf 110512261111941) (lf 13503521126143666995246) (lf 110512261111941) (lf 110512261111941)) (node (lf 122056462254230) (lf 3408193) (lf 122056462254230) (lf 122056462254230)) (lf 9150418326558640242840) (lf 16443482325)) (node (node (lf 43433863536651) (lf 16712130743) (lf 43433863536651) (lf 43433863536651)) (node (lf 101716705222823) (lf 3342691) (lf 101716705222823) (lf 101716705222823)) (lf 55530505150469) (lf 9150562459341049888920)) (node (node (lf 117110136316053) (lf 16846282975) (lf 117110136316053) (lf 117110136316053)) (node (lf 11142112669538808283150) (lf 1409068) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 936859236700815496) (lf 14967038159))) (node (node (node (lf 1543577607) (lf 108807751456828358694338600) (lf 1543577607) (lf 1543577607)) (node (lf 102815008776331) (lf 3326245) (lf 102815008776331) (lf 102815008776331)) (lf 7986470967) (lf 8781587041621250719886)) (node (node (lf 5033385995) (lf 131407143362735) (lf 5033385995) (lf 5033385995)) (node (lf 95119098552453) (lf 3424585) (lf 95119098552453) (lf 95119098552453)) (lf 106115557187741) (lf 14967054551)) (node (node (lf 113810124955787) (lf 13872496543863466164280) (lf 113810124955787) (lf 113810124955787)) (node (lf 58826892337163) (lf 3285391) (lf 58826892337163) (lf 58826892337163)) (lf 47834058006599) (lf 16846119115)) (node (node (lf 10256777044239291973655) (lf 3318163) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 1071953480082866342) (lf 113813212455051) (lf 1013431976714764496))) (node (node (node (lf 13355901063) (lf 16846250187) (lf 13355901063) (lf 13355901063)) (node (lf 121506572230805) (lf 3375405) (lf 121506572230805) (lf 121506572230805)) (lf 31339772715033) (lf 114912724066449)) (node (node (lf 112709673787531) (lf 68727597867109) (lf 112709673787531) (lf 112709673787531)) (node (lf 56628540137479) (lf 3408207) (lf 56628540137479) (lf 56628540137479)) (lf 9298023808194401697964) (lf 48934106505241)) (node (node (lf 18253750280) (lf 68727732002907) (lf 18253750280) (lf 18253750280)) (node (lf 1053944579064422538) (lf 3162487) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 118210990497927) (lf 139103053717709)) (node (node (lf 1253401) (lf 3178761) (lf 1253401) (lf 1253401)) (lf 97318390276241) (lf 14027432139) (lf 7047258181))) (node (node (node (lf 22541666230281) (lf 15369609389) (lf 22541666230281) (lf 22541666230281)) (node (lf 52228882915343) (lf 3326259) (lf 52228882915343) (lf 52228882915343)) (lf 101717107875993) (lf 1761493)) (node (node (lf 7527046280383705464964) (lf 1135043461982748884) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31338833174565) (lf 3211615) (lf 31338833174565) (lf 31338833174565)) (lf 175926223028280) (lf 136903762043081)) (node (node (lf 936845489248239752) (lf 208915598884980) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11879686309) (lf 3244411) (lf 11879686309) (lf 11879686309)) (lf 57730333745161) (lf 52232641437727)) (node (node (lf 119307280507029) (lf 3326229) (lf 119307280507029) (lf 119307280507029)) (lf 483383) (lf 52232104534087) (lf 7047274535))))) (node (node (node (node (node (lf 90119) (lf 6912794663) (lf 90119) (lf 90119)) (node (lf 119307280490633) (lf 3326231) (lf 119307280490633) (lf 119307280490633)) (lf 12483739828) (lf 61029271330887)) (node (node (lf 84122371432583) (lf 1135039063197843628) (lf 84122371432583) (lf 84122371432583)) (node (lf 10551816850382935736334) (lf 3473719) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 136902151184565) (lf 5973385285)) (node (node (lf 17043571204107) (lf 66528440279127) (lf 17043571204107) (lf 17043571204107)) (node (lf 31338833158153) (lf 3408225) (lf 31338833158153) (lf 31338833158153)) (lf 106115557171377) (lf 123709622493337)) (node (node (lf 29138736029701) (lf 25502392436) (lf 29138736029701) (lf 29138736029701)) (node (lf 6936768500368374268044) (lf 3416479) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 12101532535098123517960) (lf 15101321435))) (node (node (node (lf 11074084997) (lf 62129454227529) (lf 11074084997) (lf 11074084997)) (node (lf 32437673615371) (lf 3522845) (lf 32437673615371) (lf 32437673615371)) (lf 12148056213) (lf 131405532717255)) (node (node (lf 6198790635083801870468) (lf 16175194343) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 24741763391493) (lf 3547567) (lf 24741763391493) (lf 24741763391493)) (lf 3959775259) (lf 9003002018649834291348)) (node (node (lf 81605370723245044522893318) (lf 16577781943) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 6789194545579406164104) (lf 3424615) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 112713432342661) (lf 8255135819)) (node (node (lf 954862087519248516) (lf 16779165918) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 91277957943849737030778894) (lf 1687630) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 50033081294923) (lf 1843297))) (node (node (node (lf 4764917767) (lf 8255266891) (lf 4764917767) (lf 4764917767)) (node (lf 981886983818403978) (lf 3326247) (lf 981886983818403978) (lf 981886983818403978)) (lf 12416639143) (lf 123709085573325)) (node (node (lf 11476770955) (lf 202317723713640) (lf 11476770955) (lf 11476770955)) (node (lf 99517413499013) (lf 3244363) (lf 99517413499013) (lf 99517413499013)) (lf 106115557138605) (lf 16577716439)) (node (node (lf 113811198828687) (lf 136905775554777) (lf 113811198828687) (lf 113811198828687)) (node (lf 102816082665643) (lf 3441009) (lf 102816082665643) (lf 102816082665643)) (lf 56629748359175) (lf 139103322218715)) (node (node (lf 118208171548823) (lf 3449251) (lf 118208171548823) (lf 118208171548823)) (lf 97318524526761) (lf 1053962173398221003) (lf 123709823844560))) (node (node (node (lf 22541129293831) (lf 16980467917) (lf 22541129293831) (lf 22541129293831)) (node (lf 121508719730829) (lf 3522861) (lf 121508719730829) (lf 121508719730829)) (lf 31339638497305) (lf 123709085524113)) (node (node (lf 95117487743109) (lf 68727329300533) (lf 95117487743109) (lf 95117487743109)) (node (lf 96218610196615) (lf 3162451) (lf 96218610196615) (lf 96218610196615)) (lf 35738356244527) (lf 66526426865737)) (node (node (lf 114908697059465) (lf 16980599019) (lf 114908697059465) (lf 114908697059465)) (node (lf 20133027882) (lf 3309943) (lf 20133027882) (lf 20133027882)) (lf 963883583378350214) (lf 8265136760400524181660)) (node (node (lf 48929945329673) (lf 3211535) (lf 48929945329673) (lf 48929945329673)) (lf 106114751733905) (lf 14832738507) (lf 13134604255219358924836)))) (node (node (node (node (lf 1138823) (lf 16040911015) (lf 1138823) (lf 1138823)) (node (lf 972861642219094152) (lf 3490073) (lf 972861642219094152) (lf 972861642219094152)) (lf 7852204085) (lf 12322848423038629232654)) (node (node (lf 110511187370119) (lf 62129856929871) (lf 110511187370119) (lf 110511187370119)) (node (lf 10551960982613777367054) (lf 3277113) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 106115288604825) (lf 5704818709)) (node (node (lf 25839664226311) (lf 1684412239321022550) (lf 25839664226311) (lf 25839664226311)) (node (lf 10920724715757726105608) (lf 3514795) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12953518256) (lf 136904298930377)) (node (node (lf 10182981059645284720644) (lf 16980598973) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 61026049810471) (lf 3539325) (lf 61026049810471) (lf 61026049810471)) (lf 114912455614601) (lf 123710025162911))) (node (node (node (lf 13221601413) (lf 57731139051561) (lf 13221601413) (lf 13221601413)) (node (lf 10404369013426501148682) (lf 3490079) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 1499191) (lf 131405532717199)) (node (node (lf 7379454317793767399558) (lf 16175194287) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 55528088969221) (lf 3293509) (lf 55528088969221) (lf 55528088969221)) (lf 12685107355) (lf 5973401623)) (node (node (lf 87420906365063) (lf 2039929) (lf 87420906365063) (lf 87420906365063)) (node (lf 828759099802173576) (lf 3178857) (lf 828759099802173576) (lf 828759099802173576)) (lf 125908377247941) (lf 14967087323)) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318524477583) (lf 2064508) (lf 97318524477583) (lf 97318524477583)) (lf 50032947060747) (lf 23623114846))) (node (node (node (lf 10134560903) (lf 1958123) (lf 10134560903) (lf 10134560903)) (node (lf 156132597514260) (lf 3457321) (lf 156132597514260) (lf 156132597514260)) (lf 16577388711) (lf 132505178595529)) (node (node (lf 13624270987) (lf 24696987752) (lf 13624270987) (lf 13624270987)) (node (lf 1368103) (lf 3375437) (lf 1368103) (lf 1368103)) (lf 139101174472877) (lf 16577650839)) (node (node (lf 7600842271574514024582) (lf 136905708437720) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 129204227498123) (lf 3539313) (lf 129204227498123) (lf 129204227498123)) (lf 12027736550504854519879) (lf 139103053766813)) (node (node (lf 100615985488007) (lf 3547567) (lf 100615985488007) (lf 100615985488007)) (lf 106114751783081) (lf 1679437) (lf 194620672491620))) (node (node (node (lf 40134925950983) (lf 16175112397) (lf 40134925950983) (lf 40134925950983)) (node (lf 990895282651873420) (lf 3506479) (lf 990895282651873420) (lf 990895282651873420)) (lf 66524816023593) (lf 8265082710607389065360)) (node (node (lf 112711552868493) (lf 139104933028069) (lf 112711552868493) (lf 112711552868493)) (node (lf 127004935774343) (lf 3293523) (lf 127004935774343) (lf 127004935774343)) (lf 35738356146207) (lf 53332287234073)) (node (node (lf 114910844559501) (lf 139105067163835) (lf 114910844559501) (lf 114910844559501)) (node (lf 103915460059301) (lf 3449251) (lf 103915460059301) (lf 103915460059301)) (lf 1646665) (lf 1826911)) (node (node (lf 10330573011789929414664) (lf 3440913) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 7084346957107568115856) (lf 14832771277) (lf 16443547845)))) (node (node (node (node (lf 2483101701) (lf 1108016365720617126) (lf 2483101701) (lf 2483101701)) (node (lf 972878684850651272) (lf 3277083) (lf 972878684850651272) (lf 972878684850651272)) (lf 11363716797751741415444) (lf 131405666967755)) (node (node (lf 110510650499205) (lf 62129856700463) (lf 110510650499205) (lf 110510650499205)) (node (lf 122606218043535) (lf 3309887) (lf 122606218043535) (lf 122606218043535)) (lf 7084382990303170461848) (lf 16443449557)) (node (node (lf 43433863553039) (lf 1684411688424226870) (lf 43433863553039) (lf 43433863553039)) (node (lf 10920940896786378424328) (lf 3228003) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 55530505183301) (lf 9150593986187843240136)) (node (node (lf 117108525703317) (lf 1139548161054572732) (lf 117108525703317) (lf 117108525703317)) (node (lf 61027123585063) (lf 1277980) (lf 61027123585063) (lf 61027123585063)) (lf 119311039013001) (lf 14967070927))) (node (node (node (lf 7231862348606289805445) (lf 66527500509225) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102814874558603) (lf 3227941) (lf 102814874558603) (lf 102814874558603)) (lf 7986421815) (lf 131406606491791)) (node (node (lf 2885804043) (lf 131407411798191) (lf 2885804043) (lf 2885804043)) (node (lf 10773348927599102173188) (lf 3342663) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 16845856923) (lf 7986667591)) (node (node (lf 113810124972175) (lf 66528305946681) (lf 113810124972175) (lf 113810124972175)) (node (lf 25841543503883) (lf 3391851) (lf 25841543503883) (lf 25841543503883)) (lf 1026932878649892996) (lf 14967070923)) (node (node (lf 30238650327047) (lf 3260675) (lf 30238650327047) (lf 30238650327047)) (lf 131403384971431) (lf 12175328519692063694858) (lf 123710025212113))) (node (node (node (lf 11208351879) (lf 16846282987) (lf 11208351879) (lf 11208351879)) (node (lf 19059154964) (lf 3260715) (lf 19059154964) (lf 19059154964)) (lf 35737953558569) (lf 132505178595473)) (node (node (lf 7453250302387237781643) (lf 16174948529) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30239321546759) (lf 3490125) (lf 30239321546759) (lf 30239321546759)) (lf 139100905971869) (lf 66526963769431)) (node (node (lf 149534722342920) (lf 136905708208312) (lf 149534722342920) (lf 149534722342920)) (node (lf 1053944579064430763) (lf 3277173) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007486189767) (lf 139103322218701)) (node (node (lf 963857191877664902) (lf 3457287) (lf 963857191877664902) (lf 963857191877664902)) (lf 132504104607919) (lf 22280773706) (lf 15705358564))) (node (node (node (lf 22541666164741) (lf 16174915757) (lf 22541666164741) (lf 22541666164741)) (node (lf 34636696870935) (lf 3227955) (lf 34636696870935) (lf 34636696870935)) (lf 106115288719529) (lf 745557)) (node (node (lf 112711552966797) (lf 136905641205941) (lf 112711552966797) (lf 112711552966797)) (node (lf 1035927981128999046) (lf 3293529) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 11732412989545260630046) (lf 123709622509769)) (node (node (lf 7674638247921714299016) (lf 16846119099) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12684992683) (lf 3162491) (lf 12684992683) (lf 12684992683)) (lf 57730333745221) (lf 53332690001951)) (node (node (lf 10330573028832560971784) (lf 3178773) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 8855301943827363070096) (lf 14832738445) (lf 7449944167)))) (node (node (node (node (lf 4630814725) (lf 66527500755017) (lf 4630814725) (lf 4630814725)) (node (lf 50029859676187) (lf 3391773) (lf 50029859676187) (lf 50029859676187)) (lf 16443187381) (lf 114912858267791)) (node (node (lf 92919001391241) (lf 13503516619794991923246) (lf 92919001391241) (lf 92919001391241)) (node (lf 122056462254222) (lf 3440961) (lf 122056462254222) (lf 122056462254222)) (lf 1531963) (lf 14832803989)) (node (node (lf 25840603750407) (lf 136905775440087) (lf 25840603750407) (lf 25840603750407)) (node (lf 97318121824393) (lf 3391845) (lf 97318121824393) (lf 97318121824393)) (lf 11953940565910847266820) (lf 1794139)) (node (node (lf 99516339626117) (lf 16577847519) (lf 99516339626117) (lf 99516339626117)) (node (lf 11142328850567594852390) (lf 1425454) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 972888033719779464) (lf 122609976598687))) (node (node (node (lf 4764803079) (lf 1925227) (lf 4764803079) (lf 4764803079)) (node (lf 120407194820747) (lf 3162407) (lf 120407194820747) (lf 120407194820747)) (lf 3691307031) (lf 8781650092566125297806)) (node (node (lf 5033517067) (lf 16040714415) (lf 5033517067) (lf 5033517067)) (node (lf 125905692598437) (lf 3457353) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472891) (lf 14564384967)) (node (node (lf 113811198697611) (lf 13872496543863466033208) (lf 113811198697611) (lf 113811198697611)) (node (lf 32438747488267) (lf 3309935) (lf 32438747488267) (lf 32438747488267)) (lf 56630151028807) (lf 14698504347)) (node (node (lf 10256777044238889312262) (lf 3326211) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 8781442908838841073806) (lf 120410282221707) (lf 1013431976714764496))) (node (node (node (lf 13356032135) (lf 16846250155) (lf 13356032135) (lf 13356032135)) (node (lf 103914386186381) (lf 3391789) (lf 103914386186381) (lf 103914386186381)) (lf 66524279136297) (lf 132506252353741)) (node (node (lf 95118293049483) (lf 68727597867093) (lf 95118293049483) (lf 95118293049483)) (node (lf 10847144912193109426215) (lf 3440975) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 9298023808194401697948) (lf 66526426882073)) (node (node (lf 79724190736521) (lf 68727732002875) (lf 79724190736521) (lf 79724190736521)) (node (lf 1417261) (lf 3211639) (lf 1417261) (lf 1417261)) (lf 127007083520135) (lf 121510330736797)) (node (node (lf 13745439023113) (lf 3293449) (lf 13745439023113) (lf 13745439023113)) (lf 132503030833321) (lf 114912724082829) (lf 7047258149))) (node (node (node (lf 40133852274697) (lf 16980222125) (lf 40133852274697) (lf 40133852274697)) (node (lf 52231030431771) (lf 3522869) (lf 52231030431771) (lf 52231030431771)) (lf 136901614297257) (lf 1794261)) (node (node (lf 7527046286980976582794) (lf 1135043461982748852) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 22542605918217) (lf 3244383) (lf 22542605918217) (lf 22542605918217)) (lf 175926223028280) (lf 119311441666201)) (node (node (lf 1220629) (lf 208915598884980) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 3277179) (lf 12685025453) (lf 12685025453)) (lf 12101532535098123534404) (lf 12913153249393756520526)) (node (node (lf 101715094462601) (lf 3211543) (lf 101715094462601) (lf 101715094462601)) (lf 168229171806260) (lf 61028197556295) (lf 7986864231))))) (node (node (node (node (node (lf 141837671120900) (lf 108203214782563847118569510) (lf 141837671120900) (lf 141837671120900)) (node (lf 119309428007061) (lf 3408153) (lf 119309428007061) (lf 119309428007061)) (lf 1482805) (lf 61028197523471)) (node (node (lf 92918464454791) (lf 1135035764260307116) (lf 92918464454791) (lf 92918464454791)) (node (lf 10551960965571011592206) (lf 3506487) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 101716973658265) (lf 7852466261)) (node (node (lf 25839664226315) (lf 66528440279095) (lf 25839664226315) (lf 25839664226315)) (node (lf 57728185999397) (lf 3440993) (lf 57728185999397) (lf 57728185999397)) (lf 106115490054320) (lf 136903762026697)) (node (node (lf 29139004465157) (lf 16980599029) (lf 29139004465157) (lf 29139004465157)) (node (lf 1433647) (lf 3441021) (lf 1433647) (lf 1433647)) (lf 114912455614661) (lf 123710025195679))) (node (node (node (lf 13221568645) (lf 62129454227497) (lf 13221568645) (lf 13221568645)) (node (lf 50029859659787) (lf 3359007) (lf 50029859659787) (lf 50029859659787)) (lf 16443154597) (lf 113813078204559)) (node (node (lf 7379382255801213173892) (lf 132507192058063) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 55528357437477) (lf 3178821) (lf 55528357437477) (lf 55528357437477)) (lf 8254873643) (lf 1761367)) (node (node (lf 87420906365067) (lf 16577650871) (lf 87420906365067) (lf 87420906365067)) (node (lf 828759099802173604) (lf 3457383) (lf 828759099802173604) (lf 828759099802173604)) (lf 125908377215173) (lf 6107521051)) (node (node (lf 1237015) (lf 16510730462) (lf 1237015) (lf 1237015)) (node (lf 97318524510375) (lf 1835104) (lf 97318524510375) (lf 97318524510375)) (lf 58829174317131) (lf 193520556818520))) (node (node (node (lf 4765048839) (lf 8255266859) (lf 4765048839) (lf 4765048839)) (node (lf 981886983952621706) (lf 3375401) (lf 981886983952621706) (lf 981886983952621706)) (lf 12416639127) (lf 132505178595533)) (node (node (lf 13624254603) (lf 202317723713640) (lf 13624254603) (lf 13624254603)) (node (lf 1026919682631073957) (lf 3260747) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115557138589) (lf 14967038103)) (node (node (lf 6420178585566483398790) (lf 136905775554745) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 96218878664843) (lf 3457393) (lf 96218878664843) (lf 96218878664843)) (lf 56630687948871) (lf 123709890977949)) (node (node (lf 100615582834823) (lf 3457285) (lf 100615582834823) (lf 100615582834823)) (lf 106114751783085) (lf 1053955576194228362) (lf 843877))) (node (node (node (lf 40133315338247) (lf 16980467885) (lf 40133315338247) (lf 40133315338247)) (node (lf 846763051944411276) (lf 3359023) (lf 846763051944411276) (lf 846763051944411276)) (lf 66524279119913) (lf 132505178546321)) (node (node (lf 112709673787525) (lf 68727329169461) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005338443943) (lf 3195219) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244511) (lf 48933972287513)) (node (node (lf 114910844559503) (lf 16980599003) (lf 114910844559503) (lf 114910844559503)) (node (lf 164929764409380) (lf 3342711) (lf 164929764409380) (lf 164929764409380)) (lf 1035941177416278150) (lf 9298167940976811278492)) (node (node (lf 48932092846101) (lf 3244303) (lf 48932092846101) (lf 48932092846101)) (lf 132504104607913) (lf 121509793849485) (lf 2007269)))) (node (node (node (node (lf 9262121092) (lf 16577781959) (lf 9262121092) (lf 9262121092)) (node (lf 972878684850667668) (lf 3522841) (lf 972878684850667668) (lf 972878684850667668)) (lf 3557072917) (lf 12322920480632667160590)) (node (node (lf 110512261111943) (lf 62129856929839) (lf 110512261111943) (lf 110512261111943)) (node (lf 87421577519247) (lf 3211583) (lf 87421577519247) (lf 87421577519247)) (lf 136902151184553) (lf 7852433429)) (node (node (lf 43431850270727) (lf 1684412239321022518) (lf 43431850270727) (lf 43431850270727)) (node (lf 10920940896786378440740) (lf 3539297) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 106115490054320) (lf 123709622395033)) (node (node (lf 10182981059645553156100) (lf 16980549853) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 34637770743823) (lf 3383707) (lf 34637770743823) (lf 34637770743823)) (lf 119310502125705) (lf 15101321423))) (node (node (node (lf 11074183301) (lf 66528037642313) (lf 11074183301) (lf 11074183301)) (node (lf 87421711769739) (lf 3522847) (lf 87421711769739) (lf 87421711769739)) (lf 4228325431) (lf 131406606491847)) (node (node (lf 7379454317793767399556) (lf 132507191861423) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 55528894341157) (lf 3342661) (lf 55528894341157) (lf 55528894341157)) (lf 16845873339) (lf 6376054855)) (node (node (lf 96216999387271) (lf 66528440295513) (lf 96216999387271) (lf 96216999387271)) (node (lf 828759099802157192) (lf 3211625) (lf 828759099802157192) (lf 828759099802157192)) (lf 117111747289221) (lf 14832853195)) (node (node (lf 30238247673863) (lf 3195139) (lf 30238247673863) (lf 30238247673863)) (lf 131403519221927) (lf 58829040082955) (lf 193520556818520))) (node (node (node (lf 11208302727) (lf 2056427) (lf 11208302727) (lf 11208302727)) (node (lf 156132597514260) (lf 3506473) (lf 156132597514260) (lf 156132597514260)) (lf 16577388695) (lf 114912858284177)) (node (node (lf 11476885643) (lf 16175194321) (lf 11476885643) (lf 11476885643)) (node (lf 30239724216359) (lf 3391821) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472861) (lf 9076798002144061472918)) (node (node (lf 1187857) (lf 136905708437688) (lf 1187857) (lf 1187857)) (node (lf 102816082649227) (lf 3178869) (lf 102816082649227) (lf 102816082649227)) (lf 12027736550504451858438) (lf 123709890928845)) (node (node (lf 118208171532423) (lf 3358983) (lf 118208171532423) (lf 118208171532423)) (lf 97318524493969) (lf 182524098199620) (lf 1892581))) (node (node (node (lf 13745036271621) (lf 16175112365) (lf 13745036271621) (lf 13745036271621)) (node (lf 8117414155484147122316) (lf 3522863) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 66524816023577) (lf 8855378520966094717072)) (node (node (lf 95118293049477) (lf 139104933028053) (lf 95118293049477) (lf 95118293049477)) (node (lf 127005875364007) (lf 3342675) (lf 127005875364007) (lf 127005875364007)) (lf 34638576082975) (lf 66526963769369)) (node (node (lf 114910844559497) (lf 139105067032763) (lf 114910844559497) (lf 114910844559497)) (node (lf 95119232770189) (lf 3473785) (lf 95119232770189) (lf 95119232770189)) (lf 48933166964805) (lf 53332690034767)) (node (node (lf 10330573028832560988180) (lf 3457297) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 8855301943827497320616) (lf 14027432077) (lf 16443547813)))) (node (node (node (node (lf 4630585349) (lf 66528037642343) (lf 4630585349) (lf 4630585349)) (node (lf 1269787) (lf 3293467) (lf 1269787) (lf 1269787)) (lf 12685090997) (lf 114912858300559)) (node (node (lf 92919001325701) (lf 61030076637231) (lf 92919001325701) (lf 92919001325701)) (node (lf 87421510402190) (lf 3350935) (lf 87421510402190) (lf 87421510402190)) (lf 9150449853405433594024) (lf 14564368533)) (node (node (lf 25840603750411) (lf 16712130791) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716168335525) (lf 3260771) (lf 101716168335525) (lf 101716168335525)) (lf 42336097181701) (lf 8265118743802991411352)) (node (node (lf 99516071190661) (lf 16846348527) (lf 99516071190661) (lf 99516071190661)) (node (lf 61026049777679) (lf 1294366) (lf 61026049777679) (lf 61026049777679)) (lf 972891882211819716) (lf 122610245034143))) (node (node (node (lf 1105927) (lf 108807751488355205487820840) (lf 1105927) (lf 1105927)) (node (lf 120407060603019) (lf 3260709) (lf 120407060603019) (lf 120407060603019)) (lf 4228309031) (lf 8781650092566125297862)) (node (node (lf 5033287691) (lf 16040911055) (lf 5033287691) (lf 5033287691)) (node (lf 10773348927599370608644) (lf 3375433) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1126003273486385306) (lf 5839052823)) (node (node (lf 113811198713999) (lf 66527500640313) (lf 113811198713999) (lf 113811198713999)) (node (lf 58827026571307) (lf 3211631) (lf 58827026571307) (lf 58827026571307)) (lf 1026937276964839556) (lf 16846151899)) (node (node (lf 47830836371463) (lf 3285391) (lf 47830836371463) (lf 47830836371463)) (lf 131403384938639) (lf 120410416455883) (lf 123710025179345))) (node (node (node (lf 13355835527) (lf 16040943819) (lf 13355835527) (lf 13355835527)) (node (lf 86322065875085) (lf 3309867) (lf 86322065875085) (lf 86322065875085)) (lf 35737953558553) (lf 123709085556937)) (node (node (lf 86321394720907) (lf 132507124760752) (lf 86321394720907) (lf 86321394720907)) (node (lf 56627600613383) (lf 3539277) (lf 56627600613383) (lf 56627600613383)) (lf 139100905906333) (lf 53332287348761)) (node (node (lf 18253750286) (lf 136905573990584) (lf 18253750286) (lf 18253750286)) (node (lf 1053937981860438154) (lf 3309941) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 113812943986823) (lf 123709890863261)) (node (node (lf 963870386017198214) (lf 3490055) (lf 963870386017198214) (lf 963870386017198214)) (lf 132503030849681) (lf 182524098199620) (lf 1876069))) (node (node (node (lf 40133852209157) (lf 16980418765) (lf 40133852209157) (lf 40133852209157)) (node (lf 52228882915351) (lf 3277107) (lf 52228882915351) (lf 52228882915351)) (lf 106115288719513) (lf 745559)) (node (node (lf 6346382602072256233604) (lf 136905641074869) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1035927981531652230) (lf 3359067) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1581121) (lf 136904298930391)) (node (node (lf 936845489248256140) (lf 1135045110511911098) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11611234445) (lf 3187075) (lf 11611234445) (lf 11611234445)) (lf 48933166948361) (lf 53332689936415)) (node (node (lf 84122774184073) (lf 3277077) (lf 84122774184073) (lf 84122774184073)) (lf 450613) (lf 8117504253868195217548) (lf 7986815079)))) (node (node (node (node (lf 9592613182896179576837) (lf 66527500754985) (lf 9592613182896179576837) (lf 9592613182896179576837)) (node (lf 32437539397643) (lf 3440925) (lf 32437539397643) (lf 32437539397643)) (lf 12685058213) (lf 122609573945487)) (node (node (lf 110511187435657) (lf 16175194347) (lf 110511187435657) (lf 110511187435657)) (node (lf 122056462221454) (lf 3473729) (lf 122056462221454) (lf 122056462221454)) (lf 4228341803) (lf 16443416773)) (node (node (lf 43432789794823) (lf 136905775440055) (lf 43432789794823) (lf 43432789794823)) (node (lf 101716168335497) (lf 3539301) (lf 101716168335497) (lf 101716168335497)) (lf 11953940565911115702276) (lf 6376087627)) (node (node (lf 117108525670533) (lf 137455464202462) (lf 117108525670533) (lf 117108525670533)) (node (lf 11142328842320922066958) (lf 1572928) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 972891882211819656) (lf 14967038111))) (node (node (node (lf 1543626759) (lf 8255299691) (lf 1543626759) (lf 1543626759)) (node (lf 120409073901723) (lf 3211559) (lf 120409073901723) (lf 120409073901723)) (lf 7986405415) (lf 8781650092566125265038)) (node (node (lf 9814001136677396004875) (lf 8855513644349823500462) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 99517145063557) (lf 3490121) (lf 99517145063557) (lf 99517145063557)) (lf 103916399599773) (lf 16577667287)) (node (node (lf 96217938911367) (lf 113643491687329514818043960) (lf 96217938911367) (lf 96217938911367)) (node (lf 58827831894059) (lf 3342703) (lf 58827831894059) (lf 58827831894059)) (lf 43435608825863) (lf 16846119067)) (node (node (lf 10256777044239291965446) (lf 3350935) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1071953480082866318) (lf 129207314800843) (lf 123709958095064))) (node (node (node (lf 7305658333200028598407) (lf 16980517099) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 121508719730843) (lf 3440941) (lf 121508719730843) (lf 121508719730843)) (lf 35737953542185) (lf 123709085556881)) (node (node (lf 112710479093899) (lf 68727597867061) (lf 112710479093899) (lf 112710479093899)) (node (lf 10847144912192706764806) (lf 3457359) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 9298023808194401632412) (lf 53332287332425)) (node (node (lf 97316511015053) (lf 68727731871803) (lf 97316511015053) (lf 97316511015053)) (node (lf 164929764409380) (lf 3228023) (lf 164929764409380) (lf 164929764409380)) (lf 127008023109831) (lf 139103053717661)) (node (node (lf 48929945346069) (lf 3391755) (lf 48929945346069) (lf 48929945346069)) (lf 106114751766673) (lf 121509793849541) (lf 7852564549))) (node (node (node (lf 40134926016521) (lf 1135039063198040268) (lf 40134926016521) (lf 40134926016521)) (node (lf 52228882882575) (lf 3359031) (lf 52228882882575) (lf 52228882882575)) (lf 136901614297241) (lf 1794263)) (node (node (lf 7527046286980775231620) (lf 1117027413064843444) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 57727112241189) (lf 3277151) (lf 57727112241189) (lf 57727112241189)) (lf 21475369022) (lf 136903762043033)) (node (node (lf 15944596496389) (lf 208915598884980) (lf 15944596496389) (lf 15944596496389)) (node (lf 11879686285) (lf 3309947) (lf 11879686285) (lf 11879686285)) (lf 12101460469257547055112) (lf 12913153249393756520478)) (node (node (lf 119307280507017) (lf 3227927) (lf 119307280507017) (lf 119307280507017)) (lf 1499317) (lf 61029271330891) (lf 7449927751))))) (node (node (node (node (node (lf 1106053) (lf 16577847527) (lf 1106053) (lf 1106053)) (node (lf 119309428007049) (lf 3424537) (lf 119309428007049) (lf 119309428007049)) (lf 3825639461) (lf 61029271330831)) (node (node (lf 110510650499207) (lf 1135039062795190444) (lf 110510650499207) (lf 110510650499207)) (node (lf 10551960982613777399830) (lf 3522871) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 136901614280873) (lf 5973385237)) (node (node (lf 43431850270731) (lf 66528440148023) (lf 43431850270731) (lf 43431850270731)) (node (lf 57727112224777) (lf 3473761) (lf 57727112224777) (lf 57727112224777)) (lf 12953551032) (lf 119311307448473)) (node (node (lf 46731190509573) (lf 139105067245757) (lf 46731190509573) (lf 46731190509573)) (node (lf 34637770743847) (lf 3473789) (lf 34637770743847) (lf 34637770743847)) (lf 119310502125765) (lf 123710025162959))) (node (node (node (lf 10000375941) (lf 66527500738633) (lf 10000375941) (lf 10000375941)) (node (lf 50031738740763) (lf 3408159) (lf 50031738740763) (lf 50031738740763)) (lf 16443154581) (lf 131406606491851)) (node (node (lf 7379454313395251101828) (lf 132507192058031) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 29139809902597) (lf 3227973) (lf 29139809902597) (lf 29139809902597)) (lf 8254873627) (lf 6376071255)) (node (node (lf 96216999387275) (lf 135805189939383) (lf 96216999387275) (lf 96216999387275)) (node (lf 792726454291169416) (lf 3506535) (lf 792726454291169416) (lf 792726454291169416)) (lf 117111478853765) (lf 8255135771)) (node (node (lf 17044108140551) (lf 137455464202462) (lf 17044108140551) (lf 17044108140551)) (node (lf 97318524510351) (lf 1966192) (lf 97318524510351) (lf 97318524510351)) (lf 43435877294091) (lf 193520556818520))) (node (node (node (lf 79187223900077411688054791) (lf 7181262891) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1286173) (lf 3408169) (lf 1286173) (lf 1286173)) (lf 16577405111) (lf 114912858316945)) (node (node (lf 10403045515) (lf 24696987758) (lf 10403045515) (lf 10403045515)) (node (lf 1026919682362613892) (lf 3293515) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 139101174472885) (lf 16577650887)) (node (node (lf 7600770206283894702214) (lf 136905775325369) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 129204361732267) (lf 3482023) (lf 129204361732267) (lf 129204361732267)) (lf 56630151012359) (lf 139103053766861)) (node (node (lf 118207768879239) (lf 3482023) (lf 118207768879239) (lf 118207768879239)) (lf 97318524526737) (lf 1053962173263995018) (lf 876645))) (node (node (node (lf 22541666164743) (lf 15772262573) (lf 22541666164743) (lf 22541666164743)) (node (lf 990878240020267148) (lf 3408175) (lf 990878240020267148) (lf 990878240020267148)) (lf 66524279119897) (lf 132506252353681)) (node (node (lf 95118293082253) (lf 13724918087123332661300) (lf 95118293082253) (lf 95118293082253)) (node (lf 100616656707719) (lf 3227987) (lf 100616656707719) (lf 100616656707719)) (lf 35738356211759) (lf 66526426865689)) (node (node (lf 97316510998665) (lf 16980598971) (lf 97316510998665) (lf 97316510998665)) (node (lf 20133027876) (lf 3408249) (lf 20133027876) (lf 20133027876)) (lf 1035945575462789254) (lf 9298154428528259072156)) (node (node (lf 48932092846089) (lf 3375377) (lf 48932092846089) (lf 48932092846089)) (lf 132503030800529) (lf 13758980237) (lf 1876165)))) (node (node (node (node (lf 1089541) (lf 16577781927) (lf 1089541) (lf 1089541)) (node (lf 7969822186296669536392) (lf 3162395) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7852171301) (lf 12322920488879339945998)) (node (node (lf 84122371432581) (lf 62129856897103) (lf 84122371432581) (lf 84122371432581)) (node (lf 122606218076311) (lf 3244351) (lf 122606218076311) (lf 122606218076311)) (lf 136902151184537) (lf 14832836821)) (node (node (lf 25840603766799) (lf 1684412239320891446) (lf 25840603766799) (lf 25840603766799)) (node (lf 10920940888539839889416) (lf 3162467) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1613893) (lf 136904298930329)) (node (node (lf 86321931657349) (lf 16980549821) (lf 86321931657349) (lf 86321931657349)) (node (lf 61027123585067) (lf 1179664) (lf 61027123585067) (lf 61027123585067)) (lf 114912455598217) (lf 123710025097375))) (node (node (node (lf 13221666949) (lf 66528037642281) (lf 13221666949) (lf 13221666949)) (node (lf 102815008792731) (lf 3178789) (lf 102815008792731) (lf 102815008792731)) (lf 3825655847) (lf 122609439662223)) (node (node (lf 1138699) (lf 16040943823) (lf 1138699) (lf 1138699)) (node (lf 55528357404677) (lf 3211591) (lf 55528357404677) (lf 55528357404677)) (lf 12550758555) (lf 7986733143)) (node (node (lf 113809185431687) (lf 66528306077785) (lf 113809185431687) (lf 113809185431687)) (node (lf 1400875) (lf 3309929) (lf 1400875) (lf 1400875)) (lf 125907840311429) (lf 16846135515)) (node (node (lf 47830433718279) (lf 3219847) (lf 47830433718279) (lf 47830433718279)) (lf 131403519221903) (lf 58829979639883) (lf 23623114840))) (node (node (node (lf 13355786375) (lf 1925323) (lf 13355786375) (lf 13355786375)) (node (lf 19059154970) (lf 3522857) (lf 19059154970) (lf 19059154970)) (lf 1107986675685179542) (lf 132506252353743)) (node (node (lf 13624369291) (lf 16175194289) (lf 13624369291) (lf 13624369291)) (node (lf 25841275035655) (lf 3440973) (lf 25841275035655) (lf 25841275035655)) (lf 103915996946589) (lf 1777753)) (node (node (lf 149534722342920) (lf 1121531563521802424) (lf 149534722342920) (lf 149534722342920)) (node (lf 129205167055019) (lf 3195253) (lf 129205167055019) (lf 129205167055019)) (lf 12027736550504854511622) (lf 139103322218709)) (node (node (lf 118209782210711) (lf 3383707) (lf 118209782210711) (lf 118209782210711)) (lf 132503030849705) (lf 182524098199620) (lf 1925349))) (node (node (node (lf 22541129293829) (lf 16980517069) (lf 22541129293829) (lf 22541129293829)) (node (lf 990895282651824268) (lf 3162419) (lf 990895282651824268) (lf 990895282651824268)) (lf 66524279021593) (lf 8855446076609906966672)) (node (node (lf 112710479093893) (lf 139104933028021) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005338427527) (lf 3424599) (lf 127005338427527) (lf 127005338427527)) (lf 34638307647519) (lf 66526426767385)) (node (node (lf 792713258540826760) (lf 16846250203) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11611234469) (lf 3506553) (lf 11611234469) (lf 11611234469)) (lf 57729259987013) (lf 53332690034719)) (node (node (lf 84628054252196339615170568) (lf 3490065) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 8855234388183685070992) (lf 14832738501) (lf 15369543845)))) (node (node (node (node (lf 2483200005) (lf 62129454243913) (lf 2483200005) (lf 2483200005)) (node (lf 17044376608779) (lf 3326235) (lf 17044376608779) (lf 17044376608779)) (lf 12416622757) (lf 122609573945543)) (node (node (lf 110511187370117) (lf 61029808201775) (lf 110511187370117) (lf 110511187370117)) (node (lf 999886538786652302) (lf 3375425) (lf 999886538786652302) (lf 999886538786652302)) (lf 9150449853405433594008) (lf 14832804037)) (node (node (lf 43432789794827) (lf 16712130775) (lf 43432789794827) (lf 43432789794827)) (node (lf 92919941079177) (lf 3309923) (lf 92919941079177) (lf 92919941079177)) (lf 46734412128261) (lf 9150593986187843240088)) (node (node (lf 117108257235077) (lf 16846348511) (lf 117108257235077) (lf 117108257235077)) (node (lf 61027123585039) (lf 1376296) (lf 61027123585039) (lf 61027123585039)) (lf 7969930299079227113608) (lf 14967070879))) (node (node (node (lf 1006706695) (lf 108807456308923179341512744) (lf 1006706695) (lf 1006706695)) (node (lf 120409073885339) (lf 3309861) (lf 120409073885339) (lf 120409073885339)) (lf 4228309015) (lf 8191291231262545068174)) (node (node (lf 2885902347) (lf 16040911023) (lf 2885902347) (lf 2885902347)) (node (lf 99517413531813) (lf 3408201) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187757) (lf 103367511432038939215052822)) (node (node (lf 96217938911371) (lf 13872496543863466164312) (lf 96217938911371) (lf 96217938911371)) (node (lf 32438613270539) (lf 3244399) (lf 32438613270539) (lf 32438613270539)) (lf 1630279) (lf 14967070875)) (node (node (lf 47832447049751) (lf 3293443) (lf 47832447049751) (lf 47832447049751)) (lf 792729753094504590) (lf 129206509478091) (lf 123709890961617))) (node (node (node (lf 11208417415) (lf 16040943787) (lf 11208417415) (lf 11208417415)) (node (lf 103914386186389) (lf 3326251) (lf 103914386186389) (lf 103914386186389)) (lf 66524816023607) (lf 132505178579145)) (node (node (lf 95117487743115) (lf 2007157) (lf 95117487743115) (lf 95117487743115)) (node (lf 30239724199943) (lf 3359055) (lf 30239724199943) (lf 30239724199943)) (lf 7084401006900703232156) (lf 66526426882121)) (node (node (lf 149534722342920) (lf 2056315) (lf 149534722342920) (lf 149534722342920)) (node (lf 1053944578930204810) (lf 3342709) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 127008023060679) (lf 139103322218653)) (node (node (lf 963870386419851398) (lf 3522823) (lf 963870386419851398) (lf 963870386419851398)) (lf 106114751766697) (lf 22280773700) (lf 7852597349))) (node (node (node (lf 40134925950981) (lf 16980418733) (lf 40134925950981) (lf 40134925950981)) (node (lf 34636696870927) (lf 3309875) (lf 34636696870927) (lf 34636696870927)) (lf 136902151184567) (lf 185823505596500)) (node (node (lf 7526974222789667537028) (lf 139104664330421) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1384489) (lf 3391835) (lf 1384489) (lf 1384489)) (lf 175926223028280) (lf 123709622509721)) (node (node (lf 936845489248256136) (lf 2072701) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97318390243469) (lf 3219847) (lf 97318390243469) (lf 97318390243469)) (lf 57729259970569) (lf 52232909873183)) (node (node (lf 101715094462613) (lf 3293461) (lf 101715094462613) (lf 101715094462613)) (lf 483381) (lf 1695823) (lf 7047274567)))) (node (node (node (node (lf 9463472261) (lf 57731273269289) (lf 9463472261) (lf 9463472261)) (node (lf 50029725442059) (lf 3473693) (lf 50029725442059) (lf 50029725442059)) (lf 12685058197) (lf 131405666967695)) (node (node (lf 110512261177481) (lf 132507192090831) (lf 110512261177481) (lf 110512261177481)) (node (lf 1351717) (lf 3506497) (lf 1351717) (lf 1351717)) (lf 4228341787) (lf 14295802005)) (node (node (lf 43433863536647) (lf 136905775308983) (lf 43433863536647) (lf 43433863536647)) (node (lf 101716168319113) (lf 3359079) (lf 101716168319113) (lf 101716168319113)) (lf 117111747322053) (lf 8255168603)) (node (node (lf 117110136348821) (lf 16779231470) (lf 117110136348821) (lf 117110136348821)) (node (lf 11142328850567594852366) (lf 1638472) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 972891882211803272) (lf 14966972575))) (node (node (node (lf 4764852231) (lf 7449960523) (lf 4764852231) (lf 4764852231)) (node (lf 981871590655615114) (lf 3260711) (lf 981871590655615114) (lf 981871590655615114)) (lf 7986405399) (lf 8781650092016033906830)) (node (node (lf 9597722763) (lf 1974385) (lf 9597722763) (lf 9597722763)) (node (lf 125906229469349) (lf 3539273) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021037) (lf 14564384919)) (node (node (lf 113810124955783) (lf 13872496543862660726840) (lf 113810124955783) (lf 113810124955783)) (node (lf 10994736881380184383498) (lf 3375473) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 56630687899719) (lf 9224371956933029609626)) (node (node (lf 87421443301511) (lf 3416479) (lf 87421443301511) (lf 87421443301511)) (lf 1071953480082833550) (lf 120410416439435) (lf 123709958095056))) (node (node (node (lf 1122313) (lf 16175161549) (lf 1122313) (lf 1122313)) (node (lf 103914386137229) (lf 3457325) (lf 103914386137229) (lf 103914386137229)) (lf 35737953542169) (lf 132505178579089)) (node (node (lf 112711552835723) (lf 66528306044981) (lf 112711552835723) (lf 112711552835723)) (node (lf 10847144912193109417990) (lf 3490127) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 9298010295745849426076) (lf 66526963769429)) (node (node (lf 114908697059469) (lf 1702428837122228282) (lf 114908697059469) (lf 114908697059469)) (node (lf 164929764409380) (lf 3252619) (lf 164929764409380) (lf 164929764409380)) (lf 118211393151111) (lf 139103053652125)) (node (node (lf 48932092846103) (lf 3490059) (lf 48932092846103) (lf 48932092846103)) (lf 132504104607917) (lf 13758980293) (lf 7852564517))) (node (node (node (lf 40134926082057) (lf 1135039063198040236) (lf 40134926082057) (lf 40134926082057)) (node (lf 52231030431767) (lf 3408183) (lf 52231030431767) (lf 52231030431767)) (lf 106115288703145) (lf 14631485652)) (node (node (lf 7527046286980976582788) (lf 1135041811574325428) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 31338833174537) (lf 3318163) (lf 31338833174537) (lf 31338833174537)) (lf 175926223028280) (lf 123709622493385)) (node (node (lf 29139004497941) (lf 25502392442) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 3342715) (lf 12684992677) (lf 12684992677)) (lf 12101532526851584983048) (lf 12913148743045081579550)) (node (node (lf 119309428007063) (lf 3277079) (lf 119309428007063) (lf 119309428007063)) (lf 1532085) (lf 52232104534031) (lf 7449927719))))))
set_option maxRecDepth 524288 in
private def p700048 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x333c5cc4d99895a267a6cbc91510d7217c4354d959736228645088d49b2721843e94d918fca1f4a6c7c46d1ad536365b78a0b9616282a6c5cb7d1b132bfc50a4d87937a2d5a6c2c95712fd360e08881569b0324946bd4d7f8cc22e7a6bec6cf0dde1f043318b9e9af71e244d084ad10a535e654b8d77971a28926bac9cf13cd35ce2278d71972e0b845cd4d4390c2350a6b7c2cf0731253e4a78987133d35b64d880049ad7055c6b4ccad09ed359e2c1857d0fee153a6b2c9b1006a001244fc89f114a1f4a68bcd170f59358e25c84c5080535864de8a169abf06a4145842d03e135765af8ae6835f06bc0f84d5b91560ee21b5c36b06492ad656b8b8d156934fe69f818c8ccb1bac3768b9f1752199404f8bc517cd21ae43587d29ab31b044094d5780fe07c2677c8a319dd22a645488d496e72dd45b94d1f9a3e1eaa6aac665173d354e4388b989aa329bc1fd4bd597aa260a4d5c4110d1a06344f989ab14de2b8c1fd82270ced353e4fa8d4d97ba0012515c9c91455352e3cc88a90c6935260f8827309f5351e27481b30515351633b89f316ea2b8a450c8a71142350e43687d29a83082c22282129a7f0fec4f98d3d96ea29ba69dc2e11a730dfc1924d37914e22843e94d3596ea283a050c0a1172d34ce5bb8af89a631b5437086769a5f32b427e4d2d8a0234ae65788ca9a5311b43768d278f5e349658489c9153e1402686c9c91a19348e27e8d21995a055a68fcb0d1a0e13ea68ec6cb0d860a6268dc94d0d7a255268cc7af1a2f055c68acb071a272d1c4f64d1182ae343e2808cad995a27b2686cb091a171dac3d54d0999861eba683c9cb1541341603382cf03e2340e1888d019412292e5a38a4a99ff22244d14cfd92a62ea267dc6ed19f320bc67bccdd0f5d33d64d58ae30ced2fde5848bf712fd33ce4638cf1991a1eaa677c89d0fa533b64a58ba899b31dac66c8ba699d72e345324ce981220032673caa10f56272c5864ce594222d7c5394ce396061eaa670c6790cfa1d82669ccd312f9337e3d58cdd991a232a66dcb47168933663ba8ba31152268a66bcba311522e9a66ac98319a72e044df8cd195321402667c4cf097a100a666c299053604ac0ea4ccb8822260a63acc751305332610682130096075a663c6cf198b1ea4661cb0913922a7c27e4cc189f632fe54f8cbd93922c243d74cbb89f632e63d48cb7953e32d65858b08994f329c4bf4cb3919632c627e8caf968a32b65a38a9c99572a6c654cb6b140d329e5c089bf194b2a6427e48538f1226844d2885312e9328e5a583111943272c5274c9f938e222464ecb45118d326e4e38b4518d532664178c8e992f2d0464acb831701324e0498b9e99231dac647c8cb0f4a32365a28b47160d322e4df8b81191325fc643c95713413216395872f13412f565ea8b809907070423a8299041a3206395868f0d7219fa63fc08f001931f6228846b18de082263dc955175131e64df8c779702260a63acb8117062a62639c9bf18e32e044bf4c6f81362e5a636ca0f16ea27ca635c831119531a6291859e98cf30944a94c65888e2682631c3ff0802124a630cc610f821efc3a18c2498c31e143c58c25189e1f0a62fc7c10f7e1cc46124c5d8f1a22ec09a86510c79316e1c18b9898b32d044634c5791da23ac33f8c1b0f12245c4d24c559882264a629c789185131465d785c901a20f02431c99f122a218c43a87d2987f259461f4c4f8e9e1d0c33f4c4d8f12312e48b89a0988323ac6208c1b122e267a624c6630e161672623c78d1176268a43bc877173131165ba8a2e9887259c4d04c4191da23ac33f8c1b187f1e0c4d14c3d89a613042014c3b84122e4261cc8eb129930de4588963133d30d661287b512ca2682612c6f5184930ce4c9895512ce2f12618c4e509ed30be0be818117bd30b611a8266985714542888bdf800a2f7c33b4c29922e1b32613c7bf0f861ae43c18c258e0219fa611c12d024e003219dc33b022a0e7a610c05f00f201ec5cb8b9f07b62354430886d10e630243e98809101616641938691006214d25e9c3e717a5307e434885d0fa530764a2832c983722c445b87d29833004c1b34c1791b2250260ac3631827287c52fcb4714bd30462cf859d0a42148c3e9855b0019303e32a8bc10b3e16743dc851f0d8219fa606c98312822e045c18b66981700cc0064c099096167c2ce87e7180f20243e94c058f4e300e2eb8c0196062ffe5c18acc97fb04d40b94bfb854a0d825fcca2117ef2c2c5c44bf58ca61e9c3ba8ba290df2eac4378ba097e72e9c45588d497e30cbc1b14bef8eea1e9a5f6cb170f952fae198839e97d31d0433f4be797b223525f2c7df06cd2f8e00289b9136d2f86198835c97bf2ba45eecb3913652f6e5d0886317552f66425832d06561fa440587d288ff11cc23f840297af09345e587ae97ab2e0c5814bd390ba21a43e98bd1914623525e7c8a117352f361268bcb96062f265c18a1a978f25544a988ef123a100a5e2c48708f6100a5e1c82d12812f0637986ff0cfd2efe4358ba0977b1c2c3878b9f172201fc0f94bbb889a070c49448fd8d42109c47e4937905a1ba449b4bb9972e0b945cd4bb78c82148c31a85b900192ed63b687710ced0ca61948b96976720b4374857a97631544292867e975f032c2e44bad8c6a18f406585c68867250449b84331225) (ReplayFast.packedGroup 6 0x44c6888e9517393b3e1ed88d49d9b0264046800c9d97013c2b14ec987762e6a762c4511d893b1e7608eba9d8b11b463d4ec38c6e18f442a85c69d830f6c75fc8d510da227a75eccab09fd0f061e08b9a9d7702ac6e48eb98f863ab633d8bc10e0602b26e4c0e71b9102ae69c83810cf601240068025003e00843518bc10e063ab4133826f0522333c05586670f7d02ae02480ab0f7e0f6c327814905c20dcc75bc8cd07713ab669c8049001a008433d801f04ce09bc25e82449a73036c69c8ead0cce099c34a87c29d5b036c69c8ead0016002475880a49d6b2d7c4d84eb391b2260a758c6610cf62f043e14ead8326099a69cc0db046634e46678403033e09ba69cc0db10e6031c6e4867b1d5a34e4757c00b0012029423c80a69d5b21cc06d80c71b9219ec7568d39978234e2756c00b00120e0405280a70e06064c10683db0d46112429982bb0649372633383e102e934e60058009070234e435181930f86198433380a49a731f0c004866111f721b429943818d261a841c08d3904de333c47d847d1b920832748c7911341397e4da8e5e9a730e0435086931d2209bc66784bd0f86198433380ad07b62f144a9844b1a713aae0278594815b02b400380aa9d230e04350826f11f7108447d4e89837a19dc4fd8b7715c9382e3e58e0b0009290e37788270b050e06744801f01b6003402780e70d261a747488a43003e036c006804d07023aa61ed83249487007c06d800d009e013420d869310da218447d87d3128a204c46687c2937b26f45214ea787f606f45388b7713f53a960a889e71d47273c56b8ea18c22183c29d8e9f8a7239da74ec32f09620e7c74dc889133d3a661a183b69d2f35a40ac4e9587b63a4e26485089d2302b433085949d13007c06d800d01ce2e3c350869300be02247408e9109923a245ce4e918d4209a410a86930cf61f0c3de864f0ed62e8c74883df079205645ce8b9b13ce044c4e78a251d2608bc5ca84eb05113a4e3c882449d231a4c3e186a104d2106c748841b080212cc2848495128a23344cf4e91880611f447dc87110da23ea747c60f1aeb054c6ba8ad69d1b15b43044e8b87922e9a744cb8f1d0f1144742cd0f02b13a0e54e85009d030834109804b1cff007c0064e7d88a211ac2368e7b972e2e441098e798112025400647bb841a2e423c7c78f0f7539de2d185a51c4f19dc3e58e2715d139d62878db70d4539ce3c889a29b4319fc6d08d6a8ff3200c3fc858091a7234c5d34e7186660e7a737c9bf159a174a736c5090a1610546128e5d0dea1e1420184ab05320a6c02881d49cd706b41678459088139a625b84c30805399e2d185a71856175a732c5d717fe27a2731cc4f12c624843e94e618a1212ec23f850a9cbf2c543e54e5d88ee142a72dcb130f9539662cf85951296013c40685689caf1e3c5d14e558a721842729c4810805394611782989c9f0b2c4094e4d80920522725c4bb0a0d39260ba8179024a33a23acc8c71196260c4bf87f3107a1f5c6dc47478eb21d1c33f4e478116025c00649f7937227da722c07d02ad29e653c8e438cee26f45764e2f9c5e27b2720c3fb14e226bc54684f29c7f29d41fd4e3d800a048c4d68b7713c537a66f48dd69c7737f44f54e398226055a5eecbdd07f52ff61e68bfc9c47388c2dc85b70df2304271bc4fd1c6b327454e4e33847212d26d7c1251b5d28b64e58a2c937700144de89ba9c6322246e24e2f938e2c1c3d74e2d935e2aba715c893118d38a61fd87cb14ea389e59c8b149c4b04cc3ca863a9c4716e42db85b518223886382867e9c3f387c1fd4dd19ba2299270fca791b0f361c4734e1d938e2aea6dcc8e70f9636e45a64e1b8f3e0a725eec00517ba29d270cc3bd1735385e22681d49c2b239c4c14e13845a099a64ec9c71939384644988c88137026c707c3cd1c0138363238e029c1726dc57f8b169937326c5834e099baa2a5a703c70911da25526f6c4eb1bd938165a38adc9c0704cc0b84e01826205ba6cbcd97134937fe5828dfd96d62ae26fdc71f12fd0826255822d046231fc1098209037e070c0e0800d0cfe100c348841d0065312e2758c4b172937e61e183bf077a0b841a184029bef22244634dd3800a374c5524df5905a1ba467b4df3905a232a6f8c10d02ad37be2718ded91562e6a322c645174537ae2c185810d1614f46a74de98d0e1eba69ec42d151311c41fd8d3d151121ee43d8b989bcf055c6f2cd150f55378e40c88c89b9f2e846e78b989a9f353c0c54de1894225fa625c79d1895377e1fd89bd14f1377644488c89af31a1c3698dd68ed335e414147658ed219ec3b24ddb8936100a6ecc6d11baf35140c54dd5971a2b5a6e9cb75135135e66bc84fc9ba32e3454b4dcf90e62e9a6e6c83119ed372e1068cc91b9311344a94dc7912637163d78c8d991a231a6e1c8311b83232464687ae9b4733fc4644b45938e2d1446544e19b46020c0bc44dd89c20ffc26e4347868e2e6a6dfc2b711e60e0c6dec8510fa536ee0c687cb13e636e65ba8b0e9b6f235c4c14db58d1a260a6d9c4eb1a1136c631b8ba298ff020c63f4dad9b5a33226d4cda9172136be095800c99d302146744dad8d1e19fa6d5c9a11346201c5dd4da98dfa070c1064da78742231c6d2ca65171a2cfa6d1c17502f2049463f4da188a2367e347869912a9367641788c29b37)) (q (ReplayFast.packedGroup 6 0x199c5c7864f17462e446d08ba90f660b926a4cd490156024c1ed89c310e2199c5c787510cf2313c3278ba3172236845d4866111421ecc33d82431c9a136c1724e4d87fa0adc754804d03aa0a626a4c05f0156024c1ed89c310e22e743338b8f0ea2193c5d18b910d1e1a647628da117523b4c5cd866111421ecc33d831d1a92090c726841505c9393624b84450531368605587511726024c1ed89c30cc2199c4508b8f0c9e2e8c3d986990cf6017c75d8bc5063a35245cd811302a227a44df8a1b049e0854726829a9a930d0c75b49c381561d4404986610cce22845c88b93171e0f6c3278ba3173e19e434786990cf6017c5ca8eb9022205444f489eb13da26fc4e189c71436281c54e8ef3173a3b141278d4917523aec5e2831d1b4213ac74cce99173535263778d489de70f6c43844e198fe035c2704ee39dc22ad276bc9cb14193ab623b8e689d57086410b8bdc9cb306ac7714b5996ea2d626e4cae90ced024e0498ee8852f0a5c5ca4d3985322e523c8cd3917510e062358e848127024c5cf80ab0e9a2e84347868100be0f7c1ed83e107922e745cb8b8f17361f043c68ba302261dac0ac89ed138e2a743c88ed7172a13ac27b84511d59024e05586970d1e3aac055868f0d2e024c5d183810b2934ce4df82151436093a049c0ab01262e3c33c86970d1e1a642fb8e59175234cc5ce83df1b9134ce02f815913da271c54e850108d611b4050c0a11721024e0558087012600341f08d330cf21a3c34b8dc89a67035c1f08d329b9323546e485690b293bc60d586db03e13bbe2708b9482b7007c05f815b01ed3b5669781589d9f34ec0ac4ec18436093a6e8c101029d34ce0948174914300244504ce592fe2af65688b47170d28964e48abc90e724c449985828a130fec672822a815702ac3da8509174521c64e78ed48f6b193c7604509815614246998b8e8a1319ec0558dd110e61c0c5c88c25175228943da82e5944a0f6c33d805f119a2184438886d0fa614245ce846d1da62e6c17289a3077212c44ba4dd190e602ac51287b5119a19ec4308871134612b44ba4d338cce28966e88ece939f11cc28548738f86196c5d0886d10c21f4c3f887bd0cce2e3c33d80ab10e6193c5d18b9f05ee1a0402f81b5136f1e445ca49af93d2056216dcba9122a204a0dac11102a2279c4f489cf137e27345128acd0ba6175c2d385a50a2614543e58e7716222c5c3bc8539135e26e47528a3d136e00140da8047051610d41c982da91e323c45d4477d8cee1df46998ae49ddb14ec40d85809a73123469c4eeb8a26175a749c46d1d2d228600580a490e70f6c02f8bc10cc2027c46a8ec1171e22845d1887310c221b45cd8ba10fa6044c6e481510a1e3992055c67b1d2602ac056866707c23ba66e888d49dc719dc5748b39034e26cc0024ab58c222ad42c04ee18a7614e474f8e771cde2b6276ec21b042e30aa521c5131486175c76ccbff156d3a7e3078e9f0c2131166228b589dab39a428440ab8e061f0c33380ab0cb62e8432787bd1db22e5476e8b8f00be2e4c0ac89ed138e2a744f489bf17022b3450d8ee11daa05ec0fa8ee31dcf08541244ee593262eaa771c20d0042029c02482949dc32e7476fc4510a013b761ef8edb8a12142c23a8e689db32e3c5d1876b173e2e5c45f868100be04440a889e713d2273c4df89cd159a218443687d30fe2174c2eb85a70b4a144c28a87cb1d4a39dc5888b170bf626bc4dc8b35136e226400282cf036a011a76bc88919de1f547524ed590e22eac73a85d69d7301240a34eb188d61402756c8d510c221b41e487d3173613ac6b5846b12a72ea448a89529ba321b46774dc9901216526a1c0c5001934e64788954999f0efc5cd494b9352001247dc513148514366e8839e8153002400580a88703154c6a143718012002c05340ab815637241b8864f1d823ae21b8c0ab1b922e3c66783811a72007c006804d009619ec02f8ba311f60dc412a825b0d461c0c7568b9107b614344a58b95048a12bc1db850917363b445ce494b8f220a721b8c0ab199e34e400f800d00960a545d180ab1b922e3c6678eb1173e0e0433d805f172a04441b8817b03261a5412f8b91015a1ef4286815113d6270c50381f30dde2ea44a58955178a265c1ba84b486e302ac6e48b8f1746044447d8ccf070234e400f800d009a19ec02f86a30e063ab45c883db0a1a05444f689c7153a09a41b884c9173a3b4427d8b9b1bda0eea47dceb1199e03cc00f88fa9d8f14245ce4e9588fa12242014e93978219843e14d3b939627c2667ce950cb619841c08ccf17221c0c0c986a3004a23ea667ce950cc202ac6e481d9015a0f6c6678e931739333e33d83810156372474a866103b202b428683db00be333c18e8d3b119a0efa69dc64f174637245c78ed31735333e33d83810156372474a866103b202b45c7850d07b6193c5d1805f1d8e333c7698d3b17353b4e0898d109d8f3a543308b9f0cf60e040558dc903b202b475d8ba90dde2e3c286864f174634e47634ed189d635a46c14ec787b6017c137817b033a07cc0068a07009a270c19289eb119a0dbc1dd8e3917353aee61289548a1b0f6c228850d173a3b142368c2517511436264850c9d2b02ac6e48b8f00be3aec1ed8ec71d9e3a54430886d08a21f4c40587c3064a1a541bf826e9d2b2e8c1ed88a11736) (ReplayFast.packedGroup 6 0x70e5ca81c3172121ee5d0887b17550dde1bb8b9886e70dcc5cc44c9973a2e642648b92899f2e4c2678b9889ab2e4c5cc84d51755132e5d58b9d09962e62076cb9901da2e4a073c0e7172503ae5d08b8f01d62e621eccb99172e0f645c743c397362e641e18b9687bf2e645ce83df174d0f765ce8b8f07ba2e621e2cb99173a0f145cd40f1973203c45d040e3971e038c5cc43c797322e3c1e38b9a82970e142fb827102950fc61c288bf09ea05341ad83f087d70e1427a82f7029a0d6c1f5417582ea2e3a0b9c173171d05e60bc8b8e8bd717ac5d040ef974203bc5c9464797422e3c3238ba28c872e845d28643174517b62f68ba081bf2e8406f8b9881b32e8406c8b8e81cb2e840728b8e977f2efc5d34659973e2e3c32c8ba08cbb2e845d2865d171d21be4378ba68caf2e9c5cf86571741196e5d08ba70cb62e9232fcba7171e197c5d04c25975230945d245f38be62e823afc75f1725178e2f18ba08bcb17945d045ef8bde2e823a7cba50e9e2eaa3aecbab0eba2e4a3abcb9317561d5c5d24c4f9756313c5d247b78f6e2e923a0cba10e822e923adcba10eb62e4a3a6cba10e9a2e923a9cba1174a1d4c5d54763848e172c3d187628e972eac3a58b928e932e843a48b928eab2e845c9875517491d864bb87a30b961d823b2c977048e1e8c2e587648f331e645d1478797461e1c5d247898f122e923cec79d17291e0e3c18ba48f631ec45d247b38f662e923d0c7a304e217dc3d04795972a1e545d1479b972a1e6c5d1479f97461e7c5ca47978f2e2e52149c293172926de4db8ba491ef2e9472b8b948f172e543c58ba48f0b2e543c28ba48f871f0c5d247b98f722e923e0c7c117491d9e4bb82470b961d9a26cc4f512ee0d6c26c48b9972a2ea45d58c6117490f4e5cd8b9d07a62e9a1e5c3cb17390f465ce8b8f07a22e6a1f2cb9d174e0f945cb43e9974e2e3c1f48b9c916722cc45c87d28a671f9c29940e7971e039c5cc420b89a606441ff867b0eba23dc134826f0d4603042938e47001a09140df820a92ab23bc4aa4f21927e3c7e5828b6996d62da23afcbab0ebe2e8278ecd63123226944cf894d0d721cd4349867e932726844d18993122a23ac78dc84b0fa538864b189651c4223ac47687d30cfe1be45e34e219a3638846194f1982b2055403c810f07950a6614c8211053a031c7234f1782b2055403c811307972e5c1e58b9a9e2b1c0c37b867e9e2701f403c8b9f0e1b1c345c84f11934630fc4b38bc518ae2552787c07b02b13c364b188af13453c2e324870b0f813c263e087c30f0e313a783cf070f261e6433f4f078c7a18ec4d286c70b6a19fa782c40d03153c0e385870f173e01ec5c8494f8976131c2018919129d363608881549aeb35d430849ef890611dc20149c9890a064410949bf989e1efa4dac079029e26d44f78311139229324dcc8db03021b9c0f98d8d128126d603c814f13d226fc50d824f04a6086c10c818102fe19dc5748aeb136a26e44d98a77000a0b4c1fd4a6d85a20b3c70546378b7218da4e5c9cb14d9219e4338b989e0316dc31b4eff8aa218da77ec14f04a601e477dc17b1df3082c5c84ef791923bd60aa8ef396923aee58589ee9d5f236c46e8a789cff02fc73f4be98e9a2fa2754c6550f7e1f043a08bc0852b364c02b82949ca705e40728daf02ed29e653c83fa9b3f1bb43d64d93852a0a6c36281d4938f0d0c1dc42e185c20ff46fc83b90cc30124064800c89c30cac192802305910efe3e882ed07720efc064835687930d8c1b38331066a0a841528e28877b11ac27f43bb9bca05621c1c4751ca508362708b9482b713ac056c295172902ae25e84bf0ec9024e10680930cc2199c0ad80ad172e02ac3a88b93171e193c5d187b300be0f7c1e48b9d1736044c0ac89e913da26fc4e38a1b153a093c75882151752367c22881fb1ad613ac69c431f803e03da172cd9f1751083604986610cce056c0568b8f0156017c1068ba91b3e11442478e85173908365cb805f041a142c1c08b9c841b017c2288e851db62e720adc0930c9e2e8c3338b8f015619843a8874d0d3219ec02f83db05ca39e47548ba9077a0834228848b1d5e0c7418f8485173a100c769834917360e0c0ad88cd0775083633d80ab0d32024c1728ea917520ef473c8667171e19e4330864f1d962e8c3d98c4f17561a6c347805f041a3adc75d82bb062e364c0e0840313862e6c089815113d236ac638c9bf12ae31c26c9c68f0d36083433d86791b5a113467788131b253aee05586990d3619ec04982e51d522ea41de8eb70cf20f6c3a8868f041a39e43d9874d1d7636b422483249d770704201823906920e0c0ad829a9d6f0adc2144ea989223aea1dec2e50156024c3338b8f07b6193c5d187b30cf2313c34d868f0cf6017c49583bd1736044c0a889ed138e2a7475b820d1d520ffc7268dab10c225d2754c68f0d3619e46278b8f0ea2044c0a889ed138e2a7475b820d12563aa40e08403095a36aa75bc451091614045ce43bd85ca39e4055875101260f6c33c8c4f0d361a3c1a283bd1c9a3aa418e8d5a9d531a6c33d86791b5a100428584da9c9b0ff42428cc8877b39e41a283db026e23341de4da1926614546f54d49970e271c56885d6938704dc11c829a85cb02ac04987b30cf2270c6a4840105ca12ac14d829900920752172c0ab0126))) (q (q (ReplayFast.packedGroup 6 0x1c165d48705173d1c065d287011751161e2c38b9e8dff2e9437f8b9e8e172e7c5d2870b17511c563d181d90ad61c5238bc1d90f4624ac38b47138f4615ac495871290eb2e8443a8baa90f32e6443c8ba090cf219c5d04c0998122e7a1bdc37b173126464c88baa931b26345d5498993122eaa4c7c98f1755262e4c58baa930b26145d54865973221945d54bd997b22e5a1b7c36f17310dfe1bf8b9886f30de45cc485f974e217c5d0485d974e21745d54869974e21a45d548cf919e2e9a466c8cd174d21b65d3886d173121865d38861173103ce5c98ba101e62e62074cb93174203a45c7415f82be2e3a131c26317250dd61ba8b9886db0db45cc425f84be2e4a12dc25b17250df61be8b9881b72e6406d8b9281af2e6406b8b8e82d705ac5c7425584aa2e4a070cb9301c22e3a0aec15d171d03565c980d5171d03765d080dd17251d0e5d587431749324e5d38d531755186e30d8ba291a323445d3464d973e2e3c3268ba28c932e945d18649173d162e2c58b9e8c2f185c5d1461d8c3a2e8a320cba1173e19045d14bf5974e2fd45c7465597422e9432a8b9e8cc72e945cf8663171d308e5d28d7f174d192e5d38b9f0c962e8a322cba70c8a2e82327cba7174a193c5d14667974e2e943338b8e8ca32e945d18651171d22fe5d38d55171d194e5d38b8f0ca62e8a337c7a3029a172c2fb88bf0cdd23f649588fc91f325dc49588f88e3324ac2b581d90e310b261ad82c881ff0d6c123814d0b9603fa07bc2470b96053407b48bd9736308c5c743f386b60bdc0a688bf09ea0fca07dc24706b6172c0a680fa8acf15ac2b345698bee15a22b2c5f70ad615921c2c385117e17dc45e4c1f974e307c5d54c1b98362e6a443c35b12ee22fc2e5888690fb25dc45f85cb10f922164bb835b0b96221243fc97706b622fc43f48ff92ee23fa162c2f706b60b1231cc639174530fe5d58c3f17490ee61dc8b9a84df09bc5c94c11973e30445d04bad8b962eb45d1488186b6172c45f888092eb25dc4ba4baf8bee2eba441c9770b960d6c45f8882989b2ea46268ba4988f2e6c5d18c471749090e123824289b725dc12384f509b509061238271048108fe1388247047d30de5cd8c37175530d65d48bab186a2e92136c26d172509a61348b9284cb09945c9426784ce2e4a135c26b17250d3e1a78b9a86af0d6c1ab4353870a0d6c1a94347868e2e621d4c3a917350da61b48b98874f0e9c5cd434b86962e621a2cb99068a2e6a1a6c34d17350d461a88b9a86930d245cc4355870a0d6c1aa4359870a0d62431cba11752218c5d543b5876a2e6a1d8c3b117350ece1d98b9a862b0c545cb4317862e2e5a18ec31d172d0e961d28b9a85c72e6c1718b9685e70bdc17943ab87562e6a177c2ef17350eb61d68b9a85d70bac5cb42f5870a0bd2176c2ed17350ba61748b9685cf0b9c5cb42f1870a0bdc178431b86362e5a18cc319172d24a6495892883af09c40eb41d583b207520e8c1d904e2074226fc24712ee0d6c26f44dd92ee13d4123835b09b9124e0ec84f505ee124a24bc92b03b213d424b449992560bdc0ec8498892b24ac17b84f5092912fe5d584bf173112de5cc84b717390d0e5cd8343173112ee5d584bb1739310e6218baa92db25b45d54237846e2e4a11ec23d1729314e5d48c53174918d631a8ba28c7b18f45d1463f8c7e2e8a62ecba5171e2e6c62e8ba28a5f14bc5d04521974214845cf45f18be22e825dbcba117462edc5cf452b8a562e822c2c585173d147e5d0851f173d14b62968ba08a6315ac2e585308bd317a45d045278a4e2e7a291cba10a462e7a292c525173d14a62948b9e8b1f163c5cf432d865a2e5a109c2131721083e1078b90842308445c84be7972e2f9c5d3450b8a162e724a8c951175125364a68ba88b37166c5cf4bc797522f1c5d545998b322e7a2cfc59f173d16762ce8b9e98932ea45cf8b8f18922e922cac595173d30ce5d48b9718662eaa46ac8d5174d31565d48b9b175631545d2487790ee2eaa283c507173914162828b9c8cdb17dc45f856b0b96053433646698f4617dc2e588bf0ad619a2335c7a3029a172c2b585f70cd516262c48b9e811b2e7c0468b96813f2e7c5c7809f172d05a60b48b8e82c7058c5c74097973e025c5c8420184022e420fec1fd172102765cf8b8f013a2e42630cc93171d023e5c7808f172102665cf8099172d02565cb80951721059e0b38b8e814302845cf4091972e02445c74085971e02145cb416d82da2e3a051c2f703b2053405140a5829a07642b580a487df0e1445f814d05ee0d6c1f743ed85ee13d41c2835b117e0fb2163c2f7058d2ef65d28bbd175117762ee8ba08bc317845d045db8bb62e8230ac615174517062e08ba28b8b17dc2e585c48b8f172c2e34c518bee31445cd45c98bee17222ddc5bb1741177e2ef8ba08b7f16fc5d145e78bce2e822e1c5f70b96170a2dccba10b722e8a2ecc5d91741029e0a6856b05ee029a0e9c1d904e2074a07ec35b048e172c07e40f5848e0d6c0a680f481f30d6c2e5814d01f1051e2fb814d04e2051a0a2c38504e205340a24149870a17dc0a6814882df05bc5c7429b85362e5214ec29d172905c60b88b8e82ef05dc5c7463b8c762e8a29ac5cb0a69068e12381a2834307640d046f9973e1be45d446f5974a1bd45d441cd839a2e520e7c1cf1729) (ReplayFast.packedGroup 6 0x1e8c2e580ab173102a617b856b03b202a21b8c2f70ad605341b84e23829a09c42fb8eb89b7f2e845d28ea9173d08265c88b95171e08245c94dad97522e646df8b969b032e441388dac92ef25dc6c08ba49bf32e645cd8df9172d37b66f68ba69c372e8c70d8b9499d32e3c6748b9698ff2e3c63f8b909c272e547098b929bdf2e3c5cb8e49172936ae6f78ba69897312c5d4492b92562e446d58b949c2f2e3c5ca8e251745381e5d48bab1c0e2e42707cb911dde2e3a706cba917422e7c7118ba29c07076470b4bfd97462e5c5c78bfd1735026e5c88b9b172e2e3c04d8b949c032e3c5ca8e031745372e5cb8b9b171e383c5ca4daf971e2e6c7008b949b532e845d18b8f1c1a2e526cdcba904e2372c5c84d97975236a45ca474797421d1c5d54d95971e36bc5ca4d7f97522e846cb8ba699932e441388cc89a972e9c6a58ba290d72e9c4358ba099072e545c88c8317390dae5cc836b172d31a65d08c69173d358e5c98d631739214e4bb8853174935ee4bb8d7b1749347668e8b949afb2e3c6be8ba497e72fcc5cd4d5b974e36545cc4d419a822e42332cba7172e19945c748a9974e22a45d14c679752319c5d24d1b9b362e4a666cd1b1751318e5c781d9199a2e5227ac2f703b213d46314d55974e356c5cd4ce18f46172c4bb8ce098fb2e4463e8b8e98432e9c6108b98916b22d45d148b7916e2e6a451c8a3174d229e5d388a7173522be4578ba2916322c45cd4bcf979e2e9a44ec89d174d25a64b48baa92d725ac5d5496392c62eaa12bc257172509861308b9284b309645c9419b83362e4a0cfc19f172506760ce8b929237246c5d4491d923a2ea248ac915175108be5c9822f172908c65c982311729250e4a18ba8983b2ea460e8b96928b25145d448f391e62ea2475cba911d62eaa4c3c98717550a361468b94851f0a3c5ca43b7876e2e6a48fc91f1751246648c8ba88397072c5ca44d39726134c5d548ef975223bc5d548f591ea2ea2262cb9d098a2e4a122c2710489065e0cb8b90831f2e440c78b9283272e440c98b9283232e4c0c88b90833306645c84195832a2e420e4c1c917212eee5c88b9512562eea0dfcb91037e2e520fac1f5172107065c881c1172911e65cb8479172118c63188ba28c5b18b45d146198c322e8a2abc557173d154e5cf8553174515762ae8ba2922f245c5d44c4197562ea45d28c41173525964b28baa91772e8c45d8b9a98af2ea45cd8ba518ae2eaa4b3c967175525264a48ba8928f251c5d44475973a11d45c8448b97222e742458b9688f72ea423d8b9688fb2ea423e8b90890f2ea42438b9689032e442408b9c890b2e442428b9689132ea42448b9089232ea45cb8491172107ee0fd8b9089072ea42418b9c88ef2ea423b8b9c83ef07dc5c841ff83fe2e42247cba91722123c5ce44d1975613445cc44c39732130c5ce44c79756131c5ce4c3d972630f45d544cd97562e4c2668b9c84bb09745c945038a062e7225ecb93097a2e62260cbab09822e4a25ccb9309722e72388cb9f17521c445c842bb97320aec5cb42c185822e5a15fc2bf172d0b0e1618b988b2f165c5cf4c39975630e45d44325864a2e5a193c327172d0c8e1918b96856f2e5c15b8b9885732e6415c8b9686570cac5cb42bd857a2e5a239cb9d08e62e5a23fcb9708fe2e725e2cba9178a2e5a637cb9118de2e3a246cba9172e12345ce4bd197a22e9a5e9cba7171e2e5c5e98baa838b07145c845598ab22e7a0e3c1c71721156e2ad8b9e8ac315845d14087973e021c5c7408b973e022c5c84089972202245cb40839722020c5c7423384662e4a11cc239172908ee11d8b94845b2e4c1168b94875f0ebc5cd46258c4a2e8a148c291172918be3178ba28c6718cc5d141279736049c5c7412d973604b45c7412f974604bc5c74129974604a45c7461f8c3e2e8a0a0cba302822e6a09dcb9b02762e8a092cb8f024a2e5209bcb9b026e2e5209ecb9b027a2e52095cb8f02562e5209fcba3027e2e5209ccb9502722e8a098cb95173604c45c74751974a1d445c948ed975223b45d54707973e1c1c5c8470997521c245c8470397221c0c5d245638bee15ac2b144d7848e13d41ad84d68f1b2e943c68ba28aa32e8c2a88b9e8b7b16f45d145b7974616dc5d046238c462e8a310c6211745189e3138ba28c5318a45d1462b8c562e8a309c61317452ec65d18bb1173d15565cf85551745157e2af8ba2826b2e8c5cd8135171d22965d188a5174d22b65d18ba7115a2e6a0a1cba31736050c5ca413397462e3c0998b9491572e6c4558ba682cb05945c7432186422e5a0b0c161171d0f365cd8b97079a2e3a1f0cb99171e0f845d343d797322e741eb8b969aa72e647458b9a879f2e6c5d383cf172d0f9e5d38b9707ce2e3a1eacb9b174e0f545c743e3973a2e3c1f18b9687b72e645d383db172d1d165d28745172516d65d085b517451e4e3c98ba28f032e8c3c08ba4846b08d45c94c2d985a2e4a2fac5f51741303e5d08ba5181e2e7a613cba9184e2e92614cc2917511ef63de8ba498bf2e9462f8ba88f7f1efc5d24205840a2e42101c20317211c365cf870d174907e60fc8b90840f081c5c846fb97221bec5cf46fd97221bf45d446f7974a1bdc5c846f3974a1bcc5cf4bc1973e2f045d245938b262e7a2c8c591173d16362c68b9e8e1f2ea45d2870f1721)) (q (ReplayFast.packedGroup 6 0xb2c02e4fa58aaa38342ce8db10f2a2e427d1c7210f553e862aa859c9f3f11a46934f9d8fba260a7cdcd250f553e6660488d49f2f1ebc550cb0d15462a847584f95977e33bc46a4f938aaa18e27c8c86919dd3e3e2cc859d0d2214d27c6c6ed1f113e2e66b863c9f132f141964f878bc216627c2ccd71f071e7c31e4f8196063d565c18a5b1ea93dfe23685009efb1e7c31d4d6596be35927bdc6cf0f5d3de603f8831062623245248b6b16853dde2db8f758ac21f4a7b9cb031ee32e0c52d4f6f866629b27b6c6c90ad13dae36786e90b3d3da63c28ba49ecf1b146274f658e6e19fa7b1c6cf0f853d860e18d389e9f1c3c63d4f3583860a62788c50f0bad3c1e077800c8c2f030c006431d954627c40aa42718bee204a0cdcf111e92307c466819b1e6a262c47d419b83363d244668c1f04e20c7447d8f0900be05644f68b47160e1ebc2c7c6e90dda028218ec19b192621bc7a488cd183e09c44c2898912ca163c3358f4f063a10642118f07065a2ee402f8f591da90c767a7866b0c2e2ee418e8f591daa01ec242832d053e3d7e27e8f5d95323d6e5c18a5b06cd3d662758f518f3e269218ec317063a10a230bcf4f0cd6204c30b89a49e9f1ba44078f0900be22ca7a3c26f018209a22c7c64b1e8e2484407867f1e0e3c242c9858f0d453d1e7a38bb9022605544f489ed17062d1c52d8a09160e3d3c7a884851eaf0cb47aac29f06cd3d4e11682689ea33c046cf4f4f80be028418b831d08da1bb42148f4d82f607ca7a3cf090b16204a6ddcd2f02a9082e383820a84e309c47a48c1f1316233479a88fb901e267a138cf490c9e196c611819b080a3d1c1388c1f192601ec23686ef02b227a44f689eb17062d1c5b58a5b153a282455c81f103e636ec0be84f706ce0d8c21b849d07f629bc5ba8a2f11f60aca6ddc07b08da1bbc0ac89ed168e28240f989e917062b343f884051d96290c2e985d70ce2169428a8dba9e9723a449e4f479e8e3d265e88c1e9e8f313c3c48c1f13122334490899c84e33d1c5d287bd136e1e2433f819904e13d1e4b287831dca1efc60f88cd1e66203c4ce4f45822605527a1cd1302a93d0602f8b4713da056279fc04d05e93cf63ae874b0cfd3cee3258f3991aa229460f4f37820238620cdc19b17a53cd620a841d06493cce20d842506493cc64348d369e5b19f435c8bac9e531b3c374859c8ccb0354070800c833719940cd8f089e47105420e83229e331074196419b9e46199478c8f2908ae199c0cd88bf0dd2197c3d78b0d15462a845818b83159a286c329840507fa3cb400680af09fa093c24f8f2f05ea13ac3f885090cea3b2a797cbb9183d3cb63328f2908a20af41964f2b89d613f2794c667117e199478c86e91a4d3c9e5518aa10a013c963cb8242833719940cd80d501c200347848f2385d6307a78ec4850a63064461d419b917e199432f819b0832108c196419b82de0ff461e83ff04ca09bc39880c7048a3c241fe8c3d1b9605bc6ca812b057a066c01982f504de1f343ae85309e330ffc4778bc5129a3c244078c1e9e2f1a541374f15845a0a6a332c66718de0ffc3328f111e2711b46934f1187fe23bc5e2894d1e1b245460f4f0b88da3302784c327082e0caa783c41908460c92781c5fd0b993c063b589a49dff038c45e4eef868a035c62d4ee9868a3b2276dce6106593b362aa863c964b2d1c59288049d97175c2888b9e9d8714dc2c04ebf943e2b465a38ad09d731cdc1214eb781c633a4710c00d05c60c9a5e5c0050f9601a47764bab826238625d4c0af001929c65bb8a7107f52e8e3d78bcb04a52e7e2eb85d30a2639da5cdc2b717272ee41924b918df21c1433f48b39c5e05622e5c4270d4206822b5cba311662e6a299c5cb0ad614ca105cb9f17262e441058baa92ab2ea44aa8baa973b2ea45ce8f1d1725264e5d4899317552e5e5d48b9f172e38845d54b959e322e7214ccb9f17220a645ca4ead9e2e2e725d2cb911e2a2e92754cf1317493a665cd8b9717562e947888ba89d2b2e8c7868baa9d232e945d48ba31e162e7a745cba317563c245d24ba197423c1c5d14ba797523c0c5d2494f97562ea44a78b9c93df2ea44f78b9c93932e4c5c889c9172d26fe5d289bf175518de5d0863717452e665ce8b991d5a2ea2049cba71732024c5d24d37974e34dc5cd4e6d97223a545d44791972e1e445ce4e5d975239745ce41d9972a2e940ec8ba91cda2e72730cb9f1d9a2e5a728cb9d172e39845d5489f972639445ca431f97463bfc5cf42479746227c5d3414d848e05342e5831e9d032e8c2e58ec28bef17dc2b58eca914307640a6856b114133be6778ba69c9b3a045c84271972209c47268b969cf32e947488b949b2707646c98b94852b076414a8b949ce72e5c75b8b989c6738cc5ca49c79736271c5cc4e699d322e62170cb9717360b845cc4b8f973a39a45cc420d971e2e441068b9890e32e645ce8871172d398e5d38b991d7e2e8a3dacba717322e5c5d187b51749395e5d38ee917310efe5ca8e7317490d6e5cd835b077d270e5cd89c31729273e5ce89cf172d391e5cf8e47172113861ad84e1172d392e5ce8e4b1755394e5ca8ba11ca62e3a1c1cb9107062e72724cb911cf22e5a712cb99173a3b6c5c8478f974a2e543c78ba297d32e847808ba28f472e845f48ba485ef2eac7318ba48157) (ReplayFast.packedGroup 6 0x16542cf804f0ad141d638e87751aba16cc28b89bb15912e765ce81b120d141ce0a2863aa0e334ec5c54b9d836235fc43590550a163fa44678cfd129a2e743f28693110a19fc82d884d084e41844ce4de59bca407a832c48f03623fa4832870920df41a467e5065891e4194836d05b20d22532835c2311a7141a648c90679ac6141a832c48f098a141a831cd150f494186395873704d1417e0c887baa0b71f9447f5055a0aa416a82ec5510b29416e33c8fe9122e41666768cfd0fca120c47f50558d7a41344678ffaa09b3fac4f7850aa06340c44c14feb89723b1a6bfc1b11fd21f443e688851fd624544518d7f1ff71ae44d24d7fa09a228c3e6867f1ff61cd46bf504d922a1f3434786930d2a25344f78ffb097212cc134504b8b3239fc2fa4feb9fd21f340d890331fd6413447f4feba09623d482a8cfd123a3fac20150578cae40ba82ad04b13de3fae25c86990f9a3fac2598ffaa0a719fc3a4823720a309ac13480270341413e11b826aa09b106c4a9504b891e254a5dac6a1199106c67f48bb507d206c43e887cd110a410e32f8f94a06b05fc0c088e6836340d45da83e910d606c445f88d510961f4c3ea87e50fce410c367904b18061eba825d04317221c6c36787af16062c345c18aa31436296c543824f04a60d9c1b1817f02fa060419a833106664126507851aa0870fa445f88d519da167c2ca80870d8e15a466b41b19fd22ed481a86eb0f5e2c0c5c18a5b07d20d9c14f81b11ffb1234192832d1e7e10041fe8edd89be14120d8c86b206a1bac3d78b031706296c1b18333066a0d9c50d824f159a174c39285d7161a2a8c506807f1dba207c18283c903e206c47fe4edda06a01fc375886b176a0fa482188cd0f5e3b74820813302ee05d40549047803e03f2822c9a1122e318a821c07f0dd60fa446a86530f5e41065818b0717062d1c5668abb0b0214ec81fc5391d9540f6150846320770d9c1898a5b1706291a81cc459062140de09785669dbb2c0c5868b0717062a8c5a38a1b14b62b345278abb049e094c1b385d70b02085c0be82a514da0c4422c83c90a8614fc76e4d5196ea354281acbb51f470fa4814494b96ea252a63bc5a10e7d2ed67f48bb510d631dc2478fa3206a2a8c5868b8b1ef634c281aca6313e20d9c0ac829f00be01f41f2832c9f47123c32b871119fa34c44068b8b1f7639ae551805f13e205626ecca1b170627a40aa4d319b6e31ea63bcd31066a0d8c63b8a5a9a632ed44358fe91cd63e8c735824f04361fc46ec89e913da2e0c5a38b071a621e9c3b5891511462692818c8d7129934c65c08a5b1a622bac57f8b170f962f944c14fa384a606040be817f049e37644f489ed13ce2e0c5a38b8d14b62c1c4e6836306620ccc7d19030a06724546765031845614245088b5f13622b9c0028d310cee06b4085806105ae1e9c3568046a05f147c2ca50278bbe16d4811cb910b2939ae50d8c77970627a46ec4bb598ee37644f489ed17062d1c50d8a5b159a2a0c583824f04a60d9c1b185d30bae1c9405c817f02fa06043f083350662283c28d86eb0f4e35741158a1114262d7c59c8ae7158a2ed42d94d5d8eea1dcc571c5b30cee35745614a0f954a2aac5ba8aff161e26a45378ae3141e28dc3e5800507f619dc11582b309de24247354dd99e1e05640aa805f00f2044c24683e50c962f9a63bcfe9091e409c81483e511a631ec46b87e51bb231dc5c189e902b2017c2cf82130d3a00bc29a4dd980fa05644f48b831436296c566824f04a60d9c2e985d70e4a1a2c00c82a11bb2408a816cc7913d140ae5b989f2a053123c2855027891e1b3c38886fd0e1219fc38d9023204b0f94285502380fa05644f489ed13ce2e0c5a38b8d1436296c5668b07139a093c129836706c6174c2eb87a701721a2c00c82a505420cd46eb8d4f14da1ab4358810b008d40867678b0ca03f043c0aa4f6f87420cd47b7501d8f76406e0d19019842200843dd50178e223fd44068cfca02b04e431d50138e1e1f0a808c7810cfd06d6088807b02a206d44f4867117062b347655001917e01fc800500f8ed624544ce500d8ba61e9c2d0876b0c69402e4a68cfd11da1c527fac5951fea1672802c5d3200a175a804ccef122a401e4b3899ea00b39dc15290038fb20c4a800c6eb17ea194c5818b0d17062a8c5668a0d1d963ffe0d581f09ffb06b46154ffb99de3fe648a899e9fef002400580a30b3d3fd601285349fe7155c2ca4ff1929230943a1896d1dc93fbe15083669fdb01e40a84feb84d609a401385ca9fd3307c4348cef122a267c4c289671fcf27bc4a6435390b612c41a94fe595363f8e5b58a489fc316742cf88090fde1f4a534cb4714d13f7e48c894c9fbb0cac224820e9fb7017c03d847906553f361b783431f993f6639986389faf10943f682c89fab18f431c87330b8d3f4e73083269fa3216c25883589f9f1cf41224fcd88fe0c92739c0211ce53f2e06d80ed00193ebe5848faf11813f2629a859a9d730a7475c80ac9cff012473f4fc789c21fb41924661877219846674fc5809200327e1c04b089d3f0623f84e09f7f04443074fbd917636627ddc7110b393ee615b848506513ede00886871a9d3ed640582f29f6701e44178fb182b23bcc4644faf96162d227d6cee5133a245c6274fab890625527d4c4691a593e9e0f88311034a)))) (q (q (q (ReplayFast.packedGroup 6 0x5d406b8ce8a18b06a40f850c39d5e260a860c18f04c942d685a83df1c4942fe3d587af0eea1ba432550bd89160caa85bc55b0b3142d6430886d0fa60f7c85b88a3216a26dc76389a512462e3a85dc8f7027e18f21accc5b04ca08b41ac50b99052305a85bc86110da1f4c3f88dcf07be06c485a8c211cae308c32781b5022211bc0a889e913da2e0c5a38acd14123bc47654c21984201ec61150b583620f7c37687af161a2a8c4f88871216701e40ac50b187f623744bc50af9202267a4d4c1f11de207cc0d481a7000a26a44d68b7516ee27cc5ad89131276237446d818ca15b0adc19650ab8ba6175c2d285a70a26145470550038fc2400a48ec2b71f11130e5c784c3123a33f44a6869311fd42a62648ec6a13f1dd46f34bf5863a2c320d8c1b117330f7c50a4a178686386250ac50b17323b1a0ecc42118f506c60d883d303b240a2453cbc913d107660d883d3142a076409888ab1d8e142c70c84a913dd07660d883d3142a229c0ec88ab07a6235445f86530dd62fd45818b8314b642ac03f9041103e40041828366942b06c484f8a17215242b403c815913d22e0c50d8a5b159a093c1b185d3094602dc392884704560d0450a8aff14a942b60d890aaa15306c40ec83d31156235432b90598dd601ec4594a17a13e07640d88a17215242ac856807920b142b6375807b02b227a44f68b83168e286c52d8acd160e094c12783630ba61e9c0c082170436211c6ae50ab87a641e2854c6570c8a1bac03d82d8a13f06c41e9904ca0b3192c7f4c7750775285e0d883d317e5229e435865f114e235216cc7750222345a0ecca171fd206c41e982d91d8e142c24689ef091e12a482c88cd03b1285e0d883d3205206c41e98a1720f312342854a1783620f4c50b810120f2044484dc64f210b22b446a507983620f4c8268fe905b221ac333817502ee007c07e80a9213e426a50bc1b11156285c50d8b8313d23fb483c507d95aa298e5518a62a0b3142c1dc8e1908ee014c1794a17942e06c41e988ab1ffb41e446a80790c9e360c6c3c36319cb3dc44f44a1783620f4c8268fe905b221ac12782170432094c0be817f065e285c5af8a51136621144238ce50ba5285e1e989b114e600141fd803508560bcc6aa49b3849e086410b834085b31f443e688a7110a196c46a41b185b206c432d89b3184a1d046134a0f854a20ac81d49b390d6196c7f487c30f461d3448d905885b30b640d8848f1366413438788d320261f0483e8cfc936706c4387848f1fd240a446990130f821cac17287668a9326cc0878079029e27a44f689e717062d1c5c68a1b14b62b3454189cd049e094c5ce836706c63fbc10b821b02fa06041528335141e29b428d85d50b662b0c5af8b1313622b9c3e580050cee069c2a4804685b3361c84281b11fd20b647fe90a907d242743858c251e1e1c6c4f48b831436296c5c0824f04a62e741b383631fde06041528333142d42a66c382d903620762770cee11d422ad456c8ad70db2423e5c18b8d159a291484750a585a20c420ecc1d9213b26dc3e04ffd891a409216ccd87210a06c47f482d907d2427484f90a7214a41e442588850f9a1fa47fe50a782f205dc05f80fd000e052a852c0a9208e428e0ba90a18092052a84fcfe90e1641e43e187c110961cac44287670f9a1f9c33c9076a13b06c47f4908505b206c466b90789edf3dbc1cf509b8e163a4483c862d048e1f9c2ca42d985b226cc832c78d1d2126ce087807b1e1e27a44f389eb17062e345b58a1b14b62b344e68a49049e094c5ce836706c6175c2e98217043605fc0be83350fc216cc5618b5f162626c45398a3307f60acc22c89b285b3043c6c689e913da279c5c18b47171a286c52d8acd17022a0c4e6824f04a62e741b383630bae085c10d817f02fa060419a850f0fc2283c832851b05b22d7c84ccb791d4b25844bf4d879fd242140d8866711a6308c3278f0f00f6044c4f489ed13ce2e0c5a38b8d1436296c5668b81141228a4532824f04a62e741b383630bae174c0bf817d03020a7c19a83330a26168c50b8d871d9606d436c87791abe0f226c3c1130fe2225c7fe8ea514da09ec1d042d9962626c453987cb000a0fec16c853b034e011a50bc22b1306361c50b5097a12630943a290958f0a1efa849c7c30f821d443a290918f1619fa847c31105a23b2a846d087184a422e3a290898f021efa843c7c30f821d443a287870cfd421684288d3209942160d8907fa0fe420e3e190818f821cac3a887890cfd41fe6128745184d41f639587510d8619fa83dc70b0b3d41e61f4866711a9419602f8ba700f6308c2cf50558d1600640c64d7f8e4a1c741424b9d86620d8a4d9c33506661f2c0028a6d034e0c443fb8046836335fc43581b120aa41945ce8451091a27bc25c8ec7119e0fa4469807902b227a44f68b83168e2b345048b070bae174c28785a120f226cc3d381f303e240343b5817b034a268c31d889f096601540a280bf04c926ce03c815913d22e0c56685d70a1e27b45a38a2914b6126c36786e10dd616542aa859f0146003c00f802104ca0854259822f1346043c3b582850352069c4d98005207b0ccc1b14a7794ee0fea4d9c9a913662dd459c8aa514ea146c1fd87d9207941e683c876b0f4e1b3c3759076a0f327bc22889a5128e41dc37587a703e21dd40d2889ea0ef) (ReplayFast.packedGroup 6 0x169410c896116f22d7c58989b117952b6e527807f106641020dac207119a42d40d881b510d2307c3f88adb203e27a44f68b83168e296c5048aeb18461bbc03d8e5108de441a575d0b5040e06c446681b510d2307c56d901f13da2d1c58389e917062b3452d87f110de1bb42eb87a70eea1dbc3b9864b00f6290c288867715d62bfc58b90eb0f952b6e7e08ec70a16131c25d835b093106d67fe82070362412487f8c230c9e1bbc03d8111148605444f489ed13d62e0c5a38b6b159a282455c85d31dda06d42378adaa1ff42d40d882072092438446690bf16062c345c18aa3170227c44bf90b312ae142c4d1899f08e643fa7fec1b1040e293c23790b5226a27a44f689eb17062d1c5b58a5b14122c1c55c90bf1846193c377807b1dda441c10388cd216a142c5278ec71ac63ff4221913b865e3552824d0490cad44e6763850b09760e0a164c2c9064d44de0d2828a9f833b1c5dc84c709763f0289ad0b3149d4496352867ea093196c32f864500f64122890c9651339423e28d896116e62a9275ac0051d6a2de2400c6bb0b31098e26384bb0805081e4008207216a3e5413191331d8e44846b14ee38c6a2b5e3c9867e840f3e544008263013a22a40d88c6f1066017c5f9812111aa222467787d515ae4494771876b0f82081c2854ee3961214447714ad7911220cc37186d722561dac750850b15b22b5c228908ea26711d428551318f861efc897c781174944b646a88090b3144ae36786e90f8144a610a824e9edb165c7b68ef8a24f15440eb51258dd2410485851239dca23f41344a078e1a1f0a131c801140e42d47ca826322432fcc85388a8a23f1f0c3df90f78f062f02131ca07100205dc0bc8665149e0154097812d1f2a06c446a8cef0faa1f9c2cc807f04c5428e36786ed0f85352612782891aee2862506c5131a923aca503cf49216a06c45068a071dc33b1c285841509be100424c4ed982fa094a56dc1f31de2060473b4a07941a3e545f9805f100206c404f8ce90dde02bc454812114862354444850b15b628145048a0717062d1c3bc8acd157643da56dc45108fe126c88e4a07940a281c5c18b6b14362b6c12981811d412b7629e8580941b3e545f9805f100206c45068a4f0152235466b8cef0faa428c131c121111220cc23786ef20822b7458485111dc21dac76382630f7d2c262eb8ed90b052b763ba8d9e949f3b1c4e78d62941b3e545f9805f100242d40d8809f010e3184332800d02ea02bc0808129018e23544448cef0faa28347638d63098a142c2238a4f0ea21d146bd867e949f099c88f87c2941b11bc37687750f522c345838aa3168e283456e8ef103e2183c30881a70b4a38b43fb846f0dda1dd43d48b0d16122a8c5858a4f16de0c4418990b9054629b288fc695034144760f881f30352069c0bf817d17b9399e73385d2a23714442c15119a22a039406c88bd222f31fc0bb511582f205d40938c7ea2270a7c01951118f4617d2887c5f10b3144360438c610b22003406c85f4a21721a469b88d49c87390c51c51098dd222ca883d0c5079144161dc899f199e03242588356a2072ee4192832b09c20af433051018a16268c4cf847521ff1b0c4944f23842630ec79186bf05c6075a7f5c50b1fd60e0a87ec7bf0f8643ee3c18ba4a09304443ba9048a1f30ee4763850b09520e0a400c8a9022220040d88f9511aa22244518cef0fce357c87a90f300fa054c4f489eb17062dac5668ab91d1e1dac3bc87c10d9e43de7768ecaa1eb04443ba8a749d1f054c6ba8e8f13d214e429e85a70b462e0c6158acd0bad43ce38687c120ee43c63608594a1df1c343e1874f1fe927f65af89fca1db12a41ab50e7a10e422c5d250b18dd21eba824c6e91a2d357e245850a962b0224171832a95d319ec3894a7597ea1eaa532c5990b72391a41bc5230b3120060d88f9511aa22ac66b810f02aa27a44f689eb17062d1c5b58acd14122ae4400807b0dde3bb40da8ecb08de3bc2400d0b51f2a235444488ab19ae228c60f810f02aa27a45c18a5b159a43ac5ce89eb16d629244f38b8d15ae29944f68b4716da2a0c50d8cef0fce1f5487381b1106e184429b859900be29d43e587f71002200c2378310906f2e743b587770f7e1f045e085d70ba61d142d38367049e094c00b817f0d164122400c10f1aea3a3c29b88370a8a200440185a30b2a0e8436784ef0a163abc228893c94eb05544f48b8317022c4c58a8b5f16722de45748a750eee1de44b0867711b6260253acb15167229d45898b5f16f205544f68b47145228244f48b83170235d474785370b4616544b086cf1abe42c2875c33506c538b63e5854d1c5a2c4241bc7f70f9620dc5878b75165543a616882cd1c51439e46a88ab19ae37963ba8de4a1cb14dc2cc4aa996722aa26e9cdd30a35438e02f8158a1c31f443e688849c9f240472750df8d721c5a867c4b9048942d61ef90b51c49083610690d8a16b42d464983df0362433c4668667117e21c4376883308de1ebc5818b0917062c2c5c08b6f127e24044bf8957133d42463c29090a1b305dc86c8178a1bb021c6308d95001a035c0ba50db9bde431c86cc0e31b29432e86a8c7f02ee432c0bc50d781c6003286ac0d7025205d2869caeb0ced434646e8982a19f0f7c72b50cd8f1a18f2865c0e3025e0032864c5d30b4e169470550c782ee)) (q (ReplayFast.packedGroup 6 0x2b065bb8b4e95472ddc5604a3196ee28c2540cb75150128ee5ba8a3a88832a8c22044139546104a05ecaa30179011e551804694472a8c51149d5961627524e8cb0b13a12b4e5858ad295bf2c2c56f4a21961628824e6cb47139900765a3801c95cf2dac57346b796d61ada4efcb6b13bd27165b589c4935b2dac4d64849970621223f1cb830fc51ca65c1872893a72e0c4e94ae5971a2b9253fcb8d14fd27765c689dc93832e344e0484996662122402cb2710092bb6594880495cf2c8c4024ae5963e2012543cb2110091f8e58d87e2950b2c743f147cb96321f2a541cb110f952a0658787ca8e532bdc3944a7f95ea1ca235bcaef0d6d19de576867694fb2b9c33b4a7b95ca19da220ca87088129ce542844093c32a0c22049df950211024eeca7d0881275e53f8440882729ec20943fb94e60fea05ec9e1017927564ef80bc93a7277405e404793ae011a4e8c9d5008d27364e98046938b274402349c1939a011a00ec9c5003926b64e0801c800b26b400250178f9a405a5cbcbc5172d43763e691028987130c2654fa5827e3e92785c6ed1e15414e1ff90529f9b0da47e648538cfa214a6bdc67d1af536b62108daca1b3231c3274eb7879a3ada170c3c305c1082612b8208977b1b3c5de45938b2644327fdd0dd21b12e6e1e18b9a9fb71af47fd4d5d8e3a35727e3c07d1fb538363208e0c9ec71ba47b14f339e663f1a5c9c3cd17250d6e200835a9af31bb46bc4d7d8dda35f263ec46d18f90cee276833a979719245e5514d8796293a8a5c3cb1d8d436e1ec90daa18f0f648635149878a38928a3c3c5142945161e2850aa2870f448264fb783c63eda8a0c64b1cc521c61eb8870a27f03a46d4513d8286386a89ac65711a9314e37a8c529ab7354c6ad4eef878e3bba883c0d51c253c1600b8f049c071b2c70145498a920fa482151019c1e036463f507184ce17d41188bae8a9306c42a491090cad152643588a30a9111d623a90708a93152443788d507a6044c0a98de721ff27a487cc76b17032e0c5c08d85134543ce82b90f1845e3d863ce8f60a1171cd44ba4a658aae2992825ce4718213d4609e800c94cb1bec2ca454990d621bc0da81b1114a15241f28f512212154c532904b0c7217bc84550ef827e003255cc5f115721662783c0dd1e0d42fe137909f832619fa838c1c1089d3d467a8879f134618f44ab810112fe41c47f64f51901a3d42845c5990272391a82bc75b0e9219fa825ce8f14ca18e42f8904a8ac3158431c5049831e099a81fc1c105393a3e2a98a650c7217d409c813f1bcb148c0064b9f84de09ac0c7822d00192c4e09c800c959b3dcc1b14ab98bce39fc31c4a1b8bce18ea4f6c5b90c71152643588a511a906d60da83e507d2234c4f6854900be01f4754859d0b3e1f0c3e086c10d2e1ec6395867e8a9315244f681b507d2286c1e9810f11a61ec44348c1f0fe2054c4f48b83159a2ae45d2874321f92ae655c87c30f82313c35286c11d9643ba55cd1311d16296e3a18ba48f6315244f681b507d242d450d83d3021e234c1f288cf036243843d8815313d227ac5c18b6b159a2ae452d8b1310663bb481f858096273c448794a5b82a627a45c18acd0d9e1f043b585d70a1e1a0c87986d7173e225c74747b1a26229243868ba50dee1ec4396863b0c6a01542b34a498f1a1f024f6c1b507d2286c1e988d30362407c4f489ed17062d1c5668b071492017c3d785d70a1e3daa524c1b507d20f4c6f290b5036a0fa450d83d3203e27ac5b58ab913da2d1c58389e917062b3446983e5119e06c45248c1f14b62c4c41985810a6e4032589cb1314b71b3c37485531e221652524d01f13d62dac52489ed168e2c1c4f48b831702296c5ce83bb0f5e1dac3b787731346255c4bc8933125e3abc800c2cd0621286e2a481b511a6286c7e0cfc1174a3ff63a090fc9f831f0c3e08ee38f121e8a6a5c78914df24844d24a1b90d615240da83e907a6234c1f288cf143637945374b179706296c1b14aeb859a0e62537c07d00be154c532859d0c6a1c1c37d8ad6943706d41f483d3021e286c68c4a658bbe299250dc1b507d20f4c087909f03621ba4367886b036a234c46785530b2a415c4dac5df1a963b8a496c9671dc9152657581b507d206c41f2846f00f20f4c08788d3216a24b47f689e913da27ac5c18b4716d6286c52d8acd141229245ce8fef1de229bc2a4836306ce094c19982a30302401440e89b494df2c5c0f881f303520fec5378b7513e641542eb4bcba10e422c5e04b178d9e1bbc85187c10ea21d142eb867f0a1e43c2496c1b507d206c41f2846f00f20f4c08790b510d61fc47f689e913da27ac5c18b4716d6296c5048a8314920f240d484ef059a07c4188892d08812c4e2a9900c95d706c40da83e507d20f4c0878adb8dda2aee7178fec941b1a5433f49f18092051400480a29363333c064835691f70a84189420783561dcc14541b5840e233485a81b1036a44e447d89b10cbd23ee10381b5216a23340d888fb0cb626c68708ec72202142c256838291f7081c0da88cd036242fc5818b0d17062a8c5c089f112fe407c4ab90f911f644020dac207036206d432f86671362307c72887f108de40024d8c1b1040e06d433386ed0ca622fc32f90bf16062c1c5c18b4714362b345c08abb15b6175c2e9824f141a25fc28a85a30b4e) (ReplayFast.packedGroup 6 0x4a461b68326a51f115c946c4e709fd4a2e3ce829ca5130adc1915225927e48942c05287a46a0b7a942c00d1c924a0e15c832ca503115c93fc4e909fd49f628084fd08c2115c93dc4e51c7d49e682192691f2a1914884806500e242c45818b0d1ee2341c69d84fd0a0205542308457020e353471f9277893a0d8a93ac6e924e6019491fc0710f5e48fc586527382263462938c26b187a070469c526f95fe48da936c21318761afc0eb526b85be14745558a40a4d3410c934807b0a9149a6821854900fa357a92fc8dd24bd499e08992659c5e0552931c77502222fd43d652618ed61eb292fc4651281497619a8e5ea4b701f42a4525983861e6c14e52578a5e003292ac1bf0019494e3ca879b0cfd49460d180070291493e24f822aa49b3dcc3d7524b845a3922924c6950e25491e19a839ca48b1f748b852439c3a1602920caa91b9148fe6838d3b246e05540828be2a47b0b8c09e8ccea47708bc20152399c7e28d41594d87820a0ccc6c38154a46f13f4280842d09c6118453b5235800a28f2919d0b912822fb45559170a4630644201522f8a72389a916c84312fd48ae58a800ca45304040aa515f9e56457c54f52278b7218ea912c6b31225488e5dc8f09064e13846aa829f08a20cbc280835f2443297c54e521f8cf215a290eccb90a01486e729808718c246146ca8174a41715549055219a4321e8c37a878b0f8148663e187bf0f0a30924ffc1bd05be28fc4ff5217865a0ae46ca5215895e0d5a880d1011ca52bc657886f0a42731a445e521185560c4a907c17902ea483663088bca37746ec108520b96ea091a904c117240f085c1444a0394062d92902c7811849480e3df85e51b6148060418176a3ff0604129456190d622942b051fd82fa01d40f951fb91b6260a8fcc8e90a3a2aac5aa51f7842e30ba2b0c65f0ac221aa8faccf513e63c141b3446788ce47ce0bf81f2a3e335c419151ef88d213fa8f6c0070012052a8f5c469197547a663f81789d9b335c3cf8ecca3cf365409981250a46318463485f50b32479c2e45135a26a228c43550b790d617c485b51e585460d9a8e6c4eb23ca47328f3c5570cf61c5a8f2c335112a0e7a164cf09059115862f380e5230a45dc2b051e38a5a19fa8f0c97f13061ea446d88d90ede1dcc6e48e5f107a21141cf4e4f8622393c49f51df93f22d928eec9b70f7d476e2a791d995622d8a8ebc4e509d247566ef8b651225474e27583bca3870b348e151d182663df28e7c6ed013a3daa8e6ceb1152e35dc54c8c9509d60a2484cc21b043229f484c51cb8dd23e5a8e4c86b1146352c3d151c7907a25fa8e2c07f03e20c4421d91c385a2244a8e0c17902ea049c67451bf9a0e3caa8dec2a3062546ee77c8481034546e633e8712a36f1e8c3c491b58dee1f028d9c331066a38a28d8caa91c7d46be3c491ad8f0619fa8d5cac714a9151e585854715ed45168a2914b08e62e3a8d4c6cf0dd6123c63d51a79836333a8d2d0fd0f7e1f0c3c486910e31468e03d86ef233146860298051089d467e131919d923233f27e1c04d1f85466e5dc8326a33320b42c15155809245528cbca6b07394656448888d17d9464e6b8919184c614128c7c1410116178632085550bc1463602f80a1231745bc0ac5189800e002c07a5187800e002c07a8647025e02140bb518581ca0364006518382820b8c6675181918a0f245318b4aa2ff259433f517d987245ec4cf8987129945ee45a88af0fa545e6144828b042e08640d48bdca2ef04bc094800ca2eb3ebc3d5517397821ee259bc89b16162cda58ec079163945c6344851ca2df20b48b6cebb22d72d244654b6b8c8218d431e85b91cc22daa8b4c94f0a09459e48b87991339459641188171cbd458e44688c6a2c32d248afccb52161413e0e381c50cfe358c8278402846708cc20150cf84de433c133515d9e6631ea8adcc2522ad45663c085b51b61455e3e18b8d0f814556012800ca2a71cac6d8515182ea05e40978129229f3184006510d8dd63702881c17502f204a467450d39192402677981569f4b00343e986bf1016017275bcc250f81396e41688311adb12341964bb791b225e2155caff1b922fb41558d4c971b1e1c3d145e18c7216d42f080f196ee165a06fc0df01e200325c1c05306552dae312862916d62edc2cc4b778e0e1bec33f4b6b80a615545b58b758a4216625b5c5b50b6e1f4c2ce85991026147c5afc6bd0cfd2d7628f87070b2d2d463758b4f8f5e2c0c5838bc9192a336c129898302fe2d1e34687589673162431c4b3399d200344188c6096472c8c0ac8b2993d2344c75d8c95160e2c9e5a489830f5e24bc4654b2382b227a46898ebb179232545838b4904a6260c3d7868708221d62590c2bf11e610a258fc705205d2c76376882f08de232c5a58b491dae34ec58dccb503e2055c13e87ac96332ee4330832a89871f342614b118c823e92587c7cd20112a5606b8eb68413096c10449f9952a27e251cca951471295e54a8a5694072a545014aff95fe434a579caff15e52b1e57f8ac695632bfc5584aab95fe2aaa4edcaff13b5280657f8a00958b2ce45624a35967228d2529cb3914a528fe59c8a3e96172d7c72d4a7d96be29f21fdcb5f07f52bde5af8d6c95eb2d7c5ae4aef96be2d42553cb5f154d28ce5af8a3295072ddc5414a7b96ee29ea002cb770009))) (q (q (ReplayFast.packedGroup 6 0x1eac3ba9310a51711442298cfd07923a1e367924c9573073402e465f84060bbc1f4918501d2059c1f3815d0cbe4bfc2b045e1837e04f4945931e85df1784455820307a62ae47438f07079e21ac17789151026156c03e81591d0a344c2288b0726894c7e0df813d265202b433f82550e12393298acbf10781356603e86e926192ae610185e107a60f3c96e9303115a2ae2176c8ed11de23ac9a1867f08061f4c4d282ed1ab13a1e2f0931504060f4c1e790b7257e195c388886b0be224542cf8cfd00be3a1a98ad315040617841e992dd079d4c5610185e107a60f3c4568ab9216f01f40ac8d13160e27a45e493151d0a1ebc3d5824f085a127c22e86d10dba1c8453c4ab98c8a2ae249dc9411276206c48945e1a16e080c2f0931f022605546898b07153a4cdc07983eb1e0e49d42808f2b09fa233c228934526763dec63d533f8e1219fa99dc915267e4cec3e9896f12e24d0a9a2ccfd134a49863679260a687245c48c867f11ea100a99dc9a326761dac35087ad0dd64d0604481bf18754cfe47888f326764cf433f891726694cf64b98735080624644d2533b9896268c99cc7970cfd4cde2f0931f2537044c0aa8d13160e2a744f48bc91b764a6c280531f99ae191485b85e110d6179c969923f1b7624547ac50b78bc2080c32b931f01e63c1c1f5808d216d4c7e2f08203263e044c0aa89e91a262f247b88c95153a4ce499b83db10de21ac3f8850108da36e299cd31f0226080c2f081551a262c1c32b8dcf07d602842f88f7b0b3d45e614581a722f12ae655c886aa66f178410183eb1b9d4cd63ce89a4a003116c80053338966090a80dce07199a1bf40e18d9711de406a998c2630a0d150667a85411295178610183e524b61782997c22f04d14cb638486fd24a619fc1188296a6571e7433f45e18bc206c2994c797046241ac028829a8bc306d42f053279df235040eb45e18bc2044c0aa8d13160e4c9c37687aea64f4c9c7838657011642da991c79720d5482e14e80ad0f2e09545bb8ef88bc3080c1f293271e0e04fc991808b24161782993c20307be462498f811314ea05543b589e91792093c10a829b264b02fc0a4532380f21522990c90116d224fa98fc657040621ac4678ab98aa62ae298eccad077934866908eb0a637236c3718940a633112c17953178202043c766531580fa3b52984d30914ed0e261ae838906194bfe7588a99153e2f2465a825302f64c543d486cf0dda4bfc7945315849e08543b5877505354c4e0df8ef8a623093c10a80350ed61dc43b68297255a06fa3f1c829054a1f8a987c0711a99499651782b2a47f1ba4932810b0dd248fc884530da0421eb2985c2a506cd4c261998be2a60f26dc8db87bea60b1c34050859ca60711ac980c07d1d094bfe02c8ef8a5fb1c8412752fb83263be41478266a5f33c1c1335095a12a2e927cac8f70f7d080e101865b1f294bde13782670956136297ac9bb035a377a60bc827182d4bce0068e4905820cb2978c101021e23dc31d52ef87fa1362976c327065a110c17a52eb82f600ca974c5f50c6a14b480852e7837e15a2972cf071c254b8e20d905aa5c314dc30652df95ee351c1fd5235a46a0b72808c78720214b767588a9d153e344c65a92db0f561dc496bd2d125ad4b6e89a815900c601bc4dd5135820e0552101c20322694b5e3d5876d0ced4b36966846d0b32017c3768501153632a40f88a9f196a2a7468992d6a5b3050c7c152d7834a053c3d4827d2279449e36785971df2350489352d582863df2969c101021e3df2968c6df0f5d4b3e3bf8afb94fa2bea4dac86b0aa6195c28f89b4a59b16642ca8e4716ee16e4965c7930c694b263698bdea58f386402983b8a58b127c12752c38012002c05152c188d23c9a95fc46900f23a1295ecb03161a2f246838d3b04a614040f0815889031314240819108514aee1898311054a29b2112ce5f17da37241128be2a57335444f9818aa56f1b4c95ac6df1b914ace46d8dc8a5630a8c1508bdc9b730d8c1b3825313060cd420787df0d1a36e20c3ca7d030e2bda905c6570116482a957c79b063d4ab68ff8ed917bd4aae37688b2a55316e473042038406373a953c4e309f94a562468504a447488c13752798202333a934c3431789410e3758f9e8407080c4374f379e0e2e7a258c4511299080e8219269040601f493c84b10d9e21ac48a8e8719f912c693c92951156410c101807d10d6217c48a899f134a1cd43b589751a2e12c479b52a588ba377a951c2a5061d47ce23191f2959335845645295a086080c9349295254301f408981571a262a7476984fd08ba114c2718ddf1bce1dc43b686770dba346294fc4e72531488e6cb9056840721bc93c820300be410c03d8491065a21ac48a894d19fa10947994bbf91d617de3678c7a8407080c9349279252a22ac4358bbf1772245491188130bee1b044d2529d9c9200340c782128407410c93492950406044c0ab8d13160e2a744f48bc91d0a13f494dc4e709c64a6612987ab0f5e1a1c20486a70eda29e2101c2030dd6410c9399294a52f2f144a64203a08649a494a811302ae344c54e8f2b24f21244101886f10d624544a68cfd08423cce349905a840749e41018f950bda17ac43582eb173d080e2488f33065645746668e490406415c06e8e12a52b19147ca529386660d7293cd2791b9d) (ReplayFast.packedGroup 6 0x1db43d34fbd89ce0b341d04e7b8382098a6e7c96726dd1526101886b119e373c1f48549122a39ec78087aa9cf72c0c5868c951a0e260c28088d7096115261018dcf07ce0fa48e585489b9f21ac10188cf11a6373c2a482ef24b639ec7de83cf216e24547ac84fd153e32d48af86eb0f5d457e2489344a16f152492d8203079e233c8af879f21622e045814fbd87d642dc8f389150cae3f6c82b9273134a19fc3cf86910d2a17d413782670b723ef412252738f2626928f3c07d0dd220cc2358eb11e4e2a6c55f8ec31c9d4736301857aa0871dc43b68ff29cf715241018e7b0dd601ec8219273079d39ee2a482ef040647341e7929b24ea12444bd9057272612444bd91e70f2e19fc38481931c2639ea8e6c54905de01f496e90b7239a3fa48f3879d0f2e19fc384819304ce08bc14792579cda1eea8f3c9a3134a246448b92571cda479c2015257895a4daa8f3c19104ce09bc11884210cfe1c2463d51cda0ae1bf448b8cfd08a23c047cd50719bae087c6a74ff38dba2bfa6dbc45d14df138c53b49b5837e34e24bdc6fd268d172e46d84328a9321bc101854907a60f5445583cf10d6172c96e89150cae1b3c3888b9100f20b643cb89a48caf33b467e88d708a2140454c899f192a255c4bd45cb90d6080c2a483d311560f5432b82ef136a495c2a985f5259a409a2a4c54910dd16ee36086c7133915262a4820314de0f841f392a90cae0bbc435885f119e36dc9c091cd0b7611a42808a9f196a41c448a85cb1fe6147c3d486cf25c53fce48a85f523c226945c88ff30f41172e2e585f50a3e148c6ca8171010e164c0068ced220e109c82d45cba6f647842e48b910012172c67651e18e664e12838c4692719299665a8d9e8b7736dc9c091cd0b76148c9cb8a65122a4e72532c4eb013a05c408087f123a62a6454b8a9f192a35dc6758cb5051208541358267032213646cc880d26ae47822ddc09d02e217d45328599175e16ec838855b029547363b5877526ea11a42808a9b1952473448a89a4a39b479c376817100be021c63081f326e200326dbd39b270e473448a8db7273b4e7c388851f25c733b49718cfca70f1dac3ba939d26eb02749cb93750a462ddc2fa93870b314e6e2f7939b239a24549cf8db788d2140490e8a990d9e32546db8ceca73f0274388859ea7371dac9cd939d88d2140454c8c9512fe255c4ce8d2912294e6e04e859f0b322ddc406872f13394e6644b8e5e900320042cf51cd9d622a7c65a8a9719d61ea48e786d30dda1b7c2919397024247329cbcd95272b02740b84a6f94de21ba9c1cb9119d929be95485490cae0bbc1018dcf10d6233c1f58a6f27064e4e3ba9390a70721ac48a865704064e0c3ce87970cfe2e4428f8cfd0642167a9c1c86b122a080c46789a494df4a6c537938f27064e466738f2aa7074e049c1892126694e3e236938d9a4a367a9c1c0a127061e5c9c5c67f16ee4e2628f859e94df4a6c9c0876b0eea34a4537938381424e0c2ef859f0b322ddc9c3c80d270b1ce44ce53838bea147c33f823104d6099c39f84ad032213629c0c5ef20ae3f6c7f952e19baa4b82954d2a919ae195c177886b136a495c2a985f50b3216e48a752a98a92335c32b82ef0406373c43589b524ae0fac2a985f525521662322c975134d1526437820307d21914089886b0362233c2a4805f14ea195c3b58f01134620344ab8f2926ff2fdc3d7537d93461b0c4cf464584060fa492b8644923f247c33f537ba20e099c11885c8a6f302747dd51e3823e0b3c1d050719b2a063c13390710462478a9bbc16126c236529bad35902e14dce152830ca6e305ec883536f8706141a9b6c191098a09ba9b5c22f04d53a3e032810b02ad191610188cf10d6191417783e50a9206d403c8e8ea6d30a941895367838631fc9b2c22d052d453e043914ea4af1914101886b119e178c2f79256a4b7080c92d83e4a4af154c31a8c810b293dd65638bec8a57495c33f852d0a563dd40065243a4862c1a9b1c18f1b294d860c78ef8a6bf346c13249ed827627b29aec05f1b51249e17489271025495e2ae855f24ae1f4a9adcd95037e0a5a9accc691b294d5e376809d1e514d560e6829ca6a7154c3e947e391b21f8a9a8c31306224d3e16792b09e6b1bec79a534d96ee412a9a5c8ed0cfd4d2629c86d90b0143de10c84ed05113b8e48b89a49b7f43ac7608e268be71e348ab85f30f7d1e1e87b8ee31b7d197e29d8d748be71e8c2f287870d7618d2177c2ef0cb6197c2f98c26a68f245c67e531f984e1e8c3c486f50f814c1e28f88fea14701c45f14fa7a1fa1efc3e187890e31197e177865b04064c7c9a383e907c20f540ae83e702ce03a48c2846b266e2a6454d8f7119523f8c2f9865f173a40f487e90a300fe447232fc833260e26dc6be807f0f7e1f0432f8fa6a68f4c7c177865b0be643f43df807b136e06d499dc46d1d094cde795850108da4c1a98fc2ef0cb617cc87b53118e1a2f04236871b0a022a6454e8f71192a344c8758b9d207a0d9c0a7801300c22ede5f18b7d17da25845db50f79b7e43dc3e152ff8f121e0c5e090769c9f3f8c5b48e4e88cb0a842328312a517042c0828d4ca407455c3df92030cbf1aec3d1456197223042177c2ef01d2080c1f4865f07c246141f3815d07aa21ac2b087f1122a4a2c2808a99153e2f247b88cb5207a)) (q (ReplayFast.packedGroup 6 0x854a0841cf9ab2073c1d4930d07960f4428193ff233d4c360e783a904c64ecca07941f0a163974223930ca81f04c48318443088a333c1db80ad10ae48526acc3a904c6073c6ac867b0cfa1e5c4b289a112321c5ca0791389bbb25944d14d598752098c9d98d59088a0704224844d20c6507c0d286cf00f242cc4f489eb1d763dc46548b4903e211bc5c88ddd134a2fc414983c09bbb20c46ee506387a2142a6acc3a9099a098c25d94210752133425d8d59053a34e409b82429ab30ea4131941f039e1b3c3b590630d7219fc3b58b771ab21c220e7c9b7039d508609883d1015a142c1218443019a0eda902c8ed12a1073e1d48263283e48140d28445039e0704226850b189e0f443de87bf00f21b3c85989eb195207c42378c34a40b0ea413184cd09760a7469c813704861cf4902541f8796273aa05c831118948161df8c65075e142a1d4c3a9240a502c7a8829ca817502c4db5205a81626dc00483a91d8e4814a05829d1a720ebc9fcc3bf187e4cca1d4cec7240a502c28383cb075211149fc8007001226dca0d849903aa380c1ff867d0486508414d541b838607fca0bcc4f0f794fe6a0589b72816141c9028ec707960ea441783d1282e04dc4e1829b0706033403c815927f23aec1e08b491bb9505e222800d027a06fc0e6829b0932313c1ff841b04861cf47725205a816141c1d48ec707a20f2c9d98757282e506c116942304de507c222828f0f7a1efc35f81d5240a17b2a0fd40b0eae3b1c1e583a90a0e505ca0d822d283e502c3ab8ec707960f441d48507282e508c137941b046203bc4db829d0f7a1efc0a1866d1781508ea0d8231045a106424c8447088a507c0ce90910cfe0a74a10c3af2669507e006813d283b26dc14e541b8eae09a420c8499088a50664db8d38a82f0e0ca0ac22f04d2504e0c781f728233d44056540b9d8e0f2c1e883a927fe141c1c1882f2816259ca07876b22ea1eac447888b161a2c1c69d8cdb25b64f843e5540f934624ac1d7829ca8173b1c1e583d107524ffc28383830286502c3b5829d05365036259892aa8173b1c1e583a9105e337aa04c8cb02f62d24a03c213196a3deaa02ca231695500e0608027001950068b681589ba3374414e53ff80f24aaa986cfb3261a4fee4448f00a7f30b2c9d553e1904a232a756c6e10f5d0ea676383a9075a0f2c1e893e900f24f7c4d1899f26fa0efc3cb879f0896203c33f93fb05e61d1c3478697006a016c0268ead0cde27a44f5859717fe37f441893491ccd4f7e4b393e087534f8476383cb27be20c41e893e912ce0ea411e8f0f1a263aec5838b4927f64fe49fecc4d189d4fe637593f8a7f7264c772879d26954fe64b387a71b471dac6d143a992ce4fa41e883cb096a0ea44d183bf0ed61bac831d06321654fde58387a6a7eb42cc9f9cebb169231aa9f8c76b05354fbe47b829aa7db19b49f5c8f70f793a9e21d80411d4d4fa62478506a7c7306c7fc53dfa7c2259c9ef536f8d864dba9efc40127be3b1c1e883cb27c6141c2478945128e01e477293e70e8e05644f48ebb17fe2d242eb850f1bee0f042578d93015a0164025859aa7cf1b0c365829ca7cb1c144768c7aa7c74f64621932b8f2e4caa9efcec7075e4f849ef82910966268a9f0c9ef0a0d4f7e76383a712ce12d29eecced102623ac3e953db8cfe4f6638293d791da33b29eac15502b200dc091806d15ee27929e9d36f12514f0623793c0a7a3155400653cf9d764f365a488c6a7972c1c6cf53c980c201b45f153c78ad2166a9e2c3b727873ed470c53c180f21bb40ac93bf83e24ef665489eaa61b01e4376930ca77722246465215819a48529dccb4311954eae237807927560c429dbc7710f4d4ed64168edaa7670f149d8c4cb1d8d4ebe4f78504a75b45b485953ab949a4ea675d8158a74f11442458833127d4e9639685c6a7471a3c389539b80de2f727a8c1371ea14e06080829aa6cb04e49b25337817e4c94902c00701f1472664a89789907358c1308c82a34b292c5b64f1f8f4a3c7c85c4f63a0024d42633cb9d1c7d1106166844090df0bec1ce486b8aaa02342ce485f8a1e167a32dc68f0e2d17267e582648a93358c28242038a92196c10191c9184d158e3df92050f850bbe37a87c10d86319a101d337040621bc1f385490cb6472487e807f27023d8c41983e908d60f5417787bf234a26dc3c487830bea474c435885f119e2a6c72785c90016158a9b5cba50f814cde2a4865b0f0d4c4610b824e90df4e042a4865b26d6080c43783cf022605546898a9d266d21be9b5930310dd2ede8758b9d06c60ccc5db4c0f80be053a437c86f04064e6c1ed9381079e044c2a4865b26d6472499b8a9d1a26053c02f8c0f0f061ee443587f126214e86849939d8f7e1bfc848539ba6d6152432d91c9257e281a9c9c05100194e361188bc0a25f1efc8979156a70f13ac0878dbaa70b20441945381a392152432d878d0f7d4dee64a8bc91d824dd61299371a536260a8dac78b23694dbe36582969407280c0de4b13827e2c4a9b5c5490cb647240da91dca68b06d47ca51c98a924722971c171031e45da966c31106260b441528beca55329dc27184fd15322f2464a897f094e093a8ecc54f23b2244a94dc68d0822375a93acd3b02ad496e00c8d4e8a93152443751e782fa35328e5c0950651457e48a87d2a16f) (ReplayFast.packedGroup 6 0x2c0c94ccbc9049d331e02f807f00ee01ac03e830305fe114c235845d017a49341018cc725320f841068653288e138c53b89f717c6169c821944b1605410e3d590430f5d512e5e48bff04a6173c288818aa88f04c46d780ad01ae038c92a5299a53247343cf935b82660a6a94cc3d5026222ac14d8e190ed60cbc3d58f7306b9473698484e306ba29845108cb52531331e02f807f00ee01ac03e830305fe114c235845d017a49342288309198e4d6c984835d14b229745308ceb1bfa288465a83990736094c12780b11a9a353c7db8afd0ce219cc34587a7239a1dfa9adc20307aa04c445580ad0536333c0e181c1037e1e5c179867f21c2381a954ccc30f55331e02f845107c24aa46d780d701c600349ad81bf0ed6331c10852a987c2083432992a91925511661d82110d2a1bf433f52a989fa2a7c65a87af0f561b4436e876d15fe4aa2a1ac6cf0da21b741088aff0382376c53b524d88a250fca11867f0e3608c46429445249a1cbc3959443286a511c1f0816f1b2a063c61d944984ca070468d54358462138c991932905361ebc53b81c10202268c5868be3286a22244e58265073a0ccc68d524d84625114a249309249a0d7aa24c3e101ce099c9b1816ea88f4c241af8a5914c233ac65a839b07321e943b586072886194c700544587aa04c46d78665037e02b2938c2310f2e49c4a21c66501c24d6a984c331261150f657f8a77286f139427e40bd88a2017c03f807700d6114c235845d00fa0c24a1e943f284619fc38d82ff060602f466e9436990b1b446425437a87632143d7542383261c241094c858d9e1b7410882130cee06440c789bb1bbe02bc24d8a87801a07142014571894602dc5ee42db81ce135413542239ee20d7a05ec203287a017c22880bd05b61dbc3b9827b0ae229dc11184fd1a9a2a7c6e48cb50dba1eba2b8cbe315fe02e436e85110f5e30042e742db84061eac5818b0d160e3dc45ff8d071c0a13f427584e504ee0f5453b8be3016e02e41ae85cf1cae15c43058652817b50fc16d8c3b0422064c0c786cf0cfe1ebc5818b0d160e3dc470e8d07145a1c6c36780bd150e30b41ea88ab117a05bc0738e19065e0d72616c4eb02420a22543c65322ee05dc79583d4817b1dd48bb87750ca650dc3b9876b040630b429b817102ee18ec2bd80e707aa16846158333022a02f216dd43f034a0b6c10986cf0e121ebc33f8b0d145a2a1c936800700b2015c0288c2d050e13ac6f69422985b1dac3ba86531f152a1e2008919038a19944e9cc8504ce30b47e7873713410b6e0fc919d287e064c33f871b03f2064410194350806016402b8051093629dc71f8ddf17c62dfc16d8cfd120231ec46b88ff0faa2a1c3e485ad2886211441e89d301ce174c56cd07d06c1274e0b886530eea045c30789d315b1510e101944312f205c45c3865315a24322543c20312c2397ca21817102de194c1ea83e1022e225c2d3853b0666274c543544381ce0d9c4bf944194be2e1a16dcf9105b6307aa1fc6fd0422084c0e381c9286950f6a208b03287a50faa20cbc91d56093aa1fd43f1d56510c2728a77049a2f245819440a8873aac65254418f5e1eac353876f15fd50fe75586dd17ad50f63d787ab0d4e1b743b78dd6a8771dcc36887aca873288454f4ca5849a2f2465254378eea335a6f4c4e509fa2a6454f8bc9196a37a412654358322063ca17c403001a126c0578bdca6ab31fc09280e9045a0a6c056879d03ea415c70951ab8cba1e1c7d3cfa7184d45be3ce93549317211c2d991ab0681176e7a98e4c87133cf461e84c104b6097c26684d50712262c2ed8d410f76393402f8e7f034a0704224844d018603740ac89e71a263aec6bb8a9d169245bca1794350782269408784eb0ed60a2aa1accd71bda04443ba828aa85f3cac4638889078145be87e87bd0ed61e34088828b09d60f041db88ab07e619b405045db987a130412d825f099a135479e83891316176c0e0844d22dd50b632789bea2df1b3ca169263285e19fc5bb86810e1250cc58687ad0ed61dbc3b9916f0cee019403889a51376361c45d54339a76341c0ac815524fa0194038943182063532a17c9650f2626828dfd1bf169545be0ac89a112ca19fc5bb89a50e1245bc6f68ed4a85b2e943c1861392ca26822edcc3b285a1c3c5d287030e1a1e0c4b28fa70e7e268c30985db018a21542e2542d803e39fc056805f02b2344c54e89e719d61b3ca1685011e560b6423588bb1ae246341e78ccea85b24643848711089e3f0c33f82cb014e25946b8917d1872267c0ad810f0742224c677498b88a2110c223844508f2262c080942b9a1e05524c5c0ad1316056c27b9425953a344c80f498b9316030c61b835693170f041db83f311550e2661e842b09aa133412f825b09820354070866518fe071461d84511cda110c223847913160e24a12882f28532324a13cf271695509645e942307aa2f3c87683b6871300d4a13815b00ba02b427c8a9915363dc47f19425024204542aa883307122e74958542782023654a12c4eb09f22a6454b8f7119d60e8416883c8931722244c5899ea84722f41ea8ccea843232c197941f962e2d02a08c99f26fa24a2a07c86710f21f4a986c1011ab33bd446543a9879614120e7c3a9099a098c25d8d59039e0e0c0e0821120321eec831805f02f605644f48bc90492))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b2e1188266a2272a9c5084e818c9634842a9858d0b0e1c2c3868bc1295a235474083e908da1e043df8bcb0e5a18ec280815d15322f247b8825306ce05ec8894e818c9623546908553295a2f042c3858d04064b2c9a283e507a61cb475492f1029e3a044f452cb84061c34385846d0a022a64740cbc91ee20d9c14f8e80a01b1ce44d14e8180122f2c07d92eb04a53486004864b004a4b2c740870b17821e0466b8fd90c6a16f439687d3268a14a42cc805f1cc231840808d209d03192c01286cf0012403412385290b32017c04b8e6118c24e9474081011a313a0610186cf00123a0433e867b0e2e3e7c0d853a58ed60eea806d00d2749535e01780210b314e96965864b18c24e942cc94d90c69403632580250d9e403432594d70c6a4b2ca6cc529109e1f4a9d2c64b004a1ae463093a50b31535e32580250d9e535c806c59900be4032a6bc6b9274b149c56b52cb8c96009410187d1114a4e942cc850f0a4e3cb433f94d71fb24b2c08085a10406173c18e8ad49fb33f6431e54d78c964e942cc802b02f2535c32593a50b3200ac012852704061f444528f2d1c0206d433f850f07aa0f9c8e98a990f262ffc31a85a10b9d535e32593a50b32149c10180250fa22294796867f0f26192c9d285990a4e080c01287d1114a3cb433f8635122a4782a6ac3cf23354e9645287d10c96009436780090406017c04b8e6118c222cc3858bc108de1e0431e863502024e946889344a9a711a428054d18c7219ec2e3500d840605644f48d1317fe2c1c80640258b3a00942ca54cf8aa618f2a66cb691535532e0f8827d02ad532695481b4a98f192c6ad495392a6307aa62c45d09f53fce7f98a76a987001c3329048a97b192ca5e54c1831e00240038c7f0cca49b4137826508021cc412254bf8cca05c2a5ec59d2977154c60f4ac195822d6aa5cceed244952de0358adca96b0d142e354b3a6ae4b8e04e85550aa24c9c33292e2a96345dc0b854af8aa652b6430886d0fa552ae10c94a995fe2df44b054a79fde2f9447354a5a5620d9aa35c3e128d52a860da846b15421dbc3b994a5050213fc54e8a9f1a2632d4a5087af1ace4ad2a52c1b51d62528e7a18a9c954306d455087aaa94301bc0ac549f91ba2502a4ec07928e1431622c90c4a9370f94527549986220c2c3ed82a11c51525e3d394318d06175a6b3c10928612bc653d8af08ce319c42888d66a92b294c1a054938a2a160aa48c4230345523e408805b0ad11d8e3958762a91b0004001948c931702ec4c5548da62226eaa45c7750f55522610c824ea90f10246eb5485849609d40f5548384362bfaa40d0f702fe0774142828b043613bc53c547f83022bfaa3ec3471c3151ee034911c98ef085463b53938426084405f8027272551e60bb8175010e1992a3bd1510cca021c09781769e431bb47908d9ea8eb3afc1294c7792ae31daa39c1211edd5196127946504a551c60878156a8df33849d1546d8e1e33f2a35c6532195517e0998176838b2e3c07180d728be07140065469826645dc097819524d939ee2838e7b053951665a08c6aa8af2f8c8ca53b78b42034a184c8930eea45d205ec45100fa02f4a2b945906120c0c9db54678a22353aa32c4091d55518e3678cf6a8c3102c4c1545980fa02f42289458a8bf30ec1088695083e009c0d1825ea8bb0f74712545ba6120d7aa2cc3e90a15515e1ee850a8f631f0c3d887c0a85f2e3c28251cd8cfe435e11d829a8f631b143d84da5918a36941d05013a39a384217fc745190902f6184807d00d601dc03f805f08a2114c235845d017a1c3c108821302f60bfc86b81970d3606646d4942f20265014635542f838206fca175455801a08fc0df50d780fe017c387821300fa0844a0390d728a7109c7a7543f838619faa03c70f0406199c6d48f670f821cac3b350d780fe017c387821302f601f4108806b00ee501ca1f865128a6435c80954538382100c24d8a7717c6169ca28c8cb0ba6513e5698b48a87f1c3c4658cdb143e404ca1ad0910f81404e755824c9ecf1c3c8098f670f81501e32e91b7184d0bfe03f807d08a202f402f846b0e1e08441098191031e01dc035845308ba50fca11867f150e1d146d483090606501c17f4a87846a08dc543540781ce4ede46591cd9eb62d026d4c6670f850bfe3a2826b0e1e232c5a08f7106ce0bfc68d4c858f061ef217fc44d19f902f6228805f00fe01dc035845308ba02f4235943f284619fc38d8c8505fe0c2467b4ba98f2e0a6a2b8c6d1276d02f605e845d08a601ac03b807f00be11448e6857117922c0c3d587af0e421b3c36886dd286a08441098dc9032a06fc5d48d4c8ae301dc035845308ba473417f80bd08d60c24181807d00fe017c22885711b5149361e38dae9b530854129817b1b2e084c61d86cf0e1206fc3d7867f16062c3438d8d0709fa127c53b850913ee02bc05c800d2896038c6d4924d078e511a2b8c571280d502665a8d0b0535501e129835d02f6501c53051cd85fe0c2403f805f239949364498faf2085473622890d72812093286bcb45143d331e06b90d6998706fc146800d01c605ba17fc0bd08ba11ac22982ff060601f4035807700fe017c228924d198e473466182150f5e1b3c109817b1949473610a845d08a61144a2687af0d9e084410981bf051a500c0b7817107aa0f848e68652a89b) (ReplayFast.packedGroup 6 0x553e4168e10aa9b4f3c0ab554b8a4617d23c3c6550f0d2d165a28b86aa9301f46c155478a46025c2cb554594721f2a576cca115d9550e1e295418686316aa9fc643263d54ae5408a6d145e54aaa9ec505233a2e3a16ac2d51cbd54ee1e2848b0a0954e659f88c6aa6f21e460d55359772503aa99c289086e0a129a6c5b50b7216dc9a65531a8c238faa97cb9b281d54b641788caaa570c441878407056954a648c899eaa4f11742805525897e100aa91c96527b55486088810f1175547e4758cecaa3b3aec5a48e10aa370a2421b81baaa3322d4a075517a2da055aa8ad195118d544e21a82dc8a87080c4168dc915fe2aa46a68b630a3a150c3ee84328bb318fc2ec863caa2337d4101550fa2da51c258ec7750ed61904a8685b50b7216dc9a687750ed654342dc85b50c82080ca878b6b0c7a2c7470691552045543e3ba950aaa1b190431a950b8aa6503a078c64110ce21e43e985530c6a16d42ef80f0aa130f1476355078d1600646eb5505936e1ef2917c53b245d3ebe7d787acaa071abc3fd8e26aa031dd445d54ff8a4a166aa1fc29b053a08c4a1f54fd8da61e92162c009058a03ec01953d18c7618f42e093d0a9f7494c31d863d0b7a154433f4d8b92c2362c9ba54f98aa20752a7bc63d29eb1a449294fd5801615547ea46918b3a1a442cc54f3813a517aa78c66502e953be3258fc51cc553b6453824ea62f00347238fa09feb1fd41884fc59f8a4c5c388864b040652b44368553122a16547fa869d19d94c5e1ef83e108d63f146878cd71542192c0aa81590202043c98b92d300be1e7c00685c10b7e3e2c5bb85510aa6167c33f85250fa53b3609f8ecca9d704e478a544983ea5122a74c7810e8a1ee2a68c8f70f813f1646794d11542192c10194ad10da154c7e28bc10b3a024c7fa4fc58cf61e047ec85350c6a032c7e28598a9a3335ca6854e3922a52b2a68c3e100f2192c10188b3295a1b3c3e887cd0aa616742ca8ff525864554a6854dd85724bb2690c28d26bd2a866908553154252b2a64c62d0c620a6a550c64b1c2e2a8416085289f2f11b427f4e8187ca3942294c00718c2199470042c185823a04101800f0a523e5c03c90b30dc21b541dd89e91ee22ffc2eb85d30e3a37245548ac50a361f1c15285b301760d827cbc5290d9e2a8469085530aa200243258e47299114a629482c11d022a8470b8d210aa61544004864b1d0e391c7cb94c98b3e149c92994dc9f2f3a1c3888b770f2a41ac0ff81c11f2e1522294c2c11d022a8469085530aa2002432594c907a6050c29492bf1c8e167c3678f970e2153261608e8107d6532436794e329cf1bb40d854e39c2e2a8469085530aa200243258e47031e538aa64ce1715420b041f58e811a42154c2a880090c963a1c723818f2992538e2cf8d4126c200ac2948d6329bf0a3413254c99d02537c5ff8b030f4a1dac70b82c11d0e2a841f594c916ed537e70b8e8104060b0474380091c8e2a841f5864b0bae143c2cf8b770f2a532683581ff21f307048334e879c5e42ca160ce811a42154c00480070c963984a64859f0d9e3a1c456824705824bb4a6f83e69d0f0024730864b2992167c3678e8104062a8470b8d210aa6001c87c876b1d0e199401494df25da050c31d85a10ba62ffc58187ae9d0f0024730864b2992167c3678e81154241cca6f8e870f5d537e1e783e50f5e2c0c5868f711a76341c1b1815529b30e3427e54c9954234842a985510c96149c015925329ba41ca87cc0091cc23a041018aa11c2e34842a980070c96167c36794c90cca00a43d28b03161a2ffc69d85d30b4243e497692d4a9930024730864b0b3e1b3c7408203154241cc3d28b03161a2ffc69d85d30b423a1c87cc3cf25a60552743c64b04063a045508b0317fe174c2d08d210aa64b540048e61000e3a1c976507387ce37ba550d0f929923a040048e4719ae34842a98551000e192c46a94d90b3e1c445bb8aa10f26403483983cea9b3149c56b94dca993385c87c818f0012391c6908551000e192c33294bf23d24c9c1f3858700661fa416283fd082e51a287cccd71d0206d469085530c96235460f90f9257e4e1c1e750f9836a0f542758f2b299243e454c49d1834e019c167811b13a1385e7408d210aa6192ca6c8c611c2e538c0da94df07aa0f9c275846909ee2a6460f8bc91ee23254a448ec123fe43ac4bf94c912c21dcca72caff16f9538ea6c82030012192c3cf8cd723a2213c80685c6a6eb40f45ce822a8a53192c2948527048e1f4c33f92530b7a18ea70bd4d918c2192c9ba8e010056167c70b8b76a9c336241154e178f2a335c8068e16a6eb5364a7083d51d02192c63094db1a42154c00784eb183e3caca648a990ede1dcc5e48c9526e9538632594d918c23484a6fc1770c622352a6dc1b507d2517aa6cce8104060024a6c8e4701f634842a98551000e192ca6d85870a4e00bca6e932724a5536632594d90f3e34842a8855304063a04a6e800901f6192ca6d805f1cc24aac95f81b0a9b73a1ca6d54dd8c96080c28785290a4e175c12387d30cfe2b542de8d3b245218eaa6dc59f00661b3c0bd8ba29d0f0a7c01883671d0e167aa6cc1b5257e4e1c1e788a89d03335c7405345a68a1ee43a2867ea74b391c386859ea5e3313c3dc4e819d024bc29a2c7510f714bc63258a4895932b242d952eb8e8a)) (q (ReplayFast.packedGroup 6 0x58362488451285720b46965385953a336cae3461591ee18549c0807b00fa50ac2454615a70a01ec02f861504254e1630f88f700f62e9469c81c1080625cc1df5025891640926ecc64f29a1185647b807b00be1854877818f037e5864006461580f623dc30a873b83f234e230ac05f00f6584c30f88f700fa08440e081bf08061cec33f81a3005a18543dc872d0c6a4e142b3461591ee0a6c30a8dd9239b1cbc4d14dd992e61cfa39dc8f7032e2c4c14d461f91ee01ec02f960d2c26187c5d2867f0422084c0cb81c1037e2c4c201800d04720a6a30fc05f00f601f4b0696172c2623dc33d91cd042a08f439d8403038230ec0bd81a3000e586c30f8db10202376412651cd91ee34e433d805f00f601f4b0696172c2a084c0d1807d00f6017c109802d037e07048e6961d2c3f0bd4194561d90160ca2b0ac07b11ee1c3cb0a872f1255586e4048566ac2b01ec0e0840311ee25ccb0a561982720a6ab0bd61311ee56bcac5823121de07040df84032c2e583c0fc88f729d64a72877cc3b26ca0a5c0c790eeab172e94ac5867eac2f12b4b0ac73f0c560a6a30fc61f0539584e0e186f70421583603e807b08f2122c201960d020250aab08c5012b7a2a62a15c4512855583603d807d091623dcb06829aac1f56bc134560d88a20854117960b8a024a6454c5609919232bc27f51cd91ee01ec03e805f0286473492c829d053607040df8403138612bc11e800d174a19fc0cb821308a2122c2489605111222b44169428ac0b386418c83c0a39b050c47b829d11ee050c03d805f00fa070c0df9609239a1c0c242960b001a0af4a1f96051b62190c31f856b03f2581c07d87e70065582e03d805f00fa23dc0e191cd174a050c86b51cd890a050c109819503324732b04c07b038601f4242805f2c12084c0ca81990b7e19fab04c07b028623dc5d2873b0535581e1e1832c832b084c108819524a958162b38bb9065148ee14e829b038248ea987c15502b200dc987560383265806929943eabff01bc5f155fd80260d82afdcb6b0c761554783954aabf31c9412555f7909621f2afac10900c20542af9c15502b201b46b355f1abe2267aaa5c64102761894aa5800cabe30ee466780c910b60d5aaf7c82d2bdb01eca0055eb87963942593cb232b861eacae287af0dbe372459381551ace09e400995e9849e579e6098366964f27a475d8c95164d57961a08a570f95578e00a85d6abc3215c25a4dbd92ca268c4cf872b0e6e245448c8ee5080623ac6de84b4abbf00a42fa55dd9e36267a7dfd01f1b1a22ec3c98fbe81ef001c00580f6aba3212c6fc4b47968e260a9a1cc7b268633f299fcdb91122231a930c6fd267d2cae2458d5f2ba22cac0da901f1a263aec5838b492bba4984aef8bb598f625ec67e867f12322ed2aefce2b0f2557767bd848b2679576e02c80510c7d576667e891926614cf60da88c7111231ec4bd8cfd1232332435084270cfe3efe99e89a29657357cae8848b0e1e407c4f48bc916561ef47df8d9b2b5a56ba7dfc48b12f52cae24595d11abe1e243c1867f2baa1e34387876b021e21c480f89e71baa142c1f288930c223aec5a48d7713d23dc48758e1106ce1fdc3ed8a811f7e2cac41c55d58e1e1a6c6cd55d1836a357c80f8ebb16925744aea55d78d3e166aa8dc7cf0f9a0e127dfcc850f7a1dac3c486111f7e19fc29e853b0a721a045f6922f140235fc392951aabab231c449878d119620b438695d38c921f02ae8cd5f036a573e80f8d131d762c1c5a495c525a25736ae195cb95fe571aae4ce5f102a2322ae3c8c7119620848ca55c58da61dcc3d655c38ede1eaaae0c58f065956fe44483b8aa7742f46b88b8f2a7542f61e590bc9e470ff420f8f229abf0f2c6af55bd9792094aaddc0a1065956e61e58d7117e20edaadbc101022236c2adac72312f156ce32485510b3956c626483c50a0956be3a287510cfd56b60bd8252ab5720645f655a9905e34ac1de465f80fa197a4d6c2a30a2a26b2ad3c6890a353dd67ba85b28553118c1548312ab4b193c8734ab18302092a338cab10ce1568e28985d0ab43117c27b467195fe1b94338483595062cb441a559f97c62952acecc2f00222762acdc6c10b39566638680a1260a563e2aa85512b1d565ea4e8d6988d235a2acad4ef0f69564e10882130326063c33f81c7001956465ed88750fa5563ea74958da13e4c9aac5c193042556264128becab0f146c2e75585830205fc53c454f8ff216045418aaf0a9d560e5418b2d107156061fe819919914f3e9e78154aaff231cabed44f0bad55ee783826a9237246c67e5579a67a315a122c4af019a09124b4c1a10cfe2e944b4496b93962b824b4c1c90421247e48089a69237246c3e9896b12d2247c201491b923625b45e3557793321b32943c53d0a764a1aabac96512ce30945e29573a33a100a8d6cc4d235a2682a97c4872a5d55c627e93e10a0213942748e5f08ba38faab7ca9d19b6230aab6c45f0a0149a65dc956d24d20ee2ab6c3c317720c9415c88b7163125b64b6867e86f30cac1bc832893b3252c4ec8080aad70aec3e955699042232aab3c8211185559627284e91c7d558e4658202aac32d2c465555f83ae083aaaec4eb1965556e5108b8912f955660d3828aa2e3236c9209170aaaf1de429c8ab4aaab295c33b5553993a2e1aaa8ca531c7d) (ReplayFast.packedGroup 6 0x31bc0b7566590ca1f4a659c831196548ae06b80e32455598e1ec8172abaf0f640bc491185a20b3448855d591ae33b2a58c83b0fa551b62298ddea09f19dc36e87a48f6320c48ba46c3a0520f441f483e3091e1ec4361904f24c21c24a3694b10fa2123c28384c704c6133448c844f05e2001c04181a3187552c64b2850704c62464227899f1342202c1c28792a8db498438888310d9e123c4b2850704c611344cf89a1111246a63b58faea09f123c3d895d8976b1b2c67e46c38f6240a4247870f0d8605b41088bb5089a4cc25dac48f28d91b0e387848f1ece1f0c3e087570e9e313c361901d11de25423d8c48f0f621c4467e87b12cc6123c388809d042246a4365844d03ae001c02c8bb52bae068a5dac48f20d11ec681483e907c620c43d888cb169232d47bd8bb4a027211c19985b09993191ca584bb5a352332433d848f17693326247934719fa24648348cc92baa40723d8d1a92052123c38787b1202633f436586c3042205b43e050138e1e40a424795af0f8605b40b58211284633f4827844d03ad1ec638791a92052123cb32901319fa4074226901d0f6257560d1800703ad404e24791a90e1e599481483dd07d20f8c41883d10d0257543de87c30ed6194432e812111263a8e7089013167e0a9475156658cf233f4365901c8f63084c3dd8cc902da19e43d85663891e1c4404e8212a35340a41f483e32cc605b404e91a92cc9599e9308bb4accb123c38787c30f821e2439595810cfd598e24796650e1e598ab32d02907d20f8c24791a90e22598e109842718f5598646595bd1681597e3238170a35320c44658b411692325465a89830f5e235c8d4565d88920caa89bca2d226d596e02b832aacb320c47d7565786ce41f42eb5653832650fa8eac2cd05a24752ab9c8e915fe2d529edc79d27b54aa64aa9572a4730c1420392389ee73dcc1298a1f17922b4452f8cdb1532175c2e9836706c6231c46584fd0a021f844238407093a1fcc714c4e91c513dce95483f909d23dcc27e8a99153a2f247b88bff19b6093c1b383630bae174c463821b042e21043f0898b292f16cc5639194a5534aa456a8bff1446298c5a0948906ce0d8c46388cb081a21043ed87f31c514aa62eb85d30d16006495484fd0a0213942048ddf257211a460283671ee22d0446388cb107e1f643f987caa5532a6454d8a9d17923dc47f18cdb29120d9c1b188cb180a211c17e830710320c14a4c4f7387ea13a427e8a99152e2a745e48f7117fe35dc66d824f06ce175c2e988c7042e005c34585fd0c0245e465bcd471a9d301600c840d0fc248e2587c775255125ae6838ad48d5722ac1e78c1f161e2f1486e4545891a467c1d441b782421dd40db84ef09d613b40da8893253e375430785a30a8a1aa66028253143e2f245688b03292d06de65b8f730eea04846a48217043206dc16792b10d521aac0da41b79ee61dd40908d49043608644b581b72ca6094c50c8a1f19d6297c1d088970791594e3ba8c058d0e1a2c6024f738d5206d43ba81211a92086c10c82cd251a25ac54c8a97153e2f246bb8cb504a60a2c3d38687036d1aa63ba81211a92085c10d821911261aa416683a114ce29ac5e48bff1456094c2eb828b0d16594a354c89302424a7c6bb8ceb1baa0a2c8f183a12c9e184495882d10d6a404c41888251c591516090877509de13ac0da8893253e375430786112cae1aa42a287a71ee60f22b2bc6771bbe0a848099655904a206473b529f94b22cfc1e488191c2132de0908775051635dc58087aa836f04843ba82732ca60e8444b8893036a06dc15286aba53e0d9a0dbce5f0f9637240db86ab1bbe1e9c65b94c4aca7299c5358bc91ee232d412987a70d5607748fa56518b46174a4b5c3352c9e25ac1cc564f8b4a2254307564d846a03541354fe5854214047f2830aac970e3c1c6860e99e333c4635442f89ce13dc21783a0a51b114c94656498202048414d56478ad2015402c8296ac8b094c127822b0a1228440c48a7ca69f4d3c1ce564395322c0c28087af2c8311442fb529f94c23dc45108cb5153213f494f8500ac7f211c6ae563da2ca38fab19c07b02b238ec2c0563188aa38fab17d62b09fd218e4319630936326c41dc53fb8cba4c7a7f3c6eb191d218eb1786cf1fce080c431963312ca259c9fd48638d9e080c43189672c7a3662431c6cf1fce080c431896527f730945c884b1252e140454e8a9f19b632d446493fb0f594a5e418929690c71b3c10188632c7b2684444876b191a58de3c18c249fcf58bcb1b84bb1fcd58ee44985390ee21842b1cc4ed14ed34061508d00ac6f58dcb184d03859a116468190c4ac6f58bc7f389672c673b94b1989a09a03118c8f98d01062558d61ca838b07260d7c8bc8a2b14c158ce35c8746ac6333b4b17c9152b2158b6280962b906234aa38ac67d0cf61c5265cc77519723caab14c893191b32343d6562783be0a2aa41c17f03ba29dca418284ac4b26dc4d25623883a135ab0ac8ab187d187e212841d1dc9185603d807d00be185410a861f09164094b0c9621047a100c0e0821118761c3c0bd882d11962d045e482508c3f185430f88f700f6017cb0a96210e7a268ab10d6192c262e9433f82130422065c0e094552c3b08e42015619ac2608c4ac55617901a269ab0ac61500f601f423c8403047a2e946ec807b00fa))) (q (q (ReplayFast.packedGroup 6 0x4292a41c8eb10c5437e795829ca14b19ec80880e522ee191c9014fa58fd23e4a5a8cb510c453e4e1e683268c5b2324316857a96a3222407880e922f6080c43a8a25a21a20b45a8462d944a2d22311c5b50cfa2224078864704060c3c3d1965f026604d431186eb048309043d14623918e164e5a58b491a0e32d48588f2b0d850c3e2fa884b0fce1f4a120cdc5040503c62c98647048215548c280f10c6205c213acca9034a07b2078c5930aaa46142a98551061e0904078864700be027c2c685890bea1e8c82b884b281e1f4c3ea87e52d1e188c37081810c5a09d4228846f18f509d644481f3140a32a45e48b05049a1ea413a9500995732ac0f946238c4618b2682ce3529a518b62c98555230a191c18785890aa6090442587d30fca027c10185510bea1e8c078858d00be18b43188889139a0a74417846f239e06944618ca383e229ae76b8b4a945320bc2378ca3118527366768e030539188e07885930aa615548c28647061e1624a0785510bea415c3a387a3013e080cb47824110961f4c3f2914f015e163429b862311761f4c3ea89cc8c472224a8087730ede372457f8d4d16fa0b3c08d89d114d62e241d0839d12fe13b42e5c84512c1164e18786470c4645dc2e58691205e1a3c2c9462398c220da2e5c30f0c8e36c42e58ad68bcb206485245cb861e191c3cc8db0874b2094154430f8482191c2da85b70c5616e4311914f0b32304434885230a423e9433f424181e2191c6828f93048216dc2dc830f074a453c31e8c110d22437a120c2411f26191c31c85550aa246142fa85230a42147c2ee867e874b15548c285530aa2191c2da85b70b7219fc3e9852b229e00343f4859f0d2a00ca187c5b9229e3832120cf931a0a03c432396350e56172c51485950c4247443238f932c6a1cac2e580f11a0a28a42cf809f040616542a985e50c42503c2a8867f0d021d1c82b914f015e021c630805f0ed6074c1878241069a0d443e987d5074a473c417846f0f52487458683d1194219841658310874b0cbcb4783a52906100c9a1840508a2120c90e85010daa2a6454b8c951aee260c4bf88e7169a252c67a81a70436257414384e91aa1520e2158919089e11444f7921d0a021b5454c8f71192a0d7c4c1897f0542239c5a68cf512ba35421d2c3a502e90906069824108020bcc1e04a298e561ae432d8b90861f080c68280f10c8e3e4cb1a872b0b961dac2f285370aa2154c31087470cfe1a0434786990b3e453c05789cd0f8e1f5441282a50fa62144069821504820c3c24d9482939b167c8a780af00be5a3cb4696910daa27345c58b89144628b468389d11e562f8c4dd867718f6086c4f7824d093605fc0ee8a7709de0a1a4e6d68f130625fcb49969511ce2d344a58cf5034e046c10d89cd14520a12b4ac463054205fc1858a4717923dc4126835f066a52aab49c2cf14da26ec4ac8676ad231ea45818b0d192a3b5c6838983218a47cc79588e7169a31ec6a8849b13dd5a368e7882f08de1ea448f8b0717c6336c8ca88c2ac6b3e4c323863d0c7615442da85b70b7219fc8a7868f18213e4e323917718c203942918c690b32200431786251f2617d2888c7e90fa53e4e34791cd0cfd34163238d052c6a3e4c8bb80e50a4620048884f938c8e3414b1a86390aaa15448c287a31f2558d62da85df1782167a7c9c63b0bea147c8084d058c8e3184043914f22ee46142dc86390aa2162488845e58c8e03948c285e522ee3e4a48fc1a71a090c3eb47835f061e093450c8a1f1aee336c46183912d190c3e0bf891f169229344619635061a0784187491f82fe32d44e887a928b613bc48f548394c23dc45108cb5168209343d488c30daa247c1cb9482ad1f0a8caf38ed8a90728845158cb5049a54cca4187a8a957086ca55568d871e0a229a7c9d1149909d613c827b04ea4d3c7b753959bbe2d5a534ca6907354d3e0f68a0b14d5443e6ef8b7e923f07940ee81e302fa0a1c95d8a4b145117767ec863b0aaa154c39b800d0fa6214406940f18c8e177407893948bbb027432391850aaa443a2e5c51f0bba19fc2a88638886746140b840f1813a191c8bb85230b3245dc04e864701e22ddc63440f18aa245dc07285230c8e18942fa87a304061d1c0999057026a18bc04e863101e214dc007812902021c6c39791e9013a10cc1f1939f1e562a6464a897f0b9620f4448968a8b973cac54c8a9d19b62a5c67584eb11860e7c40a83352d1510ce1f686c3105e3dac219888d066a230cb438b41169613b42778f71139640f49a7835e886720bc219889105a2230c59f891f15c910ceb458b0316ce1ea492f87730b963acc85c88d9054a2e2c22d843314c62d6c1af833114e1172e5f68e5f15fe2d842e5568b979232544c191fb12fe3acc46e8bed1cbe27dc5bd818b12c25a26253824cad0f20bc4618b41169632544e596859d663dbab41d34d0c715a0607387752d020f64ad48cb30e2219340b89177025e063c6a093271a363384137568181ce1dd40bc816f0c9a45dc097818f19660ae4b3f8479090a346c2018265095e316ab3fcc3b24da1124191567d878e04d40b7567b8eea023c637809d18fe45dc6358b4b1a0e13f427583c7068a540470c56798ed61dd48bd899cacef259c73656759cda2542b39cc1b133d59c637e9056acdf261c4cf566d902e2fb2b35c3cd2cd3) (ReplayFast.packedGroup 6 0x23c7004c9ba99a2e3466481b3009e003c078845d08d2114cb1a8c9b2ade570ca1d86dd15fe29dc10c8de8ac6b013c66481b308d2023c22882030012001c32391e9298252fc1bd83ed026955be5c68c9b0f5d5336664915b81e2080cb1681b29eef23bc4314ee38f323b8a664cb8d01e2157c1018dcd0365157e37486eb0d85013e5c680f10abe1ba410181b310623324648804e8abf157c664879f009d157e5c682030abe45dc07881b31062024432386c30dd601fc3d78b071c3a160429b8c910c79157e8bb80910c8e456ca668f770c7618f402787d50b6a157c33f8681193621d41018b8d036603c4418864721621ebc3688e012b862bfc5aa88cb16822d2c64a8d071306140422e88e6a99b456c0058b8d22ee03c4323876b19361eb43758c7f02e14ee63cc87932696218a64dc1b30406326c078515b84062e340d980f1106200348ad92ef8ed6337c1015243a4861eb2960c63d0a6e16046fe93b8a46b080c913c831191d013e8bb80910c8e456c006804f0c79461e010800ca2b31b940c081f29fff1b647ff513f911a230a5c6d6350122191c89f91770f1a455c3df87a30bc61aec5c6513f8c8e02443c691590c751da63c6925c8367191c0d983e3227e1da42979187230944fe0d9864701d214ba881c44b134942ee7e88c5a995f1f4497644c3898614120d9c0f10c8e080c0d990bb19d203648ad9103079a32bc3cf50bb836602440788647040617cc657813302e24614695c79f244e18f2219cd2b1f2d06ce3b480f10c8e080c3c6931f22b620b4674925d0be606cc0748755227e05c466487b909d604bc00786cf217648d427c843315322a7446c8f7119b6230c101888d11221f2c51c82b306cd48d6228846d2982530c0c78ba5046e4bbc93650bb88c22374219c4f9299a2f0a0d9c6470f1a456c67485f30ed206cc21947698c8e03ac1ec9102886702443238133217610ca2f9c135079a05da0d9c78d22b633a4323925d040655bc27e8a9b16d232a454b8ceb1aee2a6464a8f7125824c7c078903d111a22442f9810122ee003cb31966d0366115c23092350ed20cc471f8eb31cbd1da627e8a9719d635dc54c839900820a2c3b487212d1548d69849235073106ce448888d09fa2a647b8903d15362da460b81b31c1559b664a91fb0dae25fcb4594ab0e3e0a220d9c891111a13f454c8c9523f62a6c5b48a971aee3dc44168bc3127e305c46e87cb1cbe28e4159835f066238fc6a381b32a06086c3b456638dde11b460b919517c601a4b2fc1a703e117ce32380910be605c2ab7c78d22b633a4048864725d205c40bb9185079a13ac85d52e9826613ac09a52c18406191c98f80f1105a230c5a58d070a0211b47e0525d8ea61efa85dd0bb11ee489e02c829ca40721441aa4b8da5d22e3431a47818b6a1e0431d4f778122191c8ad863b0c7a3ddc00651b7904659b28d4c811064d456e04886470252489a493d16712c6259c3e984030aba249a70dc8ed10c532be7958a9d153e336c65a943b22c61ebc3d586dd0ede37248b288ca944b12341954633a2ca3722311c0eb2cc5024645a80908a5f0f8c88141cd995e3e5a048c0910a5e44fc31981cd01e2080c09988890c8e05c48c28623037e0164512879f17d21f4c6e094828c4704cc70d41cd8a5e04cc47b829d0c6602442978647026605c48c288f70c4622240788203037e07343d187b9184a3706416846d285118ce29781330122191c0b892030c8e0244297813302e2461431180f11b8218ca7a6c48f2889370637486eb091e06fca22463381e2080c048852f227e55bc960462b8d5a4b3a313c3a1073e0b4492e452fa2b603c429786e9040620b44448dc08a5f02448d48627258203c4101915b105a22243239635199205c4319862b061e230c8bd8b4b0a5e46dc89587e91dae00cc237807f1e9958d632380e522ee480e3c69202a583191c1f18179230a461c075515b8c46191c8ad91a9012258d41f192c0ac6b46a436180f10dd6080cab7c8891b854b062468bd8a35322ec27591a8a37732c446451a9911238dc1014b518d1a094a57dc135078e05ca313c0910c8e03a43aa81710c560c3a048c6470122189c57d915916a12bee313878c8ef72bec3bd4b33843629e2313c20301e2222404880830dd6370c04240918c4e02442dc8203166631fc444910d01e1189e04886270c8e45662f187bea1bf4b045a5409180be188c323809121be31bc8ac8ba522ad456607882031062191c44491590d9e1ba48d48db10ed61ec28d4c5670d8e212c3e987e519d9437e86f80f10dd638c4101515991922d0c5a48dfd196a16043d2853722a71dac6d850df8122191c8c2830f0e9a1e8c8088db10d761f027fed56f29a502463239185061e188c44480f1040645dc0948161011e0244599884b281e1f4c43a910d0eaa080c4618b4b1a0e534c770915a96a301240278db08c472d4431185b5111203c432382031ffa0214024804f106245646d886eb23513ff65a886230b6a19f444480f10c8e080c8c2961b061e1e8c39586eb1b621ebc8bb8b070122336ca054b518c4616d433e80f10c8e023c63f808322ee0364b0d9153061d188e3118b5101ca45dc07491850b6a19ec33e888901e2191c45d87931b6201647fe90df23761c4c361829ca1bf080c71a90de9ffb191c7fe50a58f4643f25a8c62316a2)) (q (ReplayFast.packedGroup 6 0x1c42515c0e710da11261638c5b09aa346c47f8fde85d30f64637849114560cac19682b905760adc53980e7284605bc6ca88bd00a611240068211288a08d437e8c2f05d252b2617cd1b05ea09ac4078f3d11fe2532539c3d918de124419682b7057229cc6ca816f1826035c92a4aed8cce2f9a539cc6f09220f64515832b185e19e43848aed14e625443508fdd2abd2bb62488aed065530be637849107b20cac19682b9056e068c2248c3a95db0baca564a73901e52b2224c0570892075c36586fd19f9164e2c988ca945728ac0738a7301ae00342488c6f07b22bb4b2d8c139876084438481a295db12448564a2b90e229cc515849118de0f64576832a971b235c63d4aed859605bc0808d9522ee13ac4498da694e7124463783d9250528ae2488c6f07b228ac0b79283117928ae24883d9245527360e0942e8c6321dcb3245638ac63a2c3a18c24833f3b944268880803b00745058b25033e00745c689190c6225944b38b911f56100a318c01d134600740cf8b25171a24641318507003a067c5928b8d122e24640d9917b0c9a098c3f3939f11761f54444804f1dca2404228894713de12342ca8c09093614dc318855500be453c4e680af182619fc3408c2f1fde2bb427781a9059a27845348a7315a20cbc19a8a2b0ba612d46ae8215050d2bb66ef8aad15da0a8c958851b1f062b2c2eb4aed86c20cd487487cb061620645764c2f9ee23162609c49b0e361cc425a832f13a2304a534c4ef059a29a44f04c1386c629745308ca91442447436a92ac971b2e34617917a964b067c00e8c13164a30bea8f86f92a462682592c19f18261f3c027801d1416193448b8919164a26544b28967175a2e4433f840326862ec420cc41913121a8a592c04f003a282c48c8917164a06ca609c01d13ad06ce79e81b2971b26744b29382833f00740cf8a0b91d6275e8bd89a51d2a457a0cfc9d7033e00745c68a0b19d92e360278b259ee604cc592824f042a3dcc14d4b259792590a505c91904c6282c37593e89417275c0cf801d1416013a50dcb9d18265222505cc7b08a227bc247848d0936259c03f88311346340458488890a2223145a08b4b16862f245ff8ed7194237f42e981f10622160435a843b00822b5a4ebc19f003a013c36789d7141624644a3933119ee1ebc684964310462c345e48f7117fe341c129824f06ce175c2808019093e10b491c4a0b803a275c3678cf718864a5a4ebc8eb1286265a0cfc01d033e23ac8bd89a5133723b447588ef122e245448c867f1e7a1f4c4278985080608dc39f4997a2f626923fec943224249820cfc01d033e24b44d089670ff924b648b89190cfe3cf461e89651dc9067e3ae8647125a245448c8c3d08063b940cf89630fa61f9c3f486a3128e10a2496c75d0c8e1ff694b946319d90076027876b0f3e1e643c9867f11da00747b98f3d0a3233b43678b91191e4a5c323c4c1125914664cb8919036730f4772401d8f261e6433f88ed0f3e1dac02786c30c8e14640d98b910ffa193400e91770c5e318429385968ffb1e4c5c8917b1336547a28cc7930f3219fc476848d07c6253448c9190803b013c3cc87930cfe23b4323879f0d861a043b581b31722286c480891904c61ff44cb89150daa3b9434b85191102408c7ea87d50a6e3eac172859f05e6100c228805f229e126c057801d07a2333a00ec9d7171a0cd444689d114962c94125821b0cee377c4dd89e114160a8c00e49d1823627441679196964b05f46178be30b5229dc2e98ad113c1275e50c8a1d143e2f247c18fe315a2297c2e98fef13ae0b348748ddf0b5219da4ebc30b256213bc0d489d68a331e4c3cc867f0d021e7c3b5883b109e214431c85370aaa0bcc1e08b8d1432287c5e48ad114be175c2e98b9d1fde3e0c28c84ef08b206a416689d68a33377c53b8e3f0cee16ac5f185191cbe43a440c889116493e0e033811b034e0b3c4e04cc9ad1e4c2c28d4b8da912332456a85d70ba6282c7c18a4b82fe094a505c4ef08b206a416689e114e6292c5058a2b13a22e341458287022a086c4dd8c2f00e607a27c1cddf15ae4d3c5c64cc9a912298c5168ca11fde11046ef8b7f0cee2e344af821b0bae092c565948114fe046c56b444189de11640d48440971b2ab433b821b049605f40f281e32006146a56bcddf1c7e19dcafc85ab23cd2786277845903520b344f047fd8f261e6433f88ed009e1dac3cf86c30c8e06cc5c887a716062c345e48bff1dae52242eb850f0ffa0b942cf845100be453c057911c9437401c4f789508ffb23b4ad686a28367157c0d946479e7a13349ef8ee4836701fc4188d010f4e2c245818b0d160e144c5e48bff1dae336c70e94890ba6431446285811bbe20fc3fe87ca81e31e6456b404f809e1dac0788b8d19923e0c2af92350365024603f846f1de2153c188404f809e03948bb80910c8e286a7c1cb8d009e03a40d9820301ca45dc06c918501e220c404886471a5631fc7c186cf25de18f402c8efb2cc13e0e10180f103662e344188c91009e080c0d9864701e20244072917722b611ac22880d91a5631fc8c2863b0c7a16d402c94449bd31dac31e4d2bac56534a664c04f01ca45dc8c280910c8e34aa64dcb0d08a23c9a027c0f104062e340d988310122191c0278c9b02664d7466486eb040637a43b592c09bd3490c29b8f829993) (ReplayFast.packedGroup 6 0xa6a4cbc3c722290a9e05582a707c20ba404e848f08a258b2153c48f05d202ac0478c7f010639b4244847d132e0d2424d81fb08a2035c057809d00be0b1c2558bab09d613dc54d8a9d1fc6336c15382e90156023c63f8e6d0912035c1a482c71cae123c17480ab011e31fc0418e6d08fa265c0fd84ab175613ac22884f7153e32d454e8cdb15363f8c24d80af013a017c1538bd72916199a153c83127c2502c89f83130622224487482a72a552eae6ca80ac932f0d241e388bd0f634f0c73440ab9fba1ec477f88bf1df62f5c1f080ab091e39b41748bab1926408c24d84511a1a3654007900f0eda1dc42808a99153e325465a87af0dba19dc9b88996a04712f48114d0d82de331c0df8501053a343454f4bab87c222ac1a18baaa047039c117816f26c60992807c4511f353fe61dc92c7122a0bca7eec0ab1cda123c3d88efb17ae1dd42288c930f562c0c64a8fdd295a24544cf895712e625e493095d49fbb37b468f4eff8f620f8472b4efb8f62398e1f08a498cce395a3d8c7b10e1e398c3288a48858f316c3f482c69cc702ac2478451284e1ec41748e2b171a31ac3314b8d878e445477f81768f6302ac7368b8d0f62035c07380e3198e398c6ca81bf053a1dac3d58b03015a2f2410a823d0496498477d4e63891e39b44b384511fba259c25f84eb1ff20d0c25a8737047d1ec60558e6d171a0ba4731924d12ce3fe43b5879f0f3a1e5c449867f0c621ec448a93d89ff3369c4d04e359c6a13fa7efc64d1c01398e2478e6d08a2259c7318fdd89fe2a7c65a88770c622454b3c87aa9cc7259c25f84eb078e0d0c62d87e927c618c26c8c4eb09fd33163ba8f9a971b02ac24782e91cda126c228850115322a7454f8c9519b632d4579c7ab0de311249f088cb12fe206438f89611cbe2dea224d1c7118d052e3618fdd11964f8441888192ae22fb454f8af3196a1ebc3d586850ee61bc2055c14b198a02ac17486c31cc611245c68cfd18f624546c84b8d971a3f727b3c8191ecd3f764c18b8b170e341c66d95711032232a6c8c83b1b213d9e44788c89cc702ac662814b05d236dc47688eb12f619fc4b28e631d37369c67e4e638d9e1c444a188312cf23a6c7d74db7929a369e48a8630998b052c0558bd70eea052c609c7ab1606325464994ad1306235c48a894c97af0f843298e6297530dd4764419989d60484145414b82961c3c1088213033236a434d940683331c3c1098211029606647b38c27263e1f0434d87830ecd2a1e1fe81d683330ba40a5870f0426198c418817b2cc102ae055870f2c260ba44db87bd0f82313c333866318d62d0464a898311ae3d3a055c14b05d202ac6ca8bd70332304c0df81c30382003420180d704720d24926817102de034c1f08893150e2ea43b592610cfe084c34f87b10cb2170c3e893c6833302ac6ca8cc5042608440ca8199038619fc3cb90d6998b02ac6ca8cc5187606fc00680d702de1d241f04cc5a4c21e5c0fc829c97af02ac6ca814b0f3e33141088c3b052e1b3c0bd821517ad33160a580ab1b2a1e7c54381bf0386003406b816f185e08ec2df836901a530be930867f176b06641094a8798260a6c0df81c12c3a0032539c79f207e25a620184ab053502ae055837b12d102ae71280e302de04cc080817914e625a4926800905d22a1c3888659042608440ca81970386070466182930cfe100c4b980ab0e7e213c2e24a879126502c5a58b491396341c65a8fbd09fa14048218db694e725a4071814b07c205e471288cd192652b448a894d1b32108426d496981c649344b483e102de05e45398c5b119a52b4016891518760a4c4d24a7380123f4446689d39ff252b24b4c0e3249a274c0b7813305d20024003814b0e92084c108817b032e00bc01681c30526316c33f8fd112d2166c2b4880d1012269a4e9c14b01c6493417480090e92084c108819502f6065c01781c30382100c33f8969047a2ea40b2939e932f094c5e48a990a024a3495249698e36373436886dd15fe094c50f8cdb27c24654a05474985d2112638882339062518a0a5c0e708920f741e3814b031e084c61d86cf24c21c3c6d981c104624d7a0a5c44906f6039c0a5817108920f8411989970e922e7c13581bf046251123a4d42312d249843888c810e621d2433490ef03f209924b4c2130422064412c81bf03860704006867f08061cb41a480d28467508c3878211046609ac5da95ae8467084c0c88a872b2625a4119499788920f741e384eb01ce052c0b883e105d2274c027864d106231ac5a58b49145a341c65a84ff08a6117453989972d021eaa4cbc26b042a21dc318917b122a265c3679261191e1cf480749978422265c0d2876b050d29ce3d58cf728765a043b786cf0dba3cf410982110cee06440e48ddb1bbd274e2758893024229ca0a5c449078e0f741f080e7020205946ca917709d6224c4e9814b14e71dd4515cc8d118e1b3c5a591370421052e8bb8d950e1e0844028814b018e09ac3a282ef85de56ba4e9c37b0893039c0b789d31b2a45dc45e86c309d6112402882110d9e1c3c3ba8cc48893274c073816f001a11240638191099e09924e9c0e702de063c1098c3b24c228ac68d84bd038211340c780e713a528ae0c794c129bd1126073816f001a0324073816f22ee05e4a1182e91456039c22487cd0fca503c7a78c7b0cd2)))) (q (q (q (ReplayFast.packedGroup 6 0x4d5e0e181c1037e3cf461e8665173d4d3e4758c7aa5ff0b4440e83109a3b34744d051418a7a01ac4e04e639d3e1de43bb8afe9a4f117428082a11eb92e660bf81b108be58421a5cb991cc62e64934834b2282349c97f8b9926630f8445f8e56a5ff13ac22f86eb1981349e9348b992282117c96c86eb1a4d4b661f088bf1ff545061f08a14973342d48a0926918422e6422f8e84a5ab1db43d55141a4d2117c1a58501153a2a7c6898cb50f5e1bac7a28fc5a2823f141ed52d3ab5e4b0648b9624a50736446569470a4d302ac9349283255b1b3c388870f00fa22ca952c8cd1cad4a5e3428982a50749a40d894ad1926117448a8ced11ae3352939d5af21221ef2938c1bf1f9549a620292389e7f0c94196844b1e7d48e62488f33a95a324c48a8cfd1e6625321a5cd53069652b45dc8edb1aa948d66b88402910f354c6fc923d295a04dc5dc800d07720ae41a18886a4371ef414d823118490d2e1a5921b1ab6308c03e81b108ba3a1290dd21b10da34dc0d88c9308ba140454c8a9f192a32d44bf87ab12ae1dac4d1521b9ab6233490d522b892256ea90dcd5324d252b276dc34306de221e5e2832481ff354c1a1834506de2f1476d40919066024207dc0fb001203fa441c8870f9e220a2a1c56d0a854866977878ca1af04e486b51e78c8257ea8e7c3c90991470647795788bc3002c2f04ba99aa62ea27f2c45d1fc946ae45d9272970701245c151979dbe27ba8c9c0552a9526b603b89aca32313acacb51718fba45c28adc3fd28d1409e3209026a2af4bfc3c64b9792ce2e5a1bdc89306f54546449940a95db0f9c576513f905a4a5a89bc6792b013cb635d8f2c9f8b3f146a951318e9649c2897c753235544863749356a1df20bc9da50ad8c8644ba808c11325a53fce08992789fbb0f2c8c94fcf8dd2473a4bbc67d12ed1da632187689dff1f6c91c4ecd8286580a3c0c6430f0136de25b95429b6b39fc9c94cb38c9a51da294c64d0a5132c632694f29907197490c4c138cc6281a5ebc6512261097612e8c82979b22ec96a4bc791764b62590c48716412c3e32191569493192c7664955879a4702479c64d22a11ec632c921a8e9300b4a4845f789663f3a1a5cbd7040602ac6ad88bf0cce01fc37581b1192652b423487af16062c345838bff192a3b5c70e81f3019a332c6da87f11c2a2d3454082a78b4a174a066c5131056160a055c2a7019a2f5c055834b1ab6199c3ba8c12869703341f08a4901561b0c27580cd161e2f5a055c0ab019a2f5c1f082a718fe035c047820d1b2a199c17785f7038207f40e1874905361ec41a4834b080633f463d88f322bd1ec610180d30e6621842e14749847208ec201867f11ea31ea2fbc0ad053a085411d876b24c21eec0bd8bcd0f550bbe116944901590ba64558e188467222444981c9868a3862066c2ef015607240b682e91c4a32cc17480ab013a20c41778c7f039205b47128233068a03340b1829b09b71dac8ba88930f3d08ce17480ab054e072417782330e92058c04e8c7f0bee136c68d8cb3038208b405644db85de08cc05581c902c605b404e808305d2136c200849b0f6258b4229845d1bbe3bfc71f45f7906210842fb8cf68e9305b404e883118fe035c047805f058e316c2828405053e232c5a08b4b169232546508d07196a0c4c22984fd0f5625fc67b84a10e3e1a9c7f9423385de02ac0e4816d013a0a9c63f80d7011e0ba43a48bc7058e08cc4aa4bc78e9202ac0e4816d054e0ba463f80d7011e13446588db68e9302ac63f8349054e3f742018749178e24644a84bc78e9202ac63f834906960a9c4758bc70fa51d263a482ee9fbb0bbc153874912a90bbe05581c902c605b41538c7f01ae023c174870f05de3f748088349019a255420181c1015940464aa8cb118f53f7605582a70e1e0ba404e8c6b1d372d0464a8d3085df0724328870f0156058c0b6809d05d20a9c63f80830d8633c46358b41169632544e58d0713060bbc79588d712a238641db89191f6933c63878e9a9963263c163437b91123862177c32f068a224c2758121073d072605582a718fe035c6588cf1039208d406381751fba0bbc1bd8f469fbb096461341c99fba02ac63f80d705d232c44cb82a719e21c3c85684eb013a023c0e481912022058406482c704c2309a0e4c7bb04ca099c68d81c92b5d404638781930f821dac80888930242502c5a58b3f139637541cf860f065e4eda856cc7f01ae023c6ca822d28921eec14b902983264242678ccb1054e02ac63f80d7011e33c46ca822d2052512499687bb052e064c9295029996202ac63f8cf1045a023c6ca93f1015602741748cb118fe035c4cb889328162d2465a8cf1045a023c6ca82a70f4a1b3c85690ef20520992877cd1b04c207043dd50ad815631fc116808f1b2a035c81fce13205307d40564cf181563f741748cb3813a59ec6784cb19fba02ac04e82e918fe035c04189971962058481490ad207e20c40578dcd19661b4427390d71126502c8ba8b410eda2f24b2250d7a4b21e7c14d80cf1efa586c6d850ada0521c3c84e503f89c632ca814cfdd015631fc06b8997013a0ba48df8c6aa0471c3c3e04cb181ae265c865820d112613ac658940a9fbb0f748144eff9b9a3bec36e86d116822d2433b8c95196a25fc38f87aa9df720c489f93e12816224472f4d0d936e) (ReplayFast.packedGroup 6 0x50c589818f04d226d469c81c329d6099473f8029200a141c247845102020fbc830958111a2192c30d807d0dd2054c4f589a51c9e2eeaac0c14307de335c49589a512e625c45dd955f901a2eb2830c833154140162008d6309164a74347867f0e5e12d41aa87d12c3d0e9e162896d1a72070c4da829b0802300c6b18369074e122c28283cb266e052413582650192064c25a872f0cfd0e9e162896d1a7210046018d63074e07dc28343a7858a25b469c81c3136a0a6c2008c031ac609941349325200a07fc34785050cfe0e9c39784b4a00b300c16284011ac609944b6829b136a4c940808db5091e565c4ccc82f1ab125b64b684011806358c1b482c509361dac395955f2b0209a48308c810cfe1a0434b89990f3e4cdc05681bf0a0e122c2478113200a017c031806f00fa084c228859b0a6e15a43f895bb0b4a169c26d8be30da63c7c5f655bb8ba6553430550058226054c4f489eb1a263dc45ff8fe3160e3fbcb2894fd0cee377c22d92ff2009567e9458e3ea88351044c14f29a1d20c424ccc79f0802300c6b182c506d225b4395955f2b0209a4830867f0d2e32043b5899901f2393400f848b091e3ca4acbc3d31fd53ca6337882f1ed6323a4ccc2c5180610046b1896d0e561dac00580bf018602b425a89990a0e3b1c9f4914b078207ec1e9882f05e620443378f29191d56060c9818f0cfe03e439a80c30969557e39581c30d721e6c67080ad04d24cdca098db492db10046018d6306d20b14abc955f22720f4cac08193031e494c4b6826b2b0b3d8479e5581ab0255e2aafc2c52abd560613282691e7a070c3cd9337015925b699b80f9015a030c0e1896d096955e614d8d3903863cf4134826b031e02fc07c5409832609a2601c2c52812300caafc4bb039e4fa4abc954b93d2344c75d8bff160e2d242e987ab0f5e571c38e93cf8da61b7c57f4c0386d250241628c030d521dac14d810102aa4f3c4f4888917011aa63d586a916062c1c5e48f71192a336c1298367081a1d62601c36928120b146018b2902aa040414d8d5f1e8a1e7aa04d55f28120da416284bb22724fa41e983e50012001caa58e171e8a0524689829b160e342aaafd409097644e41e983e527d20da4162849b2abe55e60aa8f45020255c63cf829aaadf154c409555f93d2344c5e48f7117fe2c1c7f785d70ba61eac3d7876b0e3a1b4c36f829b14fa541c5898a110496169c1155409a04a0da416281b11807427c0aa8c0302025024530509f93d2344c5e48f71192a2c1c129824f06ce260c3d787ab0e420a8c369929a98070d9c15282a306c605640aa806300fa0404059829b13761dac55687ab0d52146c601472b84d609943958ce1213d55366ea8aca89b7168c2d38bde86d312dc763836909b6259aa95ce451de6502a26dc2c506d2136c69c829b02020f7c1e283d72a56224c4b9954d106245b4722554d838619fc5898b77012e149c6e9552b86d20f7c4ab94ff918e518e6398b40a8ab070c82b946289b70f5c1ef84b709b620bc9f444db87be136c1e252999f9643021b4c4b7058a0da425a4dd38b3e186c2cd42c587fe08541178239047a5534aaf94cd0916123ca9582c525320f7a162c22f042a08e411e954d2abe0ffca66848b091e54ac94c822f07fe08e411e954d299a123caaf848b16ee391c25584b3042a0f4c162867f03863be40bd824b143e344c0aa8f4502024962162c20316ee391c10a8681058a51540068ef9006a05ec34d86a104963b9450f8a211a262b445c48eb31b0e52846e985d6858b19e41018007032e149c16287cd29fe15a470b552b905e55bc1ef54cd96ee391ca9594cd042219fc0cb9454aadf093c50f8d1302b20c1caf4555f89563b1a94cc8cb25322d02aa6c4ab0a0e4fa4245954b80fa4422053c0a700920a72aa1c3ef039d54ae7238b770425548e0248148a99b19e4a6654f38f461d34a66c1c320395206381874f0f795066686941903fa4272686cd0d1846520469c80ad21223da43d990250092040402f8371014e05248aa819702a60f4c35189e92272235c63c54819a1a07ec469850a9a1b50640e181c103f607f4a40850b0a0e2e3c1f794cd1c8e04dc6864c97992e260aa66c66d0f465412a48d59f0681520602f8d5f28ef224c089954ca85f0f5ca174bb58cfe2e945da5469880608e411e8e492c414946245821118763da45d287031abe141c69c829d083e08ec9285463838206fc6b18f36a86b22241df540797923dc45ff825121d640f42e98ac995924dd2982c48b042206fc0e082132c26501c47b86490f1e4d1434d8749260a0ca4196855305ea0f2aa03d4072a0931de4bf825118ee174aa03c48b04222734a038c231abe224c08988c716822d2ca1a8f711a760d9c0098152a86b357c2458211139a584c109869b0cfe1cc438d90910f4656bc0bd81bf16822f247b88bff04a20d9c2eb93750fc2284451982b3080a0a6c0d180090291501e24582130d3650d2889d1130455273624583d7139946f641791bc95b7133428343958dda1ebc5838cdb161a3284417807908de2b6c464839506214f8e20081c11a721cc49db53c3924a26829dbcd39053a031c12153b5a912093c129821b2b094e4e16595bea7071e0c4c953718c921ee22fbc2691e8e17da9b1c99d1dca4d2e3c9934aa6bf07b40f9803903794d7619884e3073d)) (q (ReplayFast.packedGroup 6 0x266424544f1858a3b1c0b2850703fe1f021b4c2c50802358c11782d7113e0a6c0e195af2c1e09ac0fb81f91b690b5e848878b0326583a162c401058a0b5c6b1822f06d236545d5829b037e4d5c332872b28a90da607090c085af0b1416b836907d23b1a1b4c2d727d20b141b484f1155a2a34374862907c620bc16b88c9169632845a08bff1ee21b4c36f86cf07ba126c20089670a0e114457a879d0f2e1e7c33f8e5b0cb2147c7e74e5b905e174cb288fef0bae169c57f8cf51ec629dc5528015059a4dcc28d4af5813a24ac4d189a1053a201c0b289290d8e1672556c89312ce1e7c67f4a8d858a18a41f1882f09e20b5c4648b4316922da465a89670a0e11447b6893e8c5344e4278c36905ae0b1424d8aad02023654099800f1126392c2828451091620bc4658b4b1686272c5b48629073e0e7421a82d109e22a345478a7115ea237492f89390da6244a314c82f11962d2465a8b4316d22cfc6ea8b4b19422d0464a8f711792003c197862901c6316c14f830d130625fc46e88d9108a43a2314c82f11265a1c314898312fe1e9449f871f0ee210e47574e4b91260f8c1ee88c716822d2c59f8b4917923dc464a89cb1baa32d481e8eb312fe47ec31487a50e3e1dc4b498aff073a2df46bcc33512c12ab61628aad07c60f7441788cb16823dc45f882d7058a2ab41ee836907c620bc4658b41192a25fc4ab898311ba47ec7598b49196a2d2c6508f7117922d0c24d83ff096a38cc11e8d79299a1ba43d2871f06c60cd4874896116f229f458583fb120e1ab46ebc89115cd35e616282d71c6631fc25a823d07ba0da41f1882f0936114481e8f63042a300c128806b02f62ddc77c828f12552ab61b482d7058a126c2828451091620bc4658b4116962d245e48f7117fe32546508cb5155a35e4759903d06c6260c4bf91fb1ec60cd446e895700be43a425a816f061a08541288c031e0a00d403589f3230a32c45b9965112c135e64c1897f11ba255c25a8e33042a31fc661816f053a03ac3b5879f04a259442eb94fd2a0d2ab619784af015a392c0df816f06c6331a1b4c2d7058a0f4476342d7858a126c20084ab171e098c25483691cb6375c0df82d702620f4470c83b71f6a357a16bce5b0802098c1b48b8f09560b1424d82d705361e7c255849b058a10045c7826306d2396c16b829b0ed6375c0e18893118e2d0459f8b4917923dc45ff8c951baa32d4a7e87a5155a0d9c14f82a309160f8cae04aad8dd20274759897f23f640f4314811f1a9a26ec6e48aad0e361c8c28d867f0c12173429b865916b90b5e0808d950266003c44988c716822d2c59f8b4917923dc464a89cb1baa32d481e91fb130625fc31487a50ee21db47578aff0cee2df44dd896105ae491a314c98311ba18a43b68d7904a518a64c188dd12fe40f430788430e4635e43144dd7975634e4056800f0ed6040409881331126231c5a08b3f16922f247b88c951baa32d481e91fb130625fc30794fd11ba210c3918dd70c51396e25582c51cea02b472d81309ceb0b1425583e90a16392c74d8369095a100473a82629d37194ca6d4e7587d2142c0ff81f7037e392c73a8b0316ce3a6c37493a71edb1e94480876b13413a6e45f81771c1e3654015912d1ed939d60ff81f70386080c3b28bff192a175c2e985a11cea19fc3cb873e9cb70b1425583e90a16392c2458401171e080c131836909362eac69c80ad0ed604040998e5b1df2009c70788bf0dd220cc3d2904116062c140358bff16d2399c8558903274d396e3b5848b08a21b3c3d28f1f16062c1c5828f7117fe32547028b6921d659448fd897f0f2e25845bb8b79274e3a843fd8b0a9c97023c0fd8baa86d30b147d182c507fe0da40998a728a5b23c44a843698802098c5c784ad09560b1424d852d1c961b3c93087110e3620c44658b4116862d247b88c951bfa32d44bf94b70f4a1dac14d89a3026236544d0903d001e245457b838516f20da2725c2c5091e1004131906311263a6c4634c0386ce3fbc12882a31a9d18a64b08b7d0c3b362411582508a5b123c16283a787c6142a1b4c83b12c10b1624d8401074e080c2968369058a18741318b2300be01f4314848f0e22084c0bd8253143e2f245108cdb16062e24579461d86d214b41d382031806073c30e8113112620bc77b4c03a7d218a64178b29119633dc96d8b490da632d496b42c5874e0b142008d6328aa0dee69c8f610f2e415ca04867e86d30da42008d630916141a1b4c48b0a5a0e9c101836918062c8c1bd805f02f618a41094c038916392a1bdc253143e344c52f8cdb1e8a05541b188c707960404197837a8c530da429683a704061b3c31487110f363d144f48ebb17923dc464a8b49267e18723cdc3cb19ee1ebc7c08e5a8c53122c29683a7040618a47a28d5e8c532ca4725452d86d20e9c10182c50a5a18a4245879b1806392a802c2130b3e31a428f81a298072c8c02f8c0316822d245e48cb504a61ebc0bd8e4f8d9e084a601c79f053604040aa89e916522f247b88c95267d1e6e0a183cb053614143b584a90f564eec70c4629858a55c41b482c5074e14b41018101028605541f789e91d762f247b88c95169244e4594933e8c3b12ec9f4452da8aa34e4056879b24a618a430e813f1626415c296896d9e0e17d21d3cc031fd60da42008c031ac60b144b6829b074e) (ReplayFast.packedGroup 6 0x2d0c5a4851117fe32546fe8cb50ba625fc2c087a50e4617e4315403b9d7200ec04e86e9225a234467b403b80760b1475c912d05220e0c0e2850507c60f741e8882f11962d045a18b491ee22ffc64a8cb523f625fc7598b9d21d63fbc1b385d70ba643a4151872312c22de45538a7d1616146ca7e853f0d5e375a0e2c2c51d7244b41488383038a116c1f1882f11962d045a48c95196a25fc7da8fc39f86358a7dac95709be107c61d82130d9e1e943b5892a88b70a441c182c5038a407426f841f04261b3c61d81bf083a0ff401d912d08b604c4196882f28424f1222dc41d080a0cb441788cb16822d0c5e48f7117fe32545b4903d173a43ac1b385d323f625fc15187231f6a258422d8b79127e241c53e41c580763ae4896829107060f741068b8f038a13240e0816f1b5e30ec10881251b2a04cc0bd802d21de19a44498b7711821e5c5a08d3917923b9a75cceb921813ed628492b904a13ae61ee83e305220e0c75c9613225a141c8dc96192b5e3ed46b151b985220e0c2839613058a137c20f8bb51876084c3c2870d18d62d0464a8f8192fe255c4954eb99d7207f47c0909ca14b56bc5cf4f8185220e0c0b6850a9d73023c6ca941c80770a441c1803b0cba440475c808f18fe059c0b08f8117560a7406790911ed21d343dd869f0be93e0601d865d0386429275cc03b0cba0a441c19613214900ee1488383007651545d98e4b9876064c0c78fa31b2a19fc601c79d287d2ece0478f8118fd00ee027912d05220e0c06c803b00be023c04e8c6f11a236543748bb30382100c20288cb16822d0c5a48bc91bfa32d48cc85810f4a14e43b5876d0536541c7734bb38dd20a743b587a5160e336c8a8906281b303648c281bf02563ae201dcc0302de365400781010f621ba4896882d05220e0c2828daf058a013c4658b41167e2d0c5a48f71192a37546fe8cb52c761e943b5876d00762e3c0e08c3b04224edc34a91b880771ba481e898323f645c46e49199176600ec6a64c03858a013c89683e307ba0f44417889311822d045a58b4316922f247b88c95139637f465a903d12fe3acc8fd8c0302e204046ca800f1c9612847b74c03809e059432c86e90f4a52dc3b5829b042a300a923cddf209d425684a87c2a25b0fa4860c2910706142a830cc6f065a30ec10890258d2a1d2280ec291070614142a48fc384ba08247dac1c129862eaa69acd3526e939c605a8e709f47063c1188baa9f0308b45d54f6d8da619da73dc02909012d7e5a588c691a320bc41680a08c2b0524a91853118760844201819316be4682077cb13027e03bc5cf431d8f76084480c81930322003433f840327ce3f0a162c61505220e0c89c88d115b6141c13184c7038239ec33d901d0d9e0b143b587370f4e02b4586810106390b16148838315b644e4468850704c607041628d391d37040410a94ed02a939ee89c88d105220e0c56d850704c6070430a93b70ed6396c36786b90f4e19fc58686951a76438c61d4e5b8f7608440bd805f04a6229c0ac47358e7a1cd469c4d0d846206443a58268803f007c07c48d185220e0c831861507c60fa456d850704c6070446893b70ed61e743cf867f1a1a1eec108901902f602745d58831042a0944a028e109a1b224c36796590e0d234614883830a0e098c0e084c715b6185433e867b12ca1e5c80e89a1058a248c48c8d95025604cc0b281610ad21c4ca6b8c3a8c2b1854686909111a244e40b282c49a1b1c0c3a795048c2b26dc30a43538b7e034c1a9873e951b39240fe823b052d185614883830c2a141a468d1b5137d18564688e5107ca5204148838304c6133426381c1203a0b1469c93b70e1e1c3408080c70e7a20b4724943524a2185486948d185220e0c89c8adb0a0e0b1413184cb13220704aa190fd1a72234406393f886d3001c0d142c585220e0c73d42938ba6169c6a690d11c7d0a4614882c508020ffc4db8969053a0a6ca0693e885230b14149823d09560a445d283691d8e05943e044f1891650ba1b4c4f105260a44162823d174a1ef42558ec7051a08e41b483ff1bb20f4ca9181491df2001c34d81a289e30a4c255850702023a6a149c29309e212b41628f691a7224ac3874293858a2a341498d0c95eb1e8c32e87b8852742441498af49a1b2a3427882c51a7234343e081650a1534362568e5a951b10042788b8f095a04041b482c509360ffc5469091136a34e40e1867f0e361ef43e087a31a1a3764a0c9025184601f40a989e917923dc45ff83630ba63db41098e5b9256123a686c2c5151a42443e08d3903861ef43d1867f0e3626d420084f1171e0da4080849b07fe3a6c2858e5b13d22f247b88bff06c6174c7b682131a1a050c58983ef01293db642380bb02f6068c12880090456284c5298ac5068205242d94e5b820210045c78e9b0a160b143e084ad07fe054c02f8e5b260a0fbc1d789a29d3718a42474e5b8cda1852546c4f1095a040416283ff1cb6534432494350c2a2a340a94e5b858a396c74d869b0f76084c1498d0d0f813a6e16287bd0f860a4c68682109cb713c424784ad1cb639d64958d389cb70b144db44f1858a26dc2784af5824a365463f81971df12a3675d8b4921b113c669c89b502020b1424d84f11d8e141c9f48451091607fc3e086291bb2308c1ef83d3106601f40a48153015e27ac7f18f628c53))) (q (q (ReplayFast.packedGroup 6 0x33dc3864541800a26ec5f189e30f964654447812289e30b0412b81fd105e00ec03e940089030404a8b42f1a45a16ca0fec29107060bc41e581fd285e35c485e8e4906d304dc1a283b683fb095c1608369105a0a441c182f10796141416286cf014e137c4658b49196a1ebc7b48ba51e3207f47248a8d018e34e21b4c29107060bc41e5850505820b1412b803b0d9e029c38680a10f5e54ec5818b231652137c5e48c9523f605541278253080a00dc05880111a9d0bc601d86cf05820bc43868b7701421ebc5818b0d160e2f247b88d3b19b60da41f2c8c706c60e440aa4369814e0a441c189cd18761e5c0bd8ee71a710bc616082570d9e20b467b8257058220b4162803b0d9e029c14883831ed22e9438182f12a9e2d045a58b431ee2325469d8dfd06d2100c2788405207a0d9c747831d129628bc1d7ceb305650da61fe81c11a720a7411d952302920da461d42f18e06029c148838305e20ebc1eb89cd18761d2419643af974a1c6c12b82c1105a0b1401d86cf014e232c5a08b4b16862f247b88c951a7637f41b3903d23f63a3c18e8af71a9a28444fa93751e0a094218ec0710036160a178cba51ed2392409c8a8c84af0b0438786cf0f5e2c1c66d871118d621c416082c50e1e029c367803b0f5e2c1c66d8b03192a3dc45e4871116464cfc956805f0f35029e2a08257014e0b0401d82c505220e0c1f281c1037e07e40fe84031ac615249f4831d16ee1c1c118879704d20994a1f82f10e5e03e4014848111f21f345dd89a7075e0fbcb0f431d85220e0c162803b0582029c12b854107ca07046b193e903f20c7420181bf038651bc3898b9f1ea61a4c73d80f887cb1b3c1bb932324c22ddc41688cb16822d2c5a48bff1a7632d42e985d707ca1e94288876b0e3a17246e845418076095c16080a7058a0a441c194550a82141a2e4cb7700be01c40328c3b13761a54892867687cb4c8c5bb80af0b92054c02f807d1e3a30ec201818f0d2a00341f2867e8b930414083913c8a830ddc991926116ee20b44658b49196a2d0c5b48dfd169634ec5a08c951ee21b3c4d78c3b00be16042c1854323f617242a08153016702cc1b145c980360d9a2a1cdfb0f4915062a185410d662a94922893686ef3da48358ba4863b2e9437b82312c1d095e148838321f2095a178c22d04ca02fc14d425785220e0c3dd81930c56012499c82910706406412b800d045a3d8212bc62b00160c72024c7bb053a34e46da804904ae09645cf40a780760a441c184c90a0a0f5c17884750c560ddc29887bb2032064c84880a7053114c60e181bf214911d67b48ba50dee41ac11881f92c1d0bc626493e909920a441c182c505e218ac1bb8475173e14c4006822d1ec2512469c872b20ad14c6148838306ee13245cf862b2532406401182310386070433f84030d32120223ac62b001606fc18ed32900920c721bbc0db1f9636d472681bf04aa02b2178c2c109920a441c1850507ae20bc36783770806070499182f11f960f94465867f16921a5465a8c3b0f4a39fc3b585f885e31324148838306ee100c0e0932316ee0bc41f293a31e2e19fa1f2c925234245ba178c4c905220e0c1628377080607049918b770a0a0f5cad8803b173e32049d185f91a72249411684750c2a0bc43e888b50c890dde264819106ee2ddc99482310b910dde264829107060b141bb85f9032214141eb803b07ca14c473f804906e209bc006868f28de0b0c240887911f10f960e181bf27460f921bbc79706ed17e614e943f037e1a3c1f2cfcb173d0dde2648291070614143ce8c810cfe4db4349837709010b0685a82c107a64302160c20300760b140d882910706141c28583e50bf20b0453984c5213e0562539c403085629cc0a989e91ee22ffc64a8b9d1fde43ac2e9897f1bbe1c8c5bf896094e704040898a72935f1a5412b8f610e250b0614883830a160f94283803b058a017c03e82c10806137c0e0862b119f4c8c5bb42c185220e0c28583e5007601f402f85f9119e0b1428381b1098a107c84f82131e8a2ddc38382c08bf30a441c1850b07ca141c01d825d083e17e402f8ea9042509764db82910706141c162840309be070412e9323174a1ef22fcc03b05220e0c28583e50a0e06c41628405083e26bc4db8f71192a2e744bf85f912ae24ac3dd4ae997922ffc64a82530bae47ec4c1841124b51d960aa94a1251518ae1098211032218760e084028bf31c3410186cf1d5220cc58485110a2a2e9438d8f690bf22afc56a85810ba614dc2d0861d02a60404089864f1b611876419820313d227ac7f1900114ee4ae457f8539280e5692160d2530c96080c30e82c1162618ec7ea85bf0019187632594fb15422c4a2fccd3b1942054c800959e88b719f4574418797fe32542e98eeb12f2210c7ba403b807602ac0c382c508b60a441c1850703b2137a0e2d2a311cd061e01d92610e36116c162870f0e221b3c05582910706142c831850707c60fa426f8831080a232c5a08b4316922f247b88bff192a37f465a903d12fe1e944ab876b1342268c48a81c5009e52dc3b8838510762e744b08b7916fa061c30e41c590621d940e285d718ee01dc035946688b700ec148838308b617e40e181c1037e100c332819104ca08c41168c7f185d17e601d829107062ecc61d8fa31e99116e14883831f8507166358b091682) (ReplayFast.packedGroup 6 0x2e3406b8c7e8c3b00a4013967e88b7144c3f14355814e0f4488c42ff8dbe1e9212ccb15230908de52b8b7e8403196488c41c7814e116c30e84cd038e1d2cb2688fd18fe09a410982370705071e01d80a70d8644e41f482ff0c3a133422d83e3105e0f441ee81c71e7a1d743af88cb16862da4362818f04b2141c22883830402259c25a937d10ae0d5400580c9297e357c4d087990d820e1433487cd1f91357e01d80a70d862404490893f070a157c32646c5814e44e41f4803b0d860f8c41783dd11962d2c650845b07a21b1477c87bb00be31fc2288383015e126c7b146c58c3a071c79e84cd0d8a1b2c6e789a0838f00ec05386c322720fa430e84cd08b60f8c41788cb16862da447e85f704de366c77286650a0e235c0e384511272357c6d1c901134123f601d80a70d86187426685070706191c3f288fc9b37029c13781671df1357e053913907d200ec36182ff07c620bc30e84cd11962d0c5b4867f0f42064c2fb85071dca114446b87e5127245ec85742ff8c3a133422d80a722721d5c17f90830f7a05ac3c490be8c3b116c89c83090c3a1d0c642461d814e44e4184845b07d200ec36183e3105e0f4430e94810f8219fc89786630ca21a9409088931c222d045a58b3f16862ffc4e58dd51bfa399c2eb8eeb059e478ca5b86831d4209fc8a04309814e0fa401d86c307c620bc1e883dd19ee1b7c369830919be286c49b88cb0ede2d045a58aff14fa19dc5e48f7117fe272c561948d1fde174c2d98a77066a223416684ef07350c26184804e8c3b029c89c83e900761b0c1f1882f0ed6337c3b5845b014e44e41f4803b0d860f8c41783d107ba1e3430e87890242224c32e86630cfe1a04751445b814e44e41f4803b0d860f8c41786cf08b633dc87d4cdd9dca1f94891445b8d9e029c89c83e900761b0c1f1882f08b6259467b8ba497af1dd44498fae88b71b3c053913907d200ec36183e307a20f7467f89a11346240435e8807125210ac22d8dc50e1913c63ba8fae88b71b3c22d8dc51749116e417845b0e862f5c8c0929f05a213c263bcb03161a2c1c5ff8d3b19b605540ac93e100de095c4638c770ba6232c41f95aa98ef2c1c66d8b0d1a7605540ac88c7111201f402f81011b1a2c0c7b886411c1a18e431d8553281e48641838366985f232c5a58b491a762ece65a862983ae18a2595c8590c692c9e3d595c30f5e4f844638773232a50c457f4a8d866a22341cf4a73931e1412247d48310c6246460d966e83af05540ac806f1acd029e01d80a7036a2cac247815502b201bc6b381d7105e3374314d5c50f561ebc3b792b4891f00ec0da8b2b03ae20bc8b641d783ae00ec053848f0a0e131c1318919233e1b3c93089651f7e2684689876b27ed095e084810317c5075e01d81d7165618a45818b0d179234ec0ac805f14e6123c956825694e700ec0da8b2b0c52273658389af99b654b2314c629229200ec05381b503ae1ebc36787ab0ee61dac5958b23164e01bc247937b16824cf2314c03b03ae029c0da901f13d23aec5e48f71192a2d2431486cf135e573c247933f136746745c78506935f00ec05381b5203e3aec5a48d13160e2cac89c83ef0996141c1c1848f12ce20bc6d187aa8c5300ec05386159c5e407a0ebc03b0c52075c30a48d180be508a0ebc0a7007606d40eb882f135e1b7c36988cb16962d2469d8cb52b8637244688d6702a926be0eb803b014e33e40da4999905a33da49bc77503b1249632089ed001a0504b4148d1905e232c5a5806f1d9d18a601d88d1070625cc31481112a421ace3c989a28c53234401d81b50c521aca468c8d120ce141c2649133014e00ec0da86b30e36075c4178cf907de232c36f86d3169619dc69d815925b6017c108844d235523e6276822905092346053803b036a1acc3678cf916551ace247803b014e06d40eb904d11f20fbc8348cfd0d661dac3ba88d091f3132428348d191761e6e2838713934a24646b146b38d9e489c3884645999e03241dc41d7965600ea053c03b1656029c38681d70f1a574a0ebc03b0222075c4cc81b48c3b43f42fcc7c10f12313a0ebc48f0076599c24780a70e1a17e430e8213233a084401d867d0cf6075c00386448c3b123c386803b012e187433e867b1b361916a2981a28c3b123cb33803a8bf3029c386803b05fe17e430ac48f2ccd17e6053870d2106308c417803b022235622e4c51f0be90b1603e93f302b10b0638782ff2ccd0a465858a51136507f63e087bd0cda1d4a053c07d0076056475d8b4918d606d201dc291070600ec28389b7014e07f43de93e3171e0b141608403083e1eec0e188830f4513c629d8ae4832b0844b098195038204dc2018bb504761e1414d41d9912633ca0cac211032a187201dc2c1058a029c01d8b23014e00ec0fe82910706017c109817b03b20f960aa825dab7a27a20ecc03b03b2018c037805f03fa0a441c182110382100c0ca80af1376084c0bd80a7058a0b041298a1f1442336c5c493e1089215046f187ca84af56b410941d983b20f5c71241d99abe07f4148838303b2084c0bd803b014e0b041298a1f1a26297c66d83e483b3029c160803b058a017c591825703fa0a441c193e903b2097212bc03b014e0b04162805f1646357c46888cb16822d2c64a8d3b02a6040408988f71f020a720fec2c104ae1b3c0fe882f09e2)) (q (ReplayFast.packedGroup 6 0x3956463888929ed38965a08b4917fe32d42e987a50b42454a6f1c00d1baf1e7ca754d9b8c9a013c04385551e22165a5f5cbcb0f8a32cc1f488f3905e2fac01d47c587c6027c32688f30f89357e0be95f88897112c40782f491e7193447980290a5d2fae3768cf691e7001c04f83e30c9a23cc2f9802b171b4bb42a9859895cf0f743f14adf90a2316a553c09f12230aec1964905a2f633b44cf88ff0d3a25c49a9859491f7086c4b048f9a06a09323f1c8f30c9a4354071914f0f8b45dc0bb47379b624abc2aa81d48dff358c01d850713de120c117826b04ca364c34d800703411b0e40c88250f95189e55486eb0dc22cfc6ea8b4117fe019c03984db1a9a0464306854d0f8a561a30ec8931a09164e44985a30eda1eac8ba8b07103220947028cdb0c1e18248b1811f1c59157ea1388c68847594457f85d30b4a595496642ff92223fd4485412995be2d22053c0a7126e06d2064c3e30192027c1638129014d0b1e074865902f104a60da889300761dd4090904d1ca2367c5818b0d160e32545168e0519b6183cb2783832ace23042d388150f96397c6b091fb1b9206ac47c82068193029c0da88930eea00ec3758c8d0369029e0da855f149e157c053812918c2453c06a866328f2031c06482c7015e224c02f8121007638ac5a58ca1139613b42c9904c858f132416382650846316a094c1290cba42a401d82ff209904a6053803b015242840ba80e7025203a22afc55f169638aa2afc0a702ce05b41ee83e31126017c090803b1942272c276855f229e02bc83f859388de20bc7b1455f807602a409487550f861efc7d387830d2a433a094c03b05fe41fa053c1210076029c333865d0cc6224c09483e307ba01fc4188e1116962cfc5a18ca1139637546fe8bef0706157c33b86e52235157e276848b0abe11646ef44ed89da2faa2afc31306220a9415182cd1ede13b46ef448b88c623ea1c1c5a30eee183a17fc8311c222d0c6fe8b3f1baa2d2c4e58ca100fe224c090846f0dde119480092ff237a033424591988253029c33386630076293c03f88311c220e0c82640a7814e0f740738178814f378c83f80a705fe04a488f4547854a43a217fc665006a03a401d86ef10660bfc0da448b8a223dbc7319638870700ec2378b4116963dc465092ff2002473c76342ff807601fc09088932aae38445a081c797fe399a053cde3007641fc237812102f20fa4449882f014e1bbc03f95571c222d2c5a18ca1139637f45b48465200246f418894b726120e7c27691d5127d029e053803b02521efc3e18bc10dfe1cdc1358267098a0682094d5af0de6566c3e040a781c247b40b8403b807606d40e3803b014e1b0c3f1812905fe224c1aa8383118e2d045a18f7117fe325481e8367173a43ac2e985d723f625fc75989830036168c46e896116f228cc5538af71616151c1fd82b30a360b3c40b890515cd0e0e32e8fc086ab1dd467942ff814e0f4409481c70fc600ec36182ff06aa232c41682010cc60c245818b8c86ab2d045a48cb506122e3432e42ff8252071c3f1803b014e1b0c1aa82ff105a232c5a083099ee22ffc64a83630ba60a9c4bf80bb094a168c4b08237846e0d0217fc0a707a244541aa81290fc6071c01d86c3013a05dc09688bd001e00a401382ff091659fa17fc82f11962d047b88bff192a4c2c1b185d30bae0a9c4bf91fb094a168c84741298fc600ec05386c30abe20bc09483d1117604d4a108e188253157c3f182ff014e013c0e3803b0d86189c09483090f1a366c9b58c6b0e362d047b88bff192a2e7481e90eb0ba625fc4b085b3158e2df2094c03b014e1b0c313855f105e04a40bb911702ea017c04e80c50b2631ac3c68b43225636c46fe8ec2825300ec05386c30c4e45dc0978129011e47a4013802b0c3a3b1c1c184510076029c36186270abe20bc2568d5f1b36449c67b4d9b8f1a1c343e04d5f8c4e20bc2c98c6b0f1a2d0c8959321134118760539177011e04bc17f87e3038e00ec8ad926d08023b722afc03b014e1b0c24583e318de157c313852f02ee45dc097861c8c4f1934328882d0b25157e0538c6f07c6122c17f87e3038e00ec45d81351c32141479184a909bd0bfe05382ff07a23faa17fc1c70076029c3618dd71abe224c09088c716822cfc5a48c951baa32d42af86590cc61dd417f87a50c22183ca7e85a31306236473b8627125e39ea313c4ef09da3aba2afcdd7038e00ec05386c31abe224c4638b49196a2cfc6ea8b41192a04843138bef0abe13bc27690c297df1de472a4627814e00ec3bb860f0b46366c32e455f8fc6375c0e3803b014e1b0c6af8893118e2d2c4e58b4102422fbc2af86e30cba3724712845b0c4d2fbe3f1803b1abe04846eb81c7014e1b0c44988c71696272c1cf8331105a36945468b49196a2d0c5b48b4117de1974712925f08b643a2712c0a71bc70f8c5274d5f9bae00ec053864d1c4a357c3284dd79b9e375c6f18e2519ed39ee44888031b49389601d80a70d8620bc41683e31965378e6e780a700761b0c367855f2965375e6e7803b014e1b0c44981210eea231c59f8dd50c2214dc89096289ba3210c3918e269b9f420c87e86f72b5d366e2af87a49abf157c67b4b8d8f5642c43ba864c91fb1f441794857920e24fa144c98312fe237446c8e5f1c7e086425082888fc7029ca2e46c5a22a) (q (ReplayFast.packedGroup 6 0x9b423b8d6313de1234a7386eb0d9e413402183a5078a0f442108f4d117613bc771887f1e0e1554788487f8c82415c829851f10fe16dc2fa44ef8c821f3c290859f0b2a1544829867b01450e96376826d1a2a1232021c6ed209a09b423b8d6313de123422894e70dd61b8436a86cf12ce1e447b289b31112306c8bd9679014e048403c83ef293a279c4f58d7719d637547f1860f0c220e9425a8215050a010c2f2854d155e29ec2d1887a874b126c1978e9d073a13bc16882cf0a9a2abc53d8a710b5e0e9454149b3928a26ca7b2c8eb2a3e26ce48b81b28f2327bc4b38477133e4df44a281b284db1bac37686cf04da246c3c894e70dda1b3c4d98c7b11ae260c5c38b8919b632d49f088c725aa223c4458c669d4738342da85b7204e028e02785510aa615542c490570cfe1f4c05187e51993008435149b38f22539c4d9826d129e013c03c8b230dda1b3c837494fa9ce1bac37086d50dda108417f81330c9a1aa43b5894f1682231c444863b0b42174c56a8ad114c62e1c7f78758929f2f247b88bff049e175c39092411991108603c8159077650044f48ebb103220945ff8b490ba6231c41f871d18cd09b63c894e70dd61b8436a86ed0d9e3a8c4a78cfd18f6245448b88d708420e8403c8b2304da0564a0089e9103220945ff8c950ba637444bc44218dda1b3c67e8917122a31ec751894f0f22539c4d986eb0eea3d348a186a908413d363ba80790222379a799d3e112db231c213c88f11162fb2210c3d10cb2141483b84210a424c1a136c64120ae3c442aa8f0723261f942b587d312da16dc210842711ea18ec7b2826c9e23190458f859d0b2a19fc9618e910a4215ac7ec494f9d461bac37686cf1f564f949a78cfd0d9e1bb460d8917129d3a8e36786ed0f22576468ad4e70dd6345449b83a09a2b3a8ca4e8d151e213c5e40c95889e234f84ae18ee79a6254524d9c6ed0d9e26ca63bcc770f553a4671191550c821652026c04d26311e4637686cf0f223a4276ec3d7154e027c196832b056e0ae45dc88bd2ba21f4a750c32b291e166a748c3d72a7939ee22589508f231bb43678791079645743758ea10d9e1bb473d87911d22539c02f8b231d8735c46b183a89d7303742dc90570be93a8636786ed0dd639ec3c883cb065a0cac5dc8d7105c631ec7eb84250fda00c420188ff0fa6166c33c834f0ad215ac6e98e189d230f2c04f87c5065a0cac5dc82e318f63f5c21287ed006223fc90f859a8f23539c3c88893118e2d2465a8b4b1a761b8436a92d51b923aa41d347918f2239ec37086d50dda1b3c63d88d71d423a42754c15902aa01b49454ea1a59e41bc38f872113022fe41274e9198f6235c5eacbd50f5525b647f87d30d3a25b23c8c6eb1d421f1408786ed0d9e33f448a8e910cf61e449a187d312e245ec4d1876b14e925b63208b1f0b6e15544b64ea3969634ec80f4ea1926e539a748d4e70dd61bb448b89150cfe1c6c6988e91118e2d2c69d901f06aa1f12748c889112646543c987d5134625bc3e94e7b8dd61bb43678fab27ca4d3c67e8919122e2454131867f0fa6212c6de491ba7ca4d3c7d5891b19fa246448b89152552098c33f87d3047a57846de4e559e8a3aec5a48e2a929f253c6de867e9c4b2a9428d454789160c4c2a383109bc71c749674d9ba1264e8437995ae938f271c2014beb80ca428a52ec461261e38fa3beca5d0406044c0aa89e913ce344c5e48f7117fe33ac54e90eb06ce2e743be8253164e3bac2068017085e0acc44b95448efb044c6dd820314ba044c0aa89e917fe174c2d185d70a22145477589eb1952344c54e8f7106ce2e7476f8363160e37f44f38dd5192a139c1c78c051d421df4821850128c229da3bec4410efa01ec9a486d91dfe07ca593c253180a175a52ec20307b6395c33594e3119a589252ac2b71e6514a624884418e1e25ecad7950487432b9c3e281b500760bfc02783a10a5211045a08bc91ee22ffc64a8ec129124c441b191fb12fe262c42285d5068233245558a548a530e8409a83d115ce1f140da82ff009e193483286a90ed6540431e8ccf0aa6155488182f2888354b43e243a195ce1f1417f803b009e06d4b478a1b074229745308f7114be3f8c5108ad3196a2d045c39311164e4194237882f1d663d8c461806728ad0e8657387c5036a0bfc027803b088214a467d83a10d5237143b78d308a532b9c3e282ff207a00ecb47844117c61f140da803b0f1a3a44237882f1afa247a220c1b505fe1f145738367054a43ac5f68b7d232a206450d88c316822f2464a8ec11d490bfe3e28ae7009e00ec65983d107d22fac5e585291b360bfc1d0c44114c2297c65a8b872b861ebc69883a08883224444684411bc62e1c5c48cdb196a4f843d78c679a622fb2220c891111a19d4ae18b0d160e336c9f08e5f16c2242c2208fef18cd378e448888d074234c43d78cf7160620945ff8e5f16f62d4c4c18d7911ce1a242eb4d7987ee35e2698c6e10daa2bfa1d0d19513064f843ee957c85ff00ec4638b4116962d247b88c95196a570c3d786cf0dc21b546e48aff1a622d8c5be89cb194200ec22889ef093635e453b82cd09de11041d082ff023604540398d4c9af30a844bf8d7906bd366e5f58bcb19660fa400e8ae68a5314a40998cb307d22f2c027864d1bc6021c2aa8e55168238945ff86cf1b35) (ReplayFast.packedGroup 6 0x3b641b385d70ba61f8428d8725248109b637582470c9a1b3c043c0871f41091e13681e50bba059e36786eb03ca177c123816704da2b9a0b3c6eb0d9e177c32585d50b3e059c45445d58dda1b3c37581a103ca177c37082470aaa19945cc86a90c96143c4b883e729a62a645e48f7117fe325412783670baa260c15287251366239a123c6a90c9616742ca8e7f21c21f9c3e98247109e18e2354caa10c9652ec2ce8e7f0c96307c42e88a51faa350c31c45df8de207940d086eb0dda1b3c4b585df0a1e1774326862708d21aa2313c09f0b3d177e0f2896b0de21774378896b0c4e07940d086eb0dc21b5437686cf0c9a027c2ef8bfd08be2ec45a08b4b169232546838cb5164a25fc79587ab0e3e4b3a5d8c8c711122c943ac8b8b170e341c5688f2b0b9a16848e8462783ca068437684690c4e2c942eec5dd02b125ae37881e503421bac367864b17621654685846912d62b5468a496b9542192c69d8d0702b213fc8bb897112d60f5268ac6eb0c961b3c2ca850f0bae0792685c64b0b3a1654287809f1cca05625d8c6f115cf1bac5508555001a154c32581a10d9e52ec57382470fa623542e08bb108d23b141f38c6791ae40b40ac4bb19f3614043b58a9d0c76344c080815722ed2b9e36786ed0fca31ec67684510faa1b3c37686eb2976068432586e1128a111c66b87e711aa167c1908f9b2c86124c64a8405130625fc473871f136734c45aa497191aa1f9c123496b89d63e12378c1e700be07940d086eb0d9e1bc42aa859b0a1e253e280890592d6175a378c1e700be068437586e10daa1b3c136864d0de22a842ce859f22ee00342a98173015e0f9c0338073137619dc38d8bb1048e1f4c9e8887f8ed63e6a378c6eb03ce017c0f281a10dc21b5437686cf0bbd1aa6592862783421b843768f9b29a62a6454e8c9519b61d642f8c3f70de1177e326859f0a1e2c942808a99153a2ffc64a8cdb0b9a260c4bf88cb118e1f5c3f98dd084db079c0f281a10dc21b54030806d04d917766898b070f563aec5a489e917fe232c2eb85d3118e1f6438e883f0b271fcc633426d8a022a6454e8a9f17fe344c65a81550f56174c12ec0b50e3a2f7a0f2c1a10dd61bb4027826d0906097411a81e503c6079cb08425d8dd609b42aa804f0c821b3c78381e500be164a0f2c1a11d0a05640f2825c8b2717c42cf42358aa615442aa864120ae0c3c2fa85210a3e148c3e9867f001a213411a85dd0c5e1cfa241c04f1c1a16e402f8e6108d23a12136c1a10dd61904367826d0b2a177c32085950a4245ec320859d00be013c31c81011d2227b42758d2284db1bac37686cf004b19042ca8025163e2c4c92985df1b6103c63208553116a03c431a41a18dda09b431381a10dd6092c32084830b2627bc367886710fe1484354487f8fa6245448246a98c82542c2ca41a18d521bb4136848d034201e4089815729ce3aec5a48e2b0d5117a62f4859a8d531bb42c991468c4f164c125887a8b27092c376826d091a068403c804313de11dca738b232906218c1318945200e306c1f78ec68ac31e5c9ed4503908e16a41b08cf50546389225bcaab15fe357c28d442193de259c1aacda7133d092e376826d091a539c21081a180860684125877529ce0d543d58b0719b62c0c64a8bc90dda1b8436a8cf3238e25fc3ac94ab02fe0932211c87718350d56376826d09060684125847704c627bc4b383a511120d54a7343a5934636f49be87a08497068437694e70dd62b9c1d0801c83431bb4136848d29ce1bac0d08ae7009e253c00e41a18dda09b402189ef08ee539c37581a1096e140c13184ab095a1ec4354876b2089068602186ed29ce3b1c1e888930342158467988c70f8e1db45a08d31179232545aa8253206a260a0d0c6eb0dda164ca73826d08ee27bc76383d107ba224c1d2848d0dc21b543678967096a38cc10a81a1229e22043ea87cd0fce0e142cd89a30a6e1dac12588c51032108a2c9c6ed29ce09b423b89ef1d8e0f441ee8893074a123437586e10daa1b3c41d8971096a38cc10a823d229e15844258bdb1346267c9be876b128a19fc77286970b3614dc12588c510322094211ce770ba65534304424b80861bb4136848d08a2539c37086d516822d2c5e48bff1942092c0f184228ac31bb413689ef0936539c67988c70eda2d046988c9516fa3a921d2c4af2406076600581251b25068632c823d0472453c2b040438dda09b423b8d6313de120c2468451008608bc1d2807903b2164c132817b0342001c6c9810102ae27ac6898ca9160e07a40d28d0b113d164e376826d091a0e9403c804313de08bca7381591a262c1c3d5876b113e0a6c02884211e0d07660ec86ed04da12341d294e708421d6a0ecc6ed04da12341d280790906010c4f7822f08ee358c22894e720a209a4135817b033a05644f58ca903d2069444f80ad0ed62c4c05f800d03b204f21d2c6ed04da120c021904d13de08bc23b8d630dd61b3c1d2905104d209ac0ce869f0cca059c0b58bab00b2165a1d2d4e70dda450c37582ff112609b4021904d07ba27bc1178477091a114437086d509de231c5a08b4b17fe32842c99057074a108a2c9c67d122e33843ce89a10cb20a6c4b8812502c21582277c9671e7a26cc3ce89a0874b539c44986ed04da123437586e10daa231c2c98a7b1b922abc31340438dda))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc0b381390daa1b846e48b3b165e3aa444d87c70be220e2123c6d50dc204e46e4808716962d2469d8cb50f5657cc96741e59676232c46387f3107a226c5f68ea90fae40b209cc167165e079430d85dd0dda1bac09c871f0e4625643d58b03160e2ffc66d85cd1196231c3ec87f31e2e20e209cc61b17ee1c6c0b381e50c36177409c82470dda1bac3d595c30ed61c742d48aa528c62cec46588c70fe61cdc44d8f170de22a022d4c1e50f561dac0b38b3b0bba04e41238e6f1682232c46387f30e6e226c78b87dc82cf07942ee86e10daa2bfc0b388c716822d245ff8cb50f561c742e941678dc21b5457f871b1556079430d81390bba091c04381670dda1bac0d088890b521eacae1876b0e3a1c7c39b862f0fba050c1e18e190c7e0d1ca5a47dd83ca186c2ee86ed0dd61ffc3ee8b4111961bc637887d912e11f765ff8c950b9a1f744bc47ff83ca177404386ed0dd61b845738bb1168201b45ff8b248e6f222441d888d028618fc2e380cf819e0a5c70189a48b532c0c5868b0717fe325469d8d0719b6232c3ff87370b52174a3ffc7d90fae56d42e647378fe62a0c5968b351072226c03c84fd072e055a312cb03160e325466d89790fae232a310cbb90c61186e0b386cf0dda068409c86310fa21f3445a891519fa33b49ee844311de124c2018927097e259c4c693628b8321dc2b545bd923211ec8be4315a2f6459a09cc1670dd6154c31885f102721864375858b0c36059c18a83c31bf20df61ff82b71f190c562ee86ed0dd60c5454c8a9d192a336c8b18736862b06841be84fd0342021c2ee86d50dc2079c5cc88c708aa117c2718a771bbe38fc18a8afe86fb14040d043158bba1bac04386ed111a22441cb838f0f9629d438f871d0e420c540ab8b9913d21bc48e44315810e1774030806d1a9a1ffc4ea87d922d504e62ee81670d9e1bac0f28315109a0f0c09c805f0b3e143c1be957f111a1ffa1bec1670dd6154c318413986fa059c18a884d07861bac37685530aa2068404385dd13662ec43e387d50fa62e6446588c70fb2222461989e913ce344c5ff8d77153a2c1c63085bd02721dac3cf8d9109d6589a09cc247010e079437086d50c7604e433f871b0b82051496787aa8b831c6c0578ae30b9904e637581a10d9e17042cf8e611e5604e22e0c2470dd61a5c293869f001a031c13345bd8aa2189431085bd0b824f44604867e98c3222442790109867055ca388101202253ec3cf85c127a2302673082b90a4e06740194bb195ce2e667678b4a964b146c2eb4ae7a2c6232c46388912b0526ce04385dd0dd6079437086d502b250044f48ebb17922ffc5a489b286fb059c1be83149367175c2e988c70fb212dc8ca484d8dd6059c2a9884c92e3173455e8978862b0c5436786eb0aa606842ee86ed12e222244638b411696325468389830a02235c4f1497182ce18c218ac6eb0aa61b3c18a859f12e226cc730805f0342021c2ee816715ce1dac3d58de7161a2c1c6838cdb118e13f41cb81c895cf1bac2a986cf062a167c4b889b30132398402f85510342021c376863b27a216fc3e9867f11e23a14376964093c7114463d49b38dd6398402f80870bba059c37681010276055c4f48ebb192a2d248b187370c6125c60b3884d8c6217c62ee81a10dda1b84a698a99153a2a7c64a8cdb196a1d642f887aa862b0c54317c1a1257e021a18ac6eb0b121b3c60486eb0b12154c12387e70fa62134428831525da0cb4b02862f13450c5637585530fce1f4c428883b02ce18c4287824703ca1bb436782b9001a14d434e8c7b062a25c409d8ec892e31ffc2ee496ba95e16722eec6eb02ce3f12123c1670dd63f14375855502ce1b3c37681e5048e02342cd850f0d521774abe91628bbb1b3c37586ed048e1554046859b0a1e059c0f287ff0bb922965e292a88bbb143c00385d715aa341c2ee47ff8dda1bac0f285d717fe2b445c38b410e6f260c378c8c7119622443eb95828bbb14b425f9197255114b629686970bb91aa61e1814105c60cac2efce691789177643b85348a5b30cc43b88ed0a69091e123808704db01e41dd424783ca1bac0d08087006a091c9f0807908d21b8436a826d15322a6c54e8bff1fc6344c29685dd02ae52846a68005137637244f187cb0ede458c091452da7c200040ac89eb1fc6177429685ad0ba5177640c83110ffe2322296ce5f15023724552871d2b0d09b6a6981a0848f437c0d040878d9e1bac326808702ce1bac7e286cf0dd6059c1238cc70c9a14b457d8e01034211a42758d911a3e2a743b78cdb04d914b637581a102ce1b3c376824708d21934630914f22ee17742ef852d0c7a18ec9e885510aa6033c2df867f0fa623c43ea86a90de213ac6c88d1f153a1dbc66d8ee68de3068423485df052d1aa670181d5088a2542296c1a10d9e1bb43758167048e11a42ee85df18c245dc8a7864d0d5213ac29646a9911206842348e348a5b0a7414d917b1c06033c11d831f0e6e19fc222852c8bbf1dac68f84eb0f3d17763758c6122ee453c0d081670d9e091c1e3834529a62a7466d8df71c3109b646588251dcd091e663864d07b2027c5fe859d02e6154ca6e917682cf1b3c37581a103ca1b8436a85df02ce091c326826d0cca3dcc09985d515322c0c5a094d30f56231c313876b111200ac6a1863a8bab2f247b88bff049e) (ReplayFast.packedGroup 6 0x118c22f857708c202ac203836714be2e1ca3045778aee301c4f4457788c61174230840b0aee231c5a08c07992a51825d8c089037e08425ccd23b165b04f45d8457793062d143f98983170e2b442eb85d30fb220fc5418b2d107215dc0ac4b3b88c61174230845f080e102c59d898317162e1c5c48d3b14c62b4466d8cb51732232c3d7815502b2175c2e980b50af200dc5fbc01513b12ec609b929c97330d9c0554b3b88c6118422f840708162c949344b2f828622b46fc4b25a8820d9a231c40708160fdc228803b08c6142c43883cb07c60d9c5308a5f1d762b4c5c3803b0ba62604421872312c23aa45bd49d584a628845c4946090270d9c672815490134fb484a46ed88c2377a375c53d0afd1b8648a86e10f121e0cb1b93d70cfd1b8648a899d12ca26146128cec8dab1c3c6d4461d97922ffc12785cf0e4a08aa296c45309fd10663258aa1262d0df67638e5d04c509b608081550269079603a949283c73754a9c4087883206841be81e5010e1bac37686cf03c609b429645bb82264024708452daa3e14b468842ed91de30dc60d899f1b7a259c176452d8222044c2b08c1b134909b637086d504da19dc20c81a106fa021c03680611376343c89a43e5a94613fa0f1c6ed0dc21b54136867703ca10640d0837d010e14b43b58e851232245c36781e300f201b403088a51376259c08383e5133606ca296c6e10daa09b433b837d010e1eac5868d3b0b520eec0369135137509b61be80870eda09b4043876d0dda079420c81a10d9e22944b3852d122e547c68f8917189659ca296c1e50d9e1bb437588a512ce100438d81a10dc21b5433f8e1b11da14b44ea441983ca068437586e10daa1bb4367845125524f9467e849b122e1ffc33f871b0ced0df60f286ed0b76245460f86ed0b76246448b8809034210640f280870dc21b54449837d11de23b4201867f09361c6c33b87ff0abd16ee36786ed03ca1baca8f88090342106404386e10daa4f6467e84510b7619fc38d8a7b155e2cbc4498b251342158430e84eb1b22204cb048a970b3a1fdc675809f23c61532597ccef133d2c9629b84510c3a26744258c068c3b224c3b585610242364470486108b77079437686cf0dd6547c404861d0b76155c78d461d8dd61b3c0d0808708321bb40f28cfd08a2202462588132a3e167404f84f50c3a5772409c8bf112638d230ec6eb0aae1bb40f284190d9e33b44778cfd2a3e229420184431026187467748098dda079437586cf12ca259c4b192a910124f64a8f8ced0cfe1f4c47785570806110c22295771025202636786ed03ca259c3758963114a259420c8087122a245c3e9867f0a4a187445f907688331bb40f286eb0d9e20244b2896712c64aa44ca82ed19da245448b89190fa619fc20185250831265660d89952a3d202637681e50d9e202460d88eb2a3e245c48c837c90131bb40f2899f26fa24641be88ef11da19fc2eac98f1b790df61be81a10dda079437586e10daa218c296c1b30baa590a1bec6ed03ca0684367852d078e0df44048ae312ca258c6d3951f19da306c1764ae390ee306c571952908052b8e47789b39b4e33b24b8c99f258e0ee448a891905e5202620084f506864d3c67e8c1b1ff10df629683c70dda079404386eb0d9e027c1be88a5097e259c1a18877183638641d281308a5b1bb437581e519261b3c4b8861d013e229425f8967136614b4404859a93ab369c9ec49b387b2001c15c832725da112c405899e9013079436786ed1926187445289670c622454404899e8c3b021c30e81a092e3079443d42c98cb2027c1e6862718d205cc290918505c60b220f3c8bf07aa442a0f2c97103ca080c04381a10dd61b8436a86cf1366079c2808e85153201b40308bff09b6174a0f3c6cf03ce319c76249b3813e22fc1f38f9892e3021c37681a10dc211a44b88f9b0a021db454c8d311ee232545aa94a7130525c60f286eb26621b3c37681a103ca106c234808700f23b4a20dc8ab10c221b4a56891519da33f427a841b11fe267c33d8974924f0b8c046832a81ff52b407f8bb91aa9213644588c68fff117c22a8dde8fbb54bc6fc47378b2655b46ef462f9ae2346a0f2c1a1010e1b8437681e50eea1eac5818b0d160e32546838cdb0a02117c3ac459388aa49fa0f2c1e5010e164c44988c70342021c37086d516962d246838cb50a0213f496a845f08aa128453c459383ca068404386e10dda18bc54c8a9d153e325466d8cb50eb2260c22488cb118e4b5447185928de30ae48cd462f8a0213f422f845509423902312d5f717b20aecaa08bc483bb09340ee8284848f331c54a82e306da0eda0f2c1a1010e1bac37086d5048e079431292d50f5619dc3ba85cd0c5e25fc5c58b8714c6341c66d850109fa232c22f84550fb6377c24e835e8c5f1b3c31786f103ce055c4bf86072aa51bc6a3188cb0fae334a317c62f08d2509c9f0462f8cb2027c9ac86228c3716a40ac815500da041c5f145f18cb20f1c7fd45dd8f96223c46341e5810e1b8436a8bf725aa07946e44247810e1b8436a8bf725aa37240f2824712fd16a60308df0848f2e1c5c48ad119b632d446388cb0f561f6478141e592fe2e1c66d8167918e04e6447888b1cbd021e37086d5010e177430d81670272372412381e50b52173663989e88b531bb437580870bba186c12388c71196)) (q (ReplayFast.packedGroup 6 0x1b642d586708a9f224ca9f4091812200ec44488931d4a00742108079021e053c4f58fe31952279c6bb89e917922244446846f105e26e4778831106260e4c1678ec10ef6481c1554091807622244498ea5003a108403c810f029e27ac6fe8fe319521e342a787530c861ee40488ddd1781024636788930c8601e43c6888d111220c42c185810a6e18d486685b90b6a0514612803508de400c048454f9d4a2224449801d08421e3401d888d11e61f7c418854f122a246448b8263189e24f433f88ed1f5a259c31883ef275d24f64b293828fbf007444988f30f1a1f7c38589171d211f7e752801d1112224c21088f3120200ec03c810f029e27ac5b48fe3195211bc4178ef1062627c43678bc123e607cc49e871b03021f7cab949f1912619243c688891d221544ad989f1219923ce449878d111226922a7c079021e053c4f58dfd19521bbc2378ef12756033448f854e88431e3402786510f821efc2108c4f1e5a1af44b1899c88431a3c027803b07421d9c33e872f0e5a1c644ce863b0c6a245481b401d9d4a00ec44981a11a2e00746e683a0803b224c68b888911e6007426583dd0842141275ec8930f26259467f4d1780760684752949d1a262c1c03c810f111a345c756876f0ee62bfc78b94009d4b00ec74ec8930f3e222467f89a50e6a380c00595db027e1ce4999829a8e6b34e439a84b3276d010e9f088c7232a224c01d80791d4a010c75e879f1bae3b140808e9d053a003c0d2800d0396358c77381f11412344c7324ee788a2141a762c03b00862aea75ec03b00f2043c01d80431a313a964498c6b17953a768ca888d04ae0414085854093c7341ca9389e29ccb05540ac8105021657fa4f1cd3b1a0e05540ac928d254e0414085939a8d6711ac2288e6508d6459c4f188ed0d6619fa4f1c46b13c53a4662793709ccb25944b393428ffb1bf49308f3d0f2625943fe8ee49c9b2f247b8824906ce05f41594e3584c624644d04e3382fe117c75e81ec9c4b1de43074c6d97923dc464a8253049e0d9c4bf89830e4e1a349ba8c6d1e0938265ce9221254d37de8da8c4f212936f633e870f0f0a505a6d4c39b0c020e626afc39b073234c644b811f1c15339653b850913ee169ca2540b7894602dc2844be180020a8c5f085088aef27540ac8f4500be15dc03e846908d61c44a5e457799ca05540828159203e3d144ea84510aee01ec9878a130f5e2c0c5868bc91a0e34c46a1c15902aa04145f592369a631e7c7038a0b12f6253433f892d0e36093c92784fc9a5f52ec7c5457799ca05540828159006e1ebc5818b0d17fe341c697845508be15da697c2032bc62762672c9d502b23d14367805f08a252f404386cf203e3d143748e0718f6494c50549d58406118c2c78d8719ca05540ac803713aa1ebc6978b251306004c1818b8713b22b442ba85d69a5f1b3c22888d7126631ea672c9e91a263dc464a8a9d160e2e744c1897f09fa1ebc3d586850e3e10b43538a7893ab2c0c5868f711a0e53641b140db81b642d42c7c08708c611543d78b0d1a76341c2bbd2a71d5238fa06dc03b01b615dc01d80db08d6115c231858f0f5e2c3469d8d07254e38fc4ea81548b1f00ec23583db08a21b3c374858f065a0cac15c82bb295a20442cd85350d3e084a06dc03b08c611446728b0d0f5e1eac367876b0d4e342c2298d2f09c613ac6ef8c9f13d22f2406d8253049e1a1c68ac7210ced036e8ce80db1a3634541178f611a7209ac13281bf031e064c698800c9a2b467420181911a2934be228803b19ca2c343d786cf1a161eac3538b8b08c634bc24d92a715322a745e48d132942350c6af877528e201f47e24d5f8d4e1b3c315805f02ae044c9458afd1bf61dfa6a1c03b04a63b541278dbb0d0e00dc8384d2f807611446728b0d0f5e1b3c685845308c634bc64f4d318cfe0d243978e3280430084691cb132ca53456132826f04620b943b040db9b6a036cb298e4c9a170f6c52a8c7519fa0c94044844a99cb00ec2318d3b1a0e4a9c64f84e709f9327e71f8765151131d61ed8a5506591e5693087090f2a50fa5eac15502b204145f549d587b611440808113020a4a2c3cf8cd7001e4c3c050864b29ee4f4419685532ad515de7958a99153e325465a87af1266260a231c40b08c611042bb8c751e5515de205840708c62c94230845f24d22f54228846308be117420584070aee27545928cd3193e19bc09d4bd588a2118c22f845d0816101c2bb8b2508822f5464f8c8499a70f0c58a9284993f102c2038463164a11742029461170e327c6fc4c858786395a5eac3c3162a32145ea8e48990b0f0c19682b9001a2f5609d877517a9275623184410aee1174230845f080e02aca308b8b170e2e245318d0719b632d479583cd13aa1eac59dc7750ca622a24eacf2b118e1eac1af84fd11121dd419792e91c3115de220846308ba118422f84510e1e15dc4ea8c6f015633f448b8f731676562a639c8bd2cd52756231846108be1104204845118662754387878d18cf1ef4630d3472b5d275620489d498670b041298c09914e363259dd5af190915de220846308ba118422f840708a22bb42bb95a50222204c934457788c61104203840904a6287c6898a5f06ce114422f845d15da36343da444188c6118422f84070812114459d8577088249a4603d5e704a52bb66378aec8aef) (ReplayFast.packedGroup 6 0x21d43e9833b09e22d0c70844f1863e0c74022855d009e1d4c32e87bf09e200ec3e186b90e3221ec5ed88750fa60cec377807f040620c40538d030242224caab8d010fe21a042378ca91fc637f45b491fd06264664152851d154a2aa45ac8b5312263d2a19dc03b07a2306c285835b1d8e105424c431d89e200ec18f846f0dde01fc10188310bde247ca4e8d0313ce27ac6758ca91fc637f40f9831323460c7420690030d1614745528aab129635448ca833a8bdf13c4101803b063e11bc377807f106217bc088815713d632a47f18dfd218a07cc189831123463bb4a5b831d20061a2c93545ef8bde01143b445ef89e2080c01d831f08de1bbc03f88310b5f0b6445d85af127e240464889a48b5f2dc45b785ef14c913c60228203039e13c4027889300760c7c23786ef00fe20c47bc915116962d0c6508dfd16d246644a09003003616ba278c0450406073c27889b710f60fbc2858ec704c61334222873518c916be207868923f113c60228203039e00ec18f86ef1b863a942668ec707de21ea18fc04504060c7c2d7804f0fda386c897803b112620c40d084f08b5f080c18f80450b5e2db61f7837c947714ec72f45af808a21ea18fc045063e013c1e885af0406073ca418f771836123c9d789af92ce0e92247c48f04c50c7e022831f0b5f520c60d8863067b30fc62b431f808a080c0e7803b00fe068416c89b8808b00ec03f82031062011418f86ef08de26bc02788cb11262d045a58b431ef232846fe8b690bd64bfc8cc934924be250400d9171248a48cc4ac85af154a212419e8d50935f0c7c4bb803a887b02447d9431f8aba4fec2ae8203008a00ec03f88310b7654fa022c55d007601fc1018831008a1bbc23789af009e0c7ca968b4b168632846fe8b69237a0c448cc87f9296e42e449f931b087a147218fc3d1009e197401d80eb02f205d40549155063e17d44338baf0cfa19ec399871915e926be01d804512ef57bc10140458aba4fec2ae8045040620c44658b4b1a765524a9f404580761fb423786ef040601fc41889772a5a2d2c5a18ca11bfa2da418891bd0b06160485c893f26361fe428e8045087b10f45528a3b05bd25de01d87ed08de1bbc101855d00fe20c44bb89af14122db40f8893f034a24044db8c838e6a26824bbc3c521511fb601d855d040601fc418940119051d063aa95048bdf34ec76b94ca8bd70b3481c45e3845e0a54734455d807606846e68202884b10943f688fe863f0c7c4bb8d330f461d543a987890bde178c2f5874104061a9498f8e9b174a15742808eb108a2463410886c90b2e3e8e41694332ac115763528a99153a2f247b88c951a265224760824f04a6260c10b929b1f460044a07814f1b061574adb4e9b88da140454c8a9d1792344cafa8fa09a670c7c4bb85e30bd61e8c5e68d33281e22dc6a54977863e17ac1018955263e1d367588595935e2a7218fc5eb0f461d4c3aa831f07a2255401d931f1dc23b1c4bb8b8e863f17ac3a687550f463a6c10187a30f1200ec2f785eb063e363475d8b49118e22244d286c70d7a245caf78594863f00ec2f785e30bd61e8c101831f1d762d2446588c711123e3431a882d10621aec363848d19f90c7e787826d063d3a6e8488e9b0d7e1f0274dcd391d360a72699c7530f461d0469987549dfb2f247b88c95049e0d8c4bf8727016d34ce10186a51dfa34cc7d7850108da4c7a7d7ca99153a2f2464a8d13049e094c4bf91350b52056478787272b3934ce5d281c31cb611442808a991a663d8277ed2bf174a070c72d84510a023a1454c8a9d00be018c0378bc91ee232546898cdb1dfa4c2c22491350a82231a7d6d14f0a4622f40b94fab88da50aa7d1c36312fe260c422868d2aaa0d0222cd03513010b4e22c82d306213e8612782531d8247da187c641116a0c3a7c6c6410f461bcc82e45898c82025c72389250b7216242fa4f858f3230a22b3c915122e159a7c0c8bb07863e040e48e489f0322ec6fc82b707fe0f0c7c44f759e1a267a7a6ccd713463c6e4b38f119cda4aa2781c50104a610247db4efb8e42142263cc49f04992fe627e84e71e564a9c2808f111df6102c2048c7904062c0c5a087af0f561b743688bf915fe3c0c4654bf98e3e1c844be8bf904993bee1018501254e3cac27e84e71e2229dc71f8a891df62d2c5a48d3b196a410c732804e9e23114410189b70e1e320c58787bd0226224ca79952b080a2a22781c2030a024a9c27e84e714ee102c7818823232a325e64b88c69e071b3c28092a709fa139c53b845d08be101422880a1200a080c7818e2b0c813c0e5a58c971a0e13f428092a709ce102c53b4ee78a022a7c65a87af0f562a746898a991792093c353827b0e42127c0aa80b12c893b161fc850115322f241278a9d1a263b1405881549d8b2a7c65a87ab0e421ebc3538a99192a08ac508929714f935169de81ea9a2f00ec0d08d1893e305fc20381f293734ee4a4189d6927b41543458d448fbf0b3c03383108a9f258c4d140919126222401d8ea5003a1e342108079021e053c4f48bff0122153c2e985d70b42143c3ef86490e1618ec31a85551fee05123efcea51112224c00e8421007601e4087814f13d22f244f58ca91bfa02442a7948917fe175c2e989e7112222344188eeb0a2a1f2c8ca87df0ada23ce8f990c51bbd1f7e7c185811376))) (q (q (ReplayFast.packedGroup 6 0x1c8c4bf4261804200ec03d8045040609840e784cd0a0e123423f882d155a3ec2130c021007606840228203133200ec0d0848d0a0e33dc25c84c520d241bc89f87150d2623fc99587cf12ea2682077c919186900860108261083e2aa4101402184c2008402280ef03eb012461e40ef8042107c1308755008a34cc4db804901de12147fa8969095634e402881f725f103be10180491a360fc44db875501de51a426c89691ec234e42568b8302923c1c06581f51c2501264db8479038234e41bb80492c3107d60fa873f2b1509861308fbf083d09861018df5004201142488261089e30f2130c0450922080c20f802104c2044c449844f1a36231c5a08b4b192a34ec4e58d071f8210bc9ae95310a01113e0e09323288a49843dd8b6f009109860108045092209843cf94eb1c92508ca1f813f16263c1c227929c81df06440778f18883f0084101804509e2107c7d5875f09e21d54783813d136e486a3afc045004213c420f807b0eaa26dca82921b0d9e3094080932325d6055c0d2817b1a891bf61e1832a883f1bf420f473b936e594a37ec7551fea12aca0982671e0e06fc7e4441f8eaa107c783825f2681107e37e8e491c2604dc20f819317b51bf6b0c961304ce562c0c987850e7649ca278d0592a220084022849109e2098682b82611b2d13c627886fd01123924783822d207d1bf624886c1a8464cac53244f1892204f409b8f07253a0034227d261031e4b2a077c08925ca3922010c0210ebe03bc7f58203105a11b42808a9d19b6558a077c4f104060084077882d1c9e0b9e08988931ded03be10184f100420b9c07983f10ebe3cdc0df804510de124407782551706044c0ad8dba85cf01143af8f37037e3fdc135826f08f20b9c11881931f5e19fc35e844e89e3080c010875f008a13c47d5898c89e33cdc171813d011206fc02e8f1d1f9248ec118822f0d823fd4315867f0d2a30ea010c203004213c437e8aa980f63eac3b4d4772a7d1bf60108755008a3f0c79b8089037e11d42f0c9b7203234e2278c0210eaa080c02284f11f5626dca82921b184a04f4118957a89e31d5479b80891921008610184f11bea3efc101876909e2011401081131126231c5a08b4b192a272c683935d0a0210bca308a88804312443cf8aa920ae1bf46cb8021176208447838b9f0386415a278c2031bea4164022849109e2178478344f18922488c0c98191265613c4b388b988ed3011407987690eaa09bc0bd8fc300f62ebc377846d195614025d7c0f3175d3f0e135822d1c9240723b4c2030ed23efc6fa8fc2a07345844644fbf80f6021c7df8d1904060e5c81bc0871b893efe0438d088ed3080c81b8fab040620b469684510ed208b47df5037808a0f0c079952f2a6e37e491e8137001a503c15c8bb91db6316a321c6431f2940b638787bca03b09ac7fb84792c3132460df8c911f9211d480cc2551df1400e248870f17613fe67348ff49fef09ac137822f24613fd623c848508053fae70d88631fb34cac4c289929f9304f40564fc3808a12443b4822d0462392493095928ed303cc3b440ef892203ba7e0d135261d3efe0228cd29f6b223444887ca81df1d7c7d7886f01de07e49964faf8ebe2ec479b4d238326063c9298d229e670c3419dc38706bd0116022833b08d658b41014ea58cba26dc92e4e9b8b02250449f8539081e4752727c79f0ebe03bc14e9653037e3c1c1374435886a10e418891a5127d39164c1897f0e463aba6fdc74d0405373627588932c11370e3748775191d34ce3aa90ac992309bc5cf8193032204f45edd09124750cee5ed804f0676080c02293fb10621dd44658c8f16962d243688d07196a140427e852d2b8611742729246867b306c19e452d89d214b25edc203008a20c47d4833b19221c3c5ed8b4b1a7639140888b0e9923011419d8bdb16962d2469d8d07196a391462bc4fd05021eaa5edcc6b04050cee19d80451a56080a5d7c75504d62dc61188c252a0929ae53588c886770cec4c64b6f83264caa4c6ce1b10c64cac4c68985131e264a5acc5bb13712aa643780ef2c0521be13782691e0e08c411781bf24c2495a19dc203008a20c419d80ab11962d2c6838aa917f20114101804f112620c44658b4b13962d047b8886f066604641af839d05f23c9a437c203008a21bc07483ed1062232c5a58d07251a013c4498b431bfa272c6508b411ee24d540b781011b2a4d740c79351294a114472794b690df03a402282031062232c5a58d07251a0fb4027889313962d047b8805f017a01ac0b784f90202138ca52833310de0d7a554c33b27f6080c02288310676232c5a48cb51696341c5a08c95009e25fc821850109fa1284549845309e52996a1f923b0912508a43dc7ed0166183a3f6c0bb06c51d06387950486770cec38787ed0e8121d6321878e8fdb0cec38789b72a0a1e8c0e1873518991da67b0905704d51a2e0e1828d20ae099a2aec0f30aba1bf493085efa0ae08c499181f904cd0cee19d807d04063b3c5868b4b20863cca2aec55d1cda12f487994148abb15743ad90572656070c02482108abb03cc2ae932b0326099c14787ba8abb03cc27884bd1a3618ac0e0804889e3488c5cf813d2ca50cee101883119ee1b74368807d1d9e2c345c587ab1bf64b3a18fc23124c10c76244923a808b080c4188045063e0c740278bdb10f6) (ReplayFast.packedGroup 6 0x43c78e848d0a0e13148348cfd129a1c0482d4f1d905a545a752d53f147f28fc6e1c20305ba00ecaf782dd008a2eba6d2cd71136134b616e804510e12b16af7803a947f008416e803b00f651c46898b0703421eba4c3c02105ba00ec03d81a105b11d5633e867b0e3253a216ec2031b861d540278021008a261c32e82dd079a3eac88c42dd840634b46e1882d11962cfc6ea8b4b1a0e272c5a08f710eaa013c0108045024213ac4498da5151a13b494784f908c238fc51f8ac51d4a14ec29e82dc9a5b1d5478e80eb008a080c6e1882d004255746964f1d8eaa370c0278021130e080a781c3d908a211b46378c73000e0ae40c7967e9b871d549fd8dc3040600843aa804f0eea224c27581211a66013c0108775008a080c63784911455370e17687551b864fea752c0210c2218343bb87ed0b61394e10c89609b87080c3aa804f00421dd46e18fe7010e3464727c823102e3234586888b1a0e2bd26e1c755009e00843ba804508171eac5818b0d192a341c4c184fd0a02102c27484e5151135162758e369a67021c6464d2d8cba255268cc775010e1eb258cc25702a92c3e03d933a95531214944475584061d547d18020930f20b46e1475580424e1c3aa42ed9c36520c4318f771836175433f891726fa261c1764845810e498a3aac2030042211403d8b190eaa54fa422c755040621143878aa9161e27a46898ebb1ee22a745a484fd1a2f2d3c2804b0f9b1a0082554c755161d21161018021108a01ec5548b198222055c6898ebb153a2d2442688cb1046205c57ac7cb0e6f50dc39b4aa98eaa1e3445d8aa8908b01141e1849110f2334c0048c1b1632503a3aac20300421d5457a807b010e0b6467b8d17108a32344638b4b1a76341c0ab828109f90afe2438f09065a2ee415f87d29a2f205c4118b371b892bd610180210eaa011420388cb15ea3fa42bc926295eb080c3aa80450042101c46588171046231c59b884590822112437ce19199e0d3491a484586c629847b88ebb196a2a640ac815509fa15e414087ac880f2d045a58f711a0e140427e84e909ca2a242038366846f211411b4755a0b2008457a804510f20f0c8bd886f0ea9083e367820e95eb04443ba875500be379a3aac0450ea921be724813b068a503c5dc8ec88ed312447c0813b19a509668fd86768043080c022802104b20f8c3b4886f00420964022851d87c641e212cc02104b23a94101851d1f5609644c6462d922a202c4d2451d84060084027851d105a18b444990388c5b080c28e882d008a008463783cd0136461407482e3037e34b42288c7d17624094191451d84b200840228e1b10c6147499589430c26498228ecc6f092208440e187471c36218c4c78fd884b300840278045040609644168d170cba1da486d83cd11962d045a58b431ee2341c6fe8b69251e1474377846d15ba2fe427c8c1709c638fc6ef8a3516ca18b403a94b88c5b0acca2d451d9a2e080c12c8021136e0114637882d11962d2c68385010a3a114438d9613174a2bd228ec0450042345c10182590ed220b41e688cb168232544db91fb16862d2c683928f1a3237f40278893246e2aac57f85390b0218b400a8eb30a393466022802118de1da4101882d079a232c59f8dd51682325402788930d9e1b5c57a81c32c263fd44c1897f09360a747578e4502021c7c3074add80d22b7268bd51104b12fe646e84611785096601093fb0042013c10182591126231c5a48cb517f2324604387ae97f3080c12c8021009e224c4638b4b1a0e0114637849117f2508c99580e91c9650fc0e1828d1b2a415c824497787b2485c0b74259804201141e682590ed319747298def010a461212cc20304b2021c3b487af16062c345838c951a0e336c4bf84490a0213f48b2845508be128471f4769810e1a4e67b820284b3011401083cd0136124412c402184061a4c41688cb0042324401d4693840625dc010803b00f61a4c3b44cab86d60eda4bbc021007601144bb8bae99232d2c69d8f0e975f0f2c83c4ba39a76341c6a148ff905a2ab454e923722da2f52010c693136e008447f8b4116962f2469d815502022d66894829a91ff080c6f988ff0042080c349804517461d4c5d7807b16b23a140ac8ed5085a117c75d84e31c7e2d245edd16322c92d665ac8202975f12448168e0721212e8e1018aad153a4a9c27e850117f2139c22f87ff14ee2f5475d8b491196208c7da88c6955b344c66d8bd51196458c8db48ff840623fc5568e8502b22e0e76a89e91d763dc45a48b4f885a231c465836306ce210424e84072c792ab634989b72a6e2aa64d28915281d23fe349804500be01ec24896130f461d023aac4910dfb54d437e469384061a4c3aa886f807606844cc4755840621bc349803b00f6068401087551372044c68b475580f61ebc5d18d1916062c1c0be810b020a325466d8be308921d52437c6930042080c01d807b1646073a349d5110d251e160a188bb0f3e333c70c8bb91ae2100c4b384af27a6269a3afc8bb028637e2349c98d040637d43494755a36e232a349c02104c2080a321c087169d13c643c8c1b092254bc6fc813719a50986591806504c215e43d78b03160e2f2464a8cdb085f094c6658b4684c32c8c67b88cb16822d2c5e48d3b1a0e093c0aa80b11e0500861308755004200ec03d804504064534a3b8642883f)) (q (ReplayFast.packedGroup 6 0x166429188bc83a70f44010865928f2483416340a3808a052c01d81a124c626e410182350146052c01d81a116461ebc743805f16060f2c7aa8d6c8147052c01d81a10f5e0084022814b0076068410181d300f20b643208b0d160e34ec66d822502ae231c465810104ae222478b883b174219ec382851f163e028c2cf41d383a6052c1e5848d008a00ec0d082d900be3b0c51241d38296074c246803b03421eb445d83a90ed61c4a0e9c2030042052c1e5848d124e00ec0228b0719b6231c44483a91dc6358c0e989191ae508d6022814b00760684010823500f20b6416487ad11762c72164c14b007608d403c9020846b052c1e2804500760684246953505da289402f82d8829701140108235009e19640a58d19161a341ca698501079a255422889272309052e101855d046a013c02280210e220b240a5948310c63ddc205414b8eea1eac6798b071116336c0a542c980420274388865924260b222aec021046a196407583c7241d08d611a855d0cbb021c32ad2bd0f5d16260f085008abb08d40228845046a021c022855d29a611a403c8a9b153a2a7c6548d131635157611a8021117615743b58b6b0aa2415c24191e68abb080c0228235010e00843d68c8d191e2c343f98d070e6e2cc459e88390f8e226a176c0210c8221e48bd940f0dfa154c4f68e60846b08d4176440b98363c6c4d1937d0baa1e8211ac045046a1dd4101840b0de21eaa205c045046a1dd420543698a5a13f4a93927a846b080c02280210c820da411a88bb13722c8c343805f1c1a157463b876b0ee618ec9bd89e904d9157601086410e2212447dd8211200a15442aa8a86846b22ec0108235095f463c783423580421c442578551046a415c2c48e0c895f0084320954712490da645d80210c821c44433940f2096154c4f640d9936e1ee2022c04500421954385909c808b011401d81a1040638c406c42dd86d23982022c0d91112080c01080450cb2306c29088c7273e2d240438cbc808b080c25780d911120114010865d05ba2634295855d118e2d2c68385012a4e13f4229849d1c8112bea9b80d981b212bc1e884f0895f080c06c81cf0076068425780448de32c345838d3b19b64b6c2ee40d981b2021c32e8cbf0262008432c94d3013e0f3491e918502e519760438203008a2634257ce2f06d7021c89a85a9044a2f8c67b87af16062c1c64a8cdb1306231c3eb8426844b01b40ac40d9844a0084388836b05ba1964098809d02e2461407280d9037e2eac1ff8ef9095e068c1e0805b16b90b7632e898d05ba349c54c8efd08a63b1232ec98d00421c44022865d0406008459186870d1627a46898ebb1792325454e8b4904a614042048b468d1744d40aa810d13b11a1e0088013180d197609882c886d700843888225008a080c1b5898d0a560fcc2ae832f258e386478381371c8e00340c7868b26c1157632e92db13d2344c75d8f71153a2d242ae465d8bba2d045a58c951a0e549c28084fd08a6378472045dda7c221342ee45f196062c345838f711a0e336c2aec35f0a020c14465452b8e22028424889c928464cac5cc436b8042196404e80e9026205c2112c225007606841e284f10f5e2c3469d90b3091a54d494a836b077113c601087b0844b0894080813d026e04c400684f10a5601e40ab8cad29a514ae01083c3281e398437844f189e21572112c22509e2021c3d78b0d1a0e534c3ee44f1931a080c02284f105ba2a6454e8a9f1792325466d8cb508923d9c9f092d50f5e1eac72f87711b921476343825285bb263402284fd0a02549c2168e41093e1284a2687af00424b543d5877115e21a1c342955b04a50896010855d0be24afc3ee40c9a6c2063c0e08d20808b00840a180450e1623dc064856b0a423e3443a40c980421c2c32087810c7618f42db8e0d0b7215442a985550a561e8c33f87d3001a23c46644045804219040278203008a00ec0e78bcd0b6a38342dc8b9100be39845918ea2808b00843208bcd1c1a16e42418e468043080c022802105ba00ec06482250a3a19743a983e31ca11d4e416807b2a3a51c232ec2dd00761474101882d0cb91476064851d0ea60b740228e1b1eee55d462691ad0cfe246413193828a3b080c11282dd007600840d0851d105a2f5c101851d105a0b7401d865d80420894027807b2a1d1476064886305ba011424689b9130e0f8c539422585ba01141e58e51019334b416e803b004201141018a3f009e0f8c11281210192224c28e882d0dde231c5a08b4b167e2d0c7b88c951dae28b44e58dd51bfa2da481e91fb09da2fbc56e83a71d8e114423f91fd127e25042568d4d120223744d08e3f1b921dac10d9532844b0b740228a3f07c6089432e8955230a0214143c12d02ed089616e803b0a3a1bbc101882d147e013c01080451a322c0c5838bc9192a336c70e88c115ba222411282871db24c44759854997c6109a143c2dd008a03a42a48954844b223c445882d00761bbc68c8b071c3a2b745828b69161a28b476b877508a211fc790931b1282305c24d88dd027238fc21c81a9120e0a1c0f681f1002208922a4c3e30a9235c466781630655147616e80450a3a28fe69682dd00760084101807b1b86043ca3889e913ce3aec5e48f711baa2d2478e8ea51c22224c411881717de28fc8ff8dbe947f28fc16e80450406370c010803b00f6) (ReplayFast.packedGroup 6 0x93c0aa8159002202c401b85408197080c01280cb01d6037c41793ad004a037c01d846b040620bca14802501be080c06580eb105e03c40cb86071ab1065e06f83790f55037e06580eb01e243d410180cb01d603c472a80df00420234171813d07864a441db40cb8196065c382803a8197080c01280cb11120f140f182ec878b20bc0fbc46b2851078e0f18197aa6e032e07881f70eea080c01280cb0076068464c8196869343142ad41978196065c1ee80210cb2027c0bc40cb81e207dc3ba81970196080c0128349010e11b465d84eb19320f1c0108659013e188c0938fad0b310d260fb80f1040600941a4882f08d637340cb85b48693065c0108659013a575a0fbc1970bb207dc0cb80f1040600941a4882f078a224c7fe43c5832e008432c83c7026205cc70c8345229d0d26010865921b507de01081970cb2032c04e8837272d065e0788203004a065c41781f71126044c70890d3169601e41e241f78406065c012882f0692558403c802508de080c4178d3b1942341c0ab831102020b2c0fb8cce832f065c366870581e2080c37fc893206d1bf62368f268de3224c69946cd87860084a078bb9077219141b78fd2832f065c0f1c20301e2224c5af86fd01e1065e01080a10786503c094cbb906563ee423c89c6819703c41018025004214dc0cb85a10196078c32c81290eea1b346cf8b071c0a1824305889302020f1c0b98233229d1b360788025040620bc01d846b1b9a16d60108659132d04a60f180250406032c41781970b4214dc07881290b6a224c4648b4b1a0e534c2ecc3dd09e116d60f183c709e104a60108659004a080c41780f1013a49340b88893020204a4464458b9126044c37840cb832e00840f18659013e0f6431180550196003415c91a9281d078e0cb85a10a6e03c40f18867281e203440891e118a1078e10180f11126044c0f1860c8b0b1184280455b9de2244a0cbc0250406065c2abd52d169232d46488348878b341c758803a86f300944e68202869300946fd803a840b415c3ad8c0283ef534c1e24197804a00840cb8867281e155c408855b03ee39840068c1106f2148c15c80330bea196c10241f7a81e204407882030692021c0fb4349804203c410180a106f211441a48ff4832f03c410180210b16065c043940f101a20442ad8585001a0ae419383c311263c046464585810e03c410181f79b8e0d142404197804216142c5865901e2080c01d940f1022156c1bc84511fea0d2400682b900660c9c0cb81f707864e1c995814905390d2601d834909021316449855e89030f0c1dc42d988f2346a078d519004a080c078882f009e008426285b505b21b345bb80790dfe1e7c24085d88dff03c401280210d9a013c3678203105e2c7464746cd898a0b642dc85b50b6e009410180f1105e013c01086410d9a165c02f8e47010e545c64781011bd11b3601086410a3e148c290867f001a1f4c3cc89210c7a014436644c5804a080c078882f00424bbca8642d98042542a078c0210c8203c406f808d0aaa17240a08b7522f505060108555011a013c320802516d618e43b5879f0f261e640a0901f0cfe344c9e58b5c81e3546401080f105b216e4262804485b30084320950d0f261e6464082d88b9300843208f8685d71afc00687d305d60172078c021281e154c32080f3205e03c2262ce612a16130e0108641004a2dac34887990e2d0f5e3c9879920ae0b662e4867e81e7008432085b70b7239846084045804219049a6402580421e1c079804f008a00941018893007606846e240f3804a080c02282d901e62db40128863091a263c28342d9804a011407982030076068416c87af1b8a2c0c4488bc91ee232546dc42d9804a01140108203209a0fbc246850720de1314382906c81e70114012803b034203cc0878abb10e103ce10180250076068402280f30f5e2c1c66d82d9003a231a16cc025091a0f5c261940e81e7009410180450076132428380f310e211dc03c80430dfe2d2c0809274804b009416c93fa8c272e444a1861285b30b640438203008a00946e3804e85b3080c0228025009e224c6a280250156008432c804505b2080a012c203008a395401246fd9a763d1237cc50d09f91bc67088129825218322aed0f10805120e68d8ff6889f11f422742c9810e36ca012c045270e00843208025263d0b1e0438f9e804b26e41638025040601144f18e09161a2d2c5c58af2858f1e7c010940f0aa622d4813950c804b0084320804504060b1c012848320ae15741f8865d059115763cf848f281d120e3cf848f00420b1c1018641008a503c1f882c9010e38c40108641058e1e7c247940f059201142418f7d202a2c4c2918e612bbe2e32241c0210905123e0108553116a2daa205c09f1891009601086f90aa20092176c0210cb2027caeb42d9a2020fb4010809f0cb21c442488c69176246149cb42c98042011438880a1092248ac634832b1fae39ea163c021011a2c4211ac08723d5052e48a8656808b01140108786814729441a040458296028c1e88045091e520c4318505275e306c4a29006808b080c022814b0076028c0278d19160e336c5868ed7160632545e481d30eea06849888ed91306235c11a93e10bba33cc09c89bb16a6069c033903503d508d60a580a307a2008432c804f091a027c493832b199a46145dc856902e2)))) (q (q (q (ReplayFast.packedGroup 6 0x3714426888f02724dfc1448b7b07f223eca9940b1804a013c3ba938f03a5026601383cd00420802013c027011a0264043861481330234013803b1b660234013803b004a1b7c36982031e562a7454f8cdb196a5732013c08d004e02643ba8352813302340128027010e026405895eb08da14049c78a99153a1dcc3b78bc91a2647fcaf98dc88163080c0128dc519ee4dfc40a8821107a2cda04cc8bb004202642dc80f31cc2130c2c382410aaa3c1a04cc8bb004202c404c81411e0d009e04680270eea1eac046811117e9032e5868b071a0e336c022d27d2ad2059a013c03b0196009406e80df008a02fc13680f51a26009c54e8b070a023dec73e4045917601140108641014218ec3c987992715037e02288bb0282008432080a1011a080c01280df0c762dac136855101e2464a06fc0210c821e4c3cc8b770cfe4c9c28f869b0be903760228021117602c425780988163479c5b5855120ad0266010864107ad02360588025011a0374236804f0406131404c40dd87c613c204cc379011b02c404680dd01620264043879f091e179c101802501be04040aa8b292b21037e0108641040638c47be408d811a080c05880250396026401086410bce2f3204cc0b101d2026406ec3531e8a1dc43b68d130a462c1c756409981d202c401280210c8203743cf80df032e4aac8bd805f0a4202642cf40dd80420372074c08d040602c401280e903970d4c3b8876d0396073c2368e850a0201b40308a99153a2f2468991ff226a2f7a0e5c02504062ca41b5415d8cfa090c9b740dd8b7203cc730809980421904058802503c60574400865a811b080c06580b1004a008404c8f07006a037404683531126044c7a282e70ee21db44f38ebb102a20846758b4922c62fb47168a83158e0bac51e85b120260894738408d804202343208555027e152206ec02101323c1c04680dd01620094171813d0ab60d4c3b5830f053a01640e585590ad61c5c2f686908ad700842f48c108ab31f4445889290782216c4d3430f811a1564187455b827a008404686410aaa15262e494f51b61148e10180251b92572c7798ea886a7080c04380251b3e323c6468b0d102a20844458d3b0c362fb2112d513073902661128098861f0b8c09e8ab8844b02c41018087004a33dc3d78821161a2c1c69d8cdb044a44d42d48549118d0bae0898203112600942c5860d102a20845708dd51a762cfc11291350b52458c705425f8462259439f41a385c62ee42b44099804219040d1825f013239842c88b130b724abc75c425f8162078c120c0210c82200482b815c83c7008432080b1004a147c29185210b0e494c38b8b1317d218dc175415d804219042fa85b70b7205720d1c0e90042190406580f3034602647308b13255e415c75c830f1671068e010864110d631a42cf859d001a2c4c28f8551045a494c82b83530cfd03a6058802101d216dc2dc80f3034639840ae41a38042147c290858724a615ac5b5415d8042190401288010b321c5c2a985550d2a1f4c00687e9006503a60108641179902c601081e30cb2440407480b101ca46140ae81bf03462ddc3cb829c834706fc01080a117623be42429389034502c6058820303c6013c44980210cb202849cb81710a46040412f855b100209022adc0210a46080c02788930cb217d42d088c7167e4b842cc425f8042148c32c8fcf004903a601081e30cb2028407493970ab631a20f1c0b10bb2011406585b504be462410180b100760fc401080a103c61b3c718879f091e00843208f7d16260dee01492ec83c71e7c24780210c82080c058803b01960fc4050837b115e078a1bdc045004219040508f7d18d22c4a12fc02101423c1c0df932916ee3be412a825f06f517662ec92668b6b02c410185b5112637142da80b10bb3080c01d80251e8a0b9c68989351d0516d605880210142009432080450f3e037c0cb888922f614844008f6b0481078e7f0886b25d9065e0108641040600945b590110aa20554078cb290e8d037e3cf80210c820c3c2fa8141202a3792058c021014202c407885b50f5e037c012893503c5037e010837901be032c0cb803a83c7009436f86d3004202841bc80b101e216d406f803b0f561db46e481e315322a745e48d1304a60564008868a83c7080c01280210a0213f422b84611c82127c24e85d9027223247d88ef71682041c0868bc903c517660658203004a507cab440f180423c1c0df813d241502c61bc80b101e21ebc2dac37901be00ec012802116062c345e48d3b1a0e0564345850109fa004422b846118f23902078c3790162156c65f80f08ab7008437d85ef16ed0de601083cd0f6102c601280b101be032c01d8021126a065e742850115322a747b88d13032d02c6058869283c7567412440b181be080c01d8025016223245a58d3b226a341c5a08bc90d9e03c428084fd02aa056422b84611c8204347db8c7881e30084050803b01e21dac0f140b181621a4a176c9c9173108167fa822f2826099a058c0df0406009436986df01621db43038dc902723bd4ab441e393923b7c5cc40b1804a1b3c06f82031116032c01080f1016255a45a08b4b28023dc469d819798321a2a078c03b004202844e480f1026e04f4807929c81e3081491d92fb265503ae1478ef881bf00843208045179902c610187ab16062c345e48d3b04a6) (ReplayFast.packedGroup 6 0x1ec76987b4824704dc01f803b2bde2eba01fc1b11d02008401d807b0dde059c3d78a4316062c345838bff192a34ec76b8e1d0bae174c0a88515016a048c086803f007a16040f8881b126256d40c341238042174c05a8af713ca048c77690c882cf00ec377807b07963b1c28589cf08a211fc25584a9075a074c080816702a238ec77641d3852a0eda0d7c9b718360d1a0a0cbed150228045a681bd07ea10fc7a54137835e0f3c0e9960d028204dc13a82611c0e25ec995867f12ca268c4448c1b177e371213ac137035e0f3c0e98141069e09866f98b4116963dc469d8d0702aa13f42808363016612742168a5c826f06bc1e781d32c1a050409b8df504c209d41bf876b265623441dd437f8536492c532427582020d341bc41378042074c0d783cf2c1a09d43879003026e0dfc1d6866d21390eb647b814305350dfe72d81c1042a51a412783ff143e3d040ca413784464a7409b822d1c2640a414d4275828206bc1e781d32c1a37cc4168b4117923dc464a836706c60a7c197837907ae088c1bf83ad06521cec13a43d79ab2094c8fd9401006e02cc0088ccb1a9d0dfe4db83c105360c6cb0c43799ea20eac8e54353a31a0554b0c938084471d443a29091287e2e9459641d3828206bc15e83ce835f05040e982232c1a06bc44488c716822d2c7b88d3b02b2017c7ab41af835e074c111960d06a637d44bd8e072656377433f4373812a19821b5cd7118790d4e0e98223035e0d3c1a980212c1a46344db88bb2c2652043368c4f1f4d0d4e0a0834f1be620b45a08f71261a0d465f88e18869f008438788b9101219b4627814324b1088e4558141035e074c60f8bb90772333c322832f020239240aa94d513d20a7c111434d853e204a1a3cc3f184a3a62175c021136e121c5e29575188631346238947189e19b406c41d382823c3c75d8b4903a6344c54e89e91ee201ec14341cb8042072c3ab9097046219b461293ea850f345c76a41d383a606bc0a08f310473437460f41cb8eae09aa0d7c14103960d1c1a68b15035e34dc4568bcf17b21f543f492f300be0c9405781371ae20ecc11c8403080a0a1a0d7c021035e0a7c3f4888510a20bac70c41af865a017c0d7832f06c64ea4530434d82823b7c54c8a9d1ee2344c1b1832f24520ba21a3c141014b3c3c4f48f7106ce0a7c0e98325065a0b8c0108f0f13d23dc41b18bff00f6078c76a8441085a12741fd80a514a21f1cad182898fda0d020e9c45103c5072e0a081cb1112231c5a08b4b1ee234ec6838367053e3b7c14441cb82820af40e581d3035e0cb470c830f853e0bae0808812835f06bc72442bd80f63c3c5c181e283a711440f184911c3237cc0808ef483970504197836314c23dc475d8a9916823c3c6f98491162a0bac1878d7117720c5c0e58403057a074c15f430fa1c60caa175c4910513438c1964287804234dc3ea88ad1d0a056476a842d13d236ac71f8f7117fe294c51a836306ce0d0415985a50a2a174211cc02109360294724823901a6170c33d87330e7250fc26e84b4814b008402f80a51e1e078c76a800f13d211042168f711aa249941b342759c2639220f1c07b1d09074e1a8800c83970d3c1a687d31dbe4bca0a0c141039618c45dc8241039e0f0c0e981e284830adc12041e398b60c9425f8bc51f563fd20e9c1cb0c622ee443b814107860dcc1b78edb064a20b40f18c1b03a5090615d82b91ea2089660d8df8839705040e5820380420f0c10195f7057636dc23f83251ae20ecc1124203878648f41018e1907723d446b882b9044b2e3c62d420380420f0c1a2834706860dcc7e6836f001a21f423f8d710fca0cb4739840284030f0c5c78d7108e632aa0e5c141039622244638b4b1a76341c1e18edf21c62f620e5c02102820f0c0e58201040637e415b848718b62b7c1968325068a21f417191871641080e1e18f510572316c1d88eda840300840a081cb078620b40e982b718b62b7c1a2887d0fca078c196832508520b8c8c341e3abde12120e9c141078637e40808f510572316c1a183b108063f1ca8b41cb87860dfc1b981cb03a6101424384cf065a017c0ac89e91d762f2464a8b49168e094a0e9c3c31bf20ee40808d711a3605544f48ebb179232545a4842e83970f0c4168fab11962d2c6838edf19a606be09b8e18832f36dc23f4141828232120b3c19702a1050601094ad177223341e181410cd6050c6674141a95a2ee43f888cd0282017c1e1864f012642440b38b9b08a2121c24286ef032e49e40a84197804227a44f58bff19523b2c0d790aa82cf52b45dc83c3138e198415c8325088e26920a0c3c3295a2334a6a8bb906de0ee207ad4d5295903ce16583c081e304e4ab240e9905e4eb2072c06700e62f8a06fd14f050d037640a8e0a8163086410b94908133240c49f408d983626944d1896f12e61f4c4918402804b232c71f88151042397a010c021004a1e1a013d2eb02f6140454d827520d5009610180270aae0092027c08719ed009e0468203004e013c3ba8099112602c401d81a1191902c602782031126351204cc0270042027c1e6809901ca461445e82e31f4a469a04cc021004e19641e6808d0132027c0588171024e3eb4080804f0eea34645838cdb1c0a2c345168b03192a021c06e80df0b42439430540df804217d4400874681bb080c01295690eea)) (q (ReplayFast.packedGroup 6 0x169667080208b473b2c01045919102008207cc0f90041162e73b80208b0f3a7c01045118a2200822bbc5a3004115ae2d580208ab7169c01045138a2600822acc5ad0041155e2d280208a2b145401045178a2e00822a4c5d1004114d65d680208a63174c010452398560082024c5350041007e0108123003e03ec0248c9281ef0a6c14e941b038251a2024c0210246007c07d80f7009226dc3da93251e8a27a45e48b5888eb0adc242832c8093008400f812301f603dc23a89b711560efc4d289570a4601ec377846d0092380c2988a21171225fa298c253049e05fc10a849f052e39040808437277e0542291c34f0e6a3d4473f8bbb0052535223ac021003e048c07d8143115a2cbc47b864f056e18ec062814d01e9088e228822308cf2ee4a56434f87b637e470c8485068a334a024c02100f61bbc23684fb15322a6c54e8bff1bfa344c7768151021a42aa00fc0210246007c3ab89b7037a1ef432786cf069e324c99b804908da0a7403d8f0f034a4efa1a7c3cf1156066c1df923d12ce258c7e58da50805088e1ed832a80931d5c02487bd0dee0e2423a40498eae1e2c8488f690712064c16b81830bb5007e091801f136e088c024805f00f6074c99281ff2c320a6a111cb0f2b4901260918049069e3f2c58781d3a65207fc5d28bb08093048c23381d31f9602240df83770bc1007e09183cf115626dc91e89a51f962c3c02481ff0446007c3de8f511cfe1bdc01494d51251007e010923d1c32030c00f929d2c323da414d44af86ce0d8c4f882b3066a5512125c2b314662842091c0990076048c03d81e3804200ec12588b28247078c0108099007601ec091887102b227a45e48f7117fe3b64129824f06ce3bac2e9817f05661c9469a8a2e83c7008404c803b00f6526c0f1848d212e05643368ebb11ee2d2446388890f35078e04c8ac529350266091809903c62ab450f8a9d160e12bc85887af010e147e27e850104a6139c2718409151112be091809903c62ab458388ff09ba1ebc04384ae89bb137424741e38132078c091851f247e14842bb89e91a262f2454e8b0704a6093c27e87af0812127c0438d3c8a4314047428a99153a2a7c032807117fe344c12eccb504ba055228fc09903c6048c278cc930042036c76285011dce3a1454c8a9f1b7601940388bff196a0972262c5d7004112be24884f0887f07cc0f890550d6a15f20f1c021024612bc04c923f09c6139c28f81e30922113c4bd84c513aa1404742894f153e15d465e41e380f63c3c0f189e913d6117c7b88dfd087d147e010834b192629dc06d8d0f17a913c6227897b098b30f479e8ff6895f026409184fd15322a7454f8bff1a2632d47478ed51b7601c412ec0210f5e1eac36886dd0aea09742e7443f88aa021c0e5c0211c7e28d41b38363066a072c2c181e50a260aca0e5c0210fb63bfc41a85150fee15f204cc123013210fc0e584af0987138c27384c309221c3c3a08e5b0386131462744c389c6078c22f84c2839710fc04c84f1212e1d5c0e580ef2a0913c604c843f024612bc26ec4e309ce13160108aad153a14042208a89098758c47548ebb169212f65ed88ca81df03bc61e44af8132048c247c4fd155a2a7221fc09911fe048a0c1c22f1fe902660c18099087e11440f18490887f254c1ebc3d7184907d680d867e8307008404c818311ee193c74a8cd7187e2694aaf8c1e837b1d5c3df41838132048c0c18f4513d22f244db81bd09ce138c0fa83590f7a2e941ebcf91187d0d66627824f042a3d820fac46d07ad06f60898dba8307008421f8123022602643ab89b70f7a1b3c0fa807b1e1e11b424789e913ce27ac27384e31ee237546548dfd03e207cc0d28d39053a08b40a48035030627ec0de85390d620d642be860b0a2a169c4dd418394e2060c2069293000907d63ab81f51f85123e03d8d8e88cf01ec749443f8132324a1ebc02113d632a44f38dd513d22f24089807b0dde119c8ac81f11bbe29c44fd83590cee06f42d1853d25fa182a1acc0210dde27ac6fe8eed13ce37549a486b1104e593c3e54137a76e19f433d87430e321ef204cc021024602643be864f0f6a425c6c3813702b227a45e48f7117fe093c87585d30e4a2b220fcc70f1bb104de5d38dd88133048c09b8b0f0132193cad28cd71bb243f46368ba50e5a27a4808815481332c3c091809918da27a47a24099936e2c3c091809903fe0d3c02f96132c3256bc69c826703f254121a7c02109c6139c0898e3913d2279c4f58f71192a37546fe8363071e0e1c1a781c70cea1b5c29c8eed0afa14545db434f8a7a27146ba860d0d6239120ffc9b71fea08bc7b08d392b5e07fca824099961e048c0e9805f00ca01c404c84512c265864ad782672a0a07e41bb409989f22a6454d8f71192a071c5b486750dae2edc40d809883a7008471c89e913d6344c7b88c951bfa2a745ce90eb06ce13e494784411bbe35445178eb305661f2c28a881b0a7615fa0e3c1c7004104de0108123026e074c5d18abf171626dc3da81131e8a36ec4f48d1309c62f2454e8253049e48dc2808409042a362469c829b037e24ac0a48957015e25f45f5861d1262368213ac0210a26144471342618382346c29841d3826e061e0c38ff50092061c68d84030a6211d482f4187897a08bc29882d71a7104de09b812282cf2b7c1ac413788da) (ReplayFast.packedGroup 6 0x1b5c41781cf1b0627a44f58ebb17fe32a47f18b491de20c4ca8482a5118a22244478531187e162c5e08681235e1ef216ac0dd229903a654c8a9d1792344c3b292fd1b91037616a80dd08d6343c06e80e905aa11ac742806300de0e4c0aa81071a9a140454c8a9f179232d412787af0f561c8495b43938a022a6454e8a9f1792344c65a824f02aa1ebc3d587210da61b7c13c92ce85ef2ffc26242e7905e30ba16ac0dd01d24ffc01d40e981ba03a416a875305ce308c17b8f4513d23dc46898a9d1bee01e423589eb1fc64bfc649928d07910bde4db82f685cf11ac41782e705ba01e49d58fb307263a5a3a9c0dd05aa1d4c074475b800e012217bcc2305ed1d4e275931d203d0b5607480dd05aa308c3a989b70e8e47723a9c0dd01d20b540da443d83021b9c0f942f7a85a1bcc74542d5887a00ea074c0dd0eb611ac0748c230ea6324c17b8df71b1a27a46898bc91ee22ffc54e84f709d2139416a806f00c611961279311054e4ac4058835c85ab36344f58fe313d22ffc7b88bc926220a9c3b1846506220c4c71f82a505aa4ac23b1c81d105257941b142f781d222ac17b875b01ba11ac3a9807902b227ac65481111de205644f48bc91ad613a49da40e98eb603743a98763136e03a438695050e86313c0e18f350e6a4edc9e187b187fe12523b1c82f1b1a344c75d8a9d16920ef42c2928127c2232427281391c7d1d6e06e803b0dae01e40e7815913d22f245ff89eb19523aec5a4882f08de3f8c1898753276611bc778882f29120a9429884c5118a109c2ad84b70dce447236bcc23036a0f4c7638991273a1f0a1d5c64907550d369d6803a81bb03741a686d70eb61d8c3c787a39e8a344c54e8b070f371ebc3d586d30dbe1db4937478f8c962a8460f88690aa6185217bc9b71846307c1df8c3f134a1f3417b91728eb70374611834d0dae1d6c7a293871a2637dc54e8f7e8eb7308c66b878d1542307c42e88690aa6185431a85350b7e398236bc0dd1d010d3606e83cf021622ac60f8c9317723fcc1a6875a82bb0f3c611910a821722b432588d481bb03740ae85df0dae05640aa810502161e3c54c8a9d17922ffc66d8253098a571c00c8be28f1f48dc27e8be3072e005439f45df8076068495587af00da01845868b071a76336c0aa9163020a2f8c4658241902a20845f6415d81ba57ac2ef876302ba1e3c1e1862104820c9a3c7c78b15322a745ff8d1319b614c40aa8601118d05762ef95eb01ba05743c58a99153e2f247b88bff196a093c1b185310f561c84251898a8f17161427e850108ae390424f849d182a093a0aec5c102b91d8e02f92ab014105761e185df028603740ae8df901421e1a2efc0dd21ea57ac33488bb0786460c31084c78c8a003415c875a82bb0f0c04387af161a34ec3b140dd898e1e2c0ae8e550bbe22248bd82dd0faa11b43c7879b153a344c66d815902aa458c464806d00c2041406e479ba51e161427f84e31c7d1e3e7548ebb1692458cae446c7a01a2f021d5c70d0f1d0b76324870d29a105763c5815d0786188412082dd064d05763a984c702ba22244638b4116963dc469d8d0706ce05640aa91350a02004c086846d13b1057626386c70f1626dc4d28c3f077e259c4b183ab02ba1e8a363c05f267602821d5c96317820eac3d887cd12521b1c3cd47b192c616421d5c44712464444194415d86360eac6b88bb90632100c49487d3080a584c9b7815d0faa11b410a80af1d0a1404030806d15322f8c51b8e4c8f4726c46b88bb912521b2c39a479b8fce166a3c5c4c7270e1e2a012d16300491e2e2638753008b36346898ebb153a2d2402247878c422aa23c0c4d12a491d9e15b8621064d1d8e1368621199d1d4e45d85df8f1a192474a8c3f0bbd131e26381cf1caa192447b8f950e8f1f043a18bc0898f1d1c1e587530ec6098c25d84c71ae211cc3b38889118e0cac7358b4a8ecf26c43e784e08ec71d1c8a54761908e0d023adc6451fa51d4e8a28747a03e3aec5a488c711261e3432488891d2a3af42efcbc10a6a154474840a5803e048c05280fb07b61ed43be88ab295a0dd45dc83b88a530f6c4438861057d0536450814c814b007c09190970c9e1df41e780ed014a14a2076c3cf01da3f2c7a882e3175234dc15d85df0649008648280208e7f55fc010446388c60082220c4410041163e2c7802081b7036c0104733964e0082312c62500411cae67280208c3b18740104725935a0082281c50300411c4e4a780208e0b39bc010445b88b6008237dc80900410c26184802087070e0c01046f7a14e00820f2c1e500411b5eaa58020819b033401044db89b60082366ce6300411ac656b80208d272ba401042a7854e0082338c76300410a4e1498020833f067c01040fb81f60082337d579004119b639580208cd7220c01046699ee6008232dd5f700411966b2880208c8319c40104637ab460082311d64f004118567c780208beb595c01041b7836e00822f7cfd5004117b679680208bd33bac01045e7a8a200822f0d0750041176682080208baf411c01045d39cce00822e8d0e10041173e86480208b93405c01045c7a15600822e2cb090041170e2e3802081fb03f4010414d829a0082299c533004116e633680208b6f19a401045b58cd600822d8c5c3004116b62e280208b5719bc01045a98ec200822d3c7670041))) (q (q (ReplayFast.packedGroup 6 0x2f7a1dec0db1d8a14047738a99153e36ec68f8bc9196a044c12787af25a21c8436992ce81bb03741de8c23036a366a1dec03b27fe526a06ec02701ba308c6cd828108da0ef42808a99153a344c0a788ab0c5219b61e788d48c5342cc140414f9ee20d9c1b18c95021e0ccc0a78fed279201b451b8eb321a20aca1decc231ab630842368ed12b290a063869081140d037601380dd069e131c0aa862902220a04085c3cf02150a06263815508d60ef41408f9a8c53037401384c702aa04040ac805f069e22ac2d4864b0f3e18ec2d085bb0a621b3c0438ad52476341c75889c88b53131c0aa810125ba0f3c70c832f06c629845698cb50a6217fc3d544c793d2344c64a8a9d160e260c28089330f5d0d3e4ea850115322a745ff8d130a623d140aa85a10c96335c80840dd81ba0d3ca6344838c9652bc5e3434f81ba0d3c08887750f562c3469d8d071d620dd6607836fa95a2ee445594d506de12021a7c0dd1aa622ac1ba923d295a2ee426340f5869e02847a882b901e90dd606e837481173f2c09e808b037e482a1bacd531156009ca56837527fe0f961f280971c8e3d4417743759f960dd496343e587ca4cac0c9870702123be468d828f0cd90f964d280811246120a06ec02701b6037416ac10f2946364206ec0dd0c96335c3cf8aa11626533ca5641098382233c6a040dd804e036c06e84ff153a344c7a240dd804e036c27384e30a022a6454f8c95196a1ebc96a86d3218502064d189a50e5e20342d48b770d2e166a013c2d501024e1c16a8081004e037408487a30c961e7c5508b131a5d0e36589829d29d64952084c75718464e82040c02719260424040802705aa03741f2838d09fe3a5c54e8a9f00be344c65a81550f1e4b54080875d00f24b6c31487650ed61a047b68cba8ebb22ac1e78f2f199d0f96013810901020b541de875d02220e341f243bd877a2a7454f8d1317651d7632583cf1e7118ae7fa862a8213009c0848c928d17290416f41098212020401382d501ba1d8c54c8a9d153e3dc46898cb502b2055402f8101006e22ac3c791350f0e4b54549927709e610ac61e875d0d161d94a5087af0d024b223b1c02705aa0e34280475d804e0b5485983cf03361bb624b82388d1722ac1e7819b0472100c117958528290e5e04381f0871b22ac228846b04730f3c11c415d8aee1522084c08105aa1394274802702ba2a74689810882bb009c16a858514ee1b5c5868d3b021305640aa805f02221e3a040c02702ba03746118757140e01e416a93a108d61b1c688402785aa02045a58d0709fa0b54013810901022d2c6838b49196a34ec5a08f7101ba13ac1c68f7f0f361a2a1c6c155071a0d8a040c109004e0b5406e95c7072e3c2c3768a99153a2a7c7b88d13196a1e1c36b868b2b8e276c0ac8155118e56a401b8081072257f2376c2d5072e13f236bd5c50f5e1b7cae18afe872f042416a86d7118e2a741cb8f428d17135434546d789c6139cab488c70a021bb47da468b9bae391c691875d0e963cf45bb860783863be2105ca9d153e336c3e1410981ba0b54013810904161d8c3458b4b1a0e3ac4303468b8dae1a2c54f87c3996a04a43c3d2d5279e1eba37ec6fd16951d8e01380871e260b523aecf5304d209bc72382311f962ddc989468baa5a181e26a860701421404228821316de0bb2303c70716ee1d94118932925323d422e0c3f509e5082e08480dd04162a6454e8bff1a26336c0aa81591196231c41785c10dae1a2c30080150a9117061058a9d19b6231c0138d1302aa2a7c65a8a991ee204246cf860701664f52105c2d509fa042406e85c10ec605540ac810100be1d94383875d0416064c77c8d41247630f414782688ecb4caca1f476393d23aec7b88bff169255a446588c7102a1b5c44592770ec31f2c52b83630a6202ec1a046d78f3e050c314d43f041648ea2e0cf7f05a916ee3d78c010a610b9e6b3927c8253232c4638821084d04262dd82d50dae05540ac81010222017c09481090c520ef42e082e68c530b5401385bb0dae05540ac81290212017c0808a9f196a548431482e787861e1c6fc410982060424ad489d900263d7a094c2d5004e1b5c0aa81590b7654843b082e702511d8614084e50ec2339c93e47618206359c00a801314a61d8c5a08f7117fe0d843b085488ec755a446588c7102a397c41f884115b2152236bc02705aa344c5838ebb169216ec36b948b117654b4094c0a1078604a4318475387720d0c7fa46d79a262a7475d8b4913d23dc4ab488cb118e205436b8e5f24f91b5e42083628b77009c16b82d48b5b1dd49c742d78b760554043846d19820a049c7425f89d650947cb40eba1220b5c0c980ea804f03743ab82d504be20bc01386c71ab1097e06e82d50dae009e3ab89b717961ef4367870d178211b4013825f187e031442a85ac8daf03743ab82d50d8e055468986d7153a1c3405087bd0f121e0c76f958a8d8f040408895210f1a192431d86c70f711b5e16a85bb88da343a1cac82926d10b5606e82d5072a00ec0d08e870dad0e563ab8c23223d0b5616a86d700760e5436b882f05aa00ec03c80dd0b762f2a36bc2d50dae177c74046d785aa03745e58e55293516be81e89ba85ab0b5406e86d70b5e13341e98ec68b5f00ec0d0807908de20bc2d781ce8daf00ec16a807908de03742668bcb0eae) (ReplayFast.packedGroup 6 0x143c5a08dd3040308dc7c04145828a01e4a008159103220944f48ebb17922ffc5a494890a62231c41f8e5f16f6080459b857712c21732100d191012105160138145040204441d58d8d111e356410182f713d1080601382010cba4192100c1451112009c13694011ab2017c080810f040109b60a280270fe609b404385bb107e0d32136c48d11121c2c324878d0f720b948e685a6828b009c39f88c70a1e2d2c69d901f02aa05646c6826d2a42017c100865d028908061e592951ada386410084a9083a137a1a6c2032b0613143eb874c85af10b428442038fb2560a0a2c64920f504f65c38ad10a61043634e842480030004101851a820b11cc8f840458276072201bcac717c614c40d38d7f0b65009e0828027021a011401b813d0c921e340a28b9502aa407c08095210d8e311c31d8e190e5e216412fc0d10b8505160868037008a009c09e8bcb0f1a19244f48ebb17922ffc5a48531098a232c46385a1107e20544108241111218ec31a8b37158e15540a280af0b6619d433984b6827b021c64885e3255633dc586806d048234ec58c4129878635c41d88d1b18b504160868045004e097c45d82d70c921e3408281010c7616847bf8705153104160228037004e097c08681551d762d2446588c7102a20842a68b36804f009c01b8045020a04a4086879f027a0554080834d0c924fbc8ee87c109071cc45e0434d82aa021c2ef85bb016a4f5209ec9e91a263aec5ff8b07169214c464888c70b42192474e8bcc825311b42808e8515322a74036806117922ffc64a8d1319b6093c2988eb302aa231c22480b90a8104160868045069a00dc3cf81051796021c64885df0b762c0c1e58143117604a489e85a11ee2460cadc94f90c7d0416241813d006e208440a810d008a11b43008d0f02aa05649e48105016a2cdc298944f118d1806022846d006e04343004483821a011401b88cb16822d2c5a48bff1a7632d42988155192216840808482827b04340228037048204f423686018a9a04042f184830b421a1a2f1c087192216ec583883f193904f60868045069a009c01b8bcb0bbe04f40438c910b762c0c4238b168a9b05544f48ebb17fe2d24298883f118d0eae3e4888b0222155c2988ad5159634ec5118dd52bea05441c1860d1c4a01b42a68aaf000a29ec101c217156104f6094813d1f96080a102c01b06c104a61e595b108fe11cc2f1410d821a01141a68027006e04a44658b4110e239541844129904220540948b4116962ffc69d861b054e2fb2094c129118e186c44989e906124512086c04508da00dc08686fd008904360948d0f0c3501160868027006e00ec1a680450ec64e1c324870d01421e3445d82050bce4c34176c5a10c75081640a88210b3e143c39f84c5166e2b445c391c6808b043401b80450075043601b834d0142009c08687630e1a19241d582050b3e143c34b84c50e7e169c56a88890e5a34ec9148f7c840b23dc69186072689043601b834d040a232c5a08bff1ab250042628107021a2fda130cfcb04c108161768204830f18ac117818724e234e2176c037004e24c43008c96840b00dc01d855f0ec600dc01d834d004e224c10285010c522a6408382ec840b1c3405082048c031d8c386834d014200dc4498601040b18ac87882048c0300dc449803b004e1d7430086288ec71d8c01b803b004e33dc3d78b03161a32546838983126214023b1c037004e00ec3b188cb16822d2c64a8d07130624cc2804763807624d44978cd48c1b222c2ab860c85db04343494205ab5e0284315822f139226dc176923b282a08147a884ad0056166cb2388b72c2d1d76298874d95a22e1c4c146878a623c9c56a448391ee19249579345271a120a1a6c687006e20bc1a646878e9a00da031c0631be119b63968731090718eca648db0877b00ec0d08e868727398471042e78e1a563a0a7c85f0989028e7b88bff1fde0d8c2a483fb0fda155c05140dd8cf20122037c8f70b3a15449a24037806e01bc0da8c23007647744db87c1019f2f04398872f053634e473c805180a2380a037c0dd006e00ec01381a1036a1ebc5818bc917fe325476c84c512fe3acc12791ff0b76146c25387270172444a01bc0dd004e00dc611806f019e053c455823715323ac4336423797923dc464a8ec1262252241b1897f046e172a0a7cf2b14362a6454e8bc91ee2325468982531d820d8c1b3897f23f6053c16ec5cb20563c12067c02700de00dc06e80cf11561e2c1df8c711531033e01b89b700de308c06e802705ce0dd466b8a491c2e0b74589800d019e18ea1bace091e8a044c4f488131b762f245ff84e70e650b9e7588a99153a2f247b88c9518da344c12791e512fe3fb4945872714264dd2037c037016601bc07acc231ab502ce61183db1cad01be7588a9d1a263d14a77403781ba009c037834f098e05540ac8687006e0b9c3c54037806e2a6454f8bc91ee2325465a825301661ebc6658fb680df0374037938701ea531c9c381110eea0dd43d540f588d643d41c9406f81ba009c1de88ab1aa6120c03780f50202119c66740f5804e03741de848300de03d404387af06eb2c3469d837481eb009c06e83bd1156120c03780f48c5305546dd89e91a262f2454e824f0b0a140424f84571c8101be2358eb11d8a3a1454f8ee700c601bc65a8dbb1a3e4b4496a81070ee2)) (q (ReplayFast.packedGroup 6 0x73c8a3810b118e22243c895d88217009c021808b012e01e40ac8ebb16923d9c9f089eb195227a45ff8f711792500405ac2a7291214c42628f170d8623cc2ad868315565794102851a812f025c02180270e1622944b3808b1caa310463d84510a022a746898cdb1b1a50d44634097804e010c045870b1caa1512045c70b0f1a19243dc8e910e86154448b951f22f60c544b1853480c30f0c3108e688087009c0308043016a022c0a5810d02160d3ca7782d71e8a27a46898bff160e1ebc3d592d50ee2078a045c027008602d4030814b021a042c16b8711012e022c18182e513d2344c5ff8c95160e19644c187af0f561a243b88af0860713142fa871315aa0c0c767408b9156022c1f294ac8297009c02180b5036a052c87a826d05ae2b545868b8b0e22106426285310f5e1eac4bf80af0d06210c6ae414b816a010c0da806118464afc140410d804e0ef4085cc23212d03fe2d08530816b010c0308027016a042ca4d80ff069e3d146898b070f5e1b3c04380a1139248e207fc02700c2010c08580b501fe43d429580870f5e16ec9bf8b03161a15dc7b88d3b06c6186c2528b7d0b9503fe1e780fe8217009c02180611846425c0da9387079e2fca05ac027008601840d88bcb1f8a0d3c085404380c2009c02180b5021a43d40a582d70e220c74172c15502b2040402f87652846064c22882e4863b27a46898ebb17fe2c1c5a485310f5617f446342e590fe0bda0a5c0b5021a43d472a8061004e052c043852a821b02d40218061004e1c2c08682012a0a56bc48b8c4d10a612cc1ff840119fa124c7b04201822209b40aa8b4b1a26231c9f08a9d02720da2086c061021a009c38580b51caa26dca8295af122e3134429933519da12cc4e18c1b1a7239843f586c90b350436013870b016a010c03081111caa05544f48d131d763dc454e8b49118e21344658889111e560c3ea87db06ce0f0c76f8c7b19fa249c48c8917122a3f2c68d810d0fa6398456f83170c89043660e810d1d4102d60308027016a080416b871105ca1e7c69182f713d2344c5ff8b07098a14c43d787ab0d061a9c6f142f782aa0564080805f063a084a04bc79f02860e3404b8a6485cb010c05a820105ae009c1368ad5161a13143d787ab2b861a0c3b98af085af021c743420180c2192405a90e70c92009c385807902b23aec5a488c7111202e63c68ee3268902d603080270172052c36780870922028405a82011a46084a100c087004e407c08789e914ea2ffc3b9876f03c713140ebc68315e102d605c814b010e028436780270086018429580b50a1e374c7c08407040102d6262873f17fe2d0405a414b804e1ebc67b85bb16062c1c5ff8cdb098a231c3ec883f01771fccac140b980c22f2a037c64901425664037404380c200ec05c807903c62f2c05d80430226402205dc061017200ec03c81e3004e451c5e5870b2802056475d8b49118e177444480bb25a6541205dc03b00f205644f48bff1ee2279c08891e506c60d9c29880bb05fa17ec4dd81a7138102e603080b91caa453205cc03b00c2009c5e581a10f5e2c0c5838bff19b613148a68ae70fb233da059caef14a101860598061004e0b5c05c92bf0e22052c9c38f4513d2344c6368a9d0a02036c611909c8297009c03080b301724afc38882d703ae052c18489e91532590c0ac850111ae0c0c592414b9156052ca5641d7804e02cc05c92bf0e22018461180f503ae427216bc0b3004e018406c92bf05ae4e1ca77834f03f10b5e01380b300c2036495f87110832002c32588ad02763f1432b85d112320bcc0eb8bcd01a20f020ebc23713d22a640eb410795aa053a06cc027036102ce059803b0142009c248871100c2036463a897b18f60dd41e7922b1d4200c47eb40d981421c4401d864b12d6167c28784c50bea2b5414f8a231a0e48ac28f83ce816702e403080d9020e044c1ba8dbb0166139c2c78ee6820f009c03080d9079e22ac46a8c23010e1ebc9bf8b0312ae0c244e940d98172009c030864b1542041c5898cd7115229243cf8fc51efa17441e7800d27a20d3c2df87d30e1603642d387e705ca0c8483d4107820e4e1c0a2c3cf2135041e04387af16062c345e48d3b1a0e3b64129824f2bea05fc2c98eaa8173009c03081b080c73b6c7644061804e051403080b9007601b446388cb27c204f440c8f171cbe2dec16b8b3705ee0554a508063020e150217bc9e91a262f2464a8a9d04a6549c5a342d79cca278c6898ad517162a74298897f254e1c8c4b040b980f250040ac8819104a27a475d8bff169214c446392bf107e024459b8309228d01860a2802700c200ec100806d96822d2c5e48bff192a341c129824f0a6225fc27e8501199602e4253872705ad0186013806100da080646380b585ee232a036ce5516822d2c5e483091a76341c0ac88710b12094a030c027028a1e7c03088891346255c4bf82f71689018639f88c716822d2c5ff8c951a7614c40aa8159016a01b40308af712962b0c5528201083e16ca100c7c71086146c3448978828b051401d9387040209b45a58b8b118e232c9f084490fe6397c59b8369195a3632136cd3b1a0e075e0eb83688403009c10081111b1a356475d82f7279908060a2803b270e009c13682f711964c341008b4085ef04f43f9834c827b20fc09e91c684db0284388873f118e) (ReplayFast.packedGroup 6 0x54c00f846f004e1bbc07c89b7024620cc03e815913d63404b1993ab195207c40d286b51d4e126c09b4153803e11bc01386ef069a048c419807d01f207f41aa82610226054c4f489eb1ee23f8c6fe8b69173a0b821aac0f9004e1bbc1a6801f024620cc03e815913d234049d582cd1df90d3e7208bc925890d3600f8123004e01f40fe80f9070226dc45589a500760f4c1aa850b1d8e3b842238262868340ec50784f905422a6454d8f711fc643ac5ce8f28863b4bfc1e4431784720dda170c3131d360c42130c9b70c9e335c84987bf1fb656ba091c01f06ea048a11cc1bf04c103ae38187510326024c3de8d411a3603aa0a8d091287d05166a9909a827722ac16b412383fa42d200fc0f903fa009c00f80f9004e048c0fe949b01f621c207cc0f9270e0d3a081c8ab1aa652b45dc836f0276392207cc34d00760dd40a2834d007607f40138103115603e43748c9328662c343d68cd912ce3fd411c40f983fa0d341e788ab0eae585407c8ba5187a1ef423c8d710f120dccac540f983fa0d343ab961519262e943de8789235e064c1378f471c9203e4003958c8207009c0a886e90f5e2c3469d8d07069a00ec0aa81590206009c038831c82a30d3401d81fd028a56940888dbb069a07f40a295a502220ebc0a88d13153a27a45ff8f71115600ec1e784e505c249f41b18a53065e4b1c70c8147015e0a9c1a042e191560f3c1b78089012a39247e582e10cc20d1468d831718b50ebe1a681fd028a5694088803b004e017c038836f102650cc0aa8b8b1a262a742c2927d146a0eba1e5c2750b050ef60578cd2828b0d3401d8145004e42c4a198b0c875714542624145869a00ec0a28375a606009a0a2c1fd079e0dd40a28c931b1a27a47b88c1f06c62ee489d4375869a00ec0fe8027028a04441ba8457075601940388c0928c90eae01d845708c6009c0a889e913d62f2464a8dfd2912095c439898286eb00ec1ad8369861233421adc8ab079e0dbc04a84670cc1095e01385110a2a29dc95c825704a6229c0a8413b82763ba21aac3d31156142c7638d630992111c2218d55133e216c8824353879e066c60f835b0dd90d3e0fe81b4869b07f41a681b4864338fc1538e5e863721dc8bd41fd83fa009c03e918a83fb009c416916d064207f40138aad153a350a0fec027105a07f4a0042d7936e52041df89a5187e1cd4365867e83fb009c6fa802700f6017c18d82d7136e03dc0a185b903fa296c3df40f7936e0a7407b81c3283624ac4b28bb4869b2c3c01343158e3a14c216bc321004e20b44658b4b1a760554080940100fa0c5418d806d05ae26dc91d848506a50c865628026863b009c0328d4d24f90c6e18a803b1f46009a18ad5ef004d0bde46e8e3e85cb009c0aa8103261d0b5e6fa802680a30a6c0288d3885ab3c344ce420197fe18742ad854883431d5c77288eb11da16448d7884b13362672085c70b021606849fe80e88343098c71a8477123248148d7410b92ce27bc95440e99dca23b48d7899281b303a428380d913de1d3c6278967122e46b2074c26308ee467a06cd3df18a9028618a917b1e7a042c9b1899b1dc901e68e089b280934cac4d24043a3de13fc953844108a6327a017c02f0091009e013804300f2028401d8711040a3c4420080d901d206847a289e91a262f2458382011eca33bc7ba420181164b543d587af0ee2147457841a19f8a0fac79d40e9804e010c05080790e2212444a940d9804e010c0508079040a22ac7ba40a181b24afc013804300f2022c04380a124ce335c79d878f183e0c6c48a956e81173e4404540d980f20362050c04300f2009c64981b1257e1aaa045c6e1183d01e60748e55004e010c0d0820501d20284045807905aa0fcc0e7888904010b56102842306a908163888f1a8403268c4b8876b065e17c43d541cf9b8a33cc39f87710eda075a0d0c0a1257e022a074c0a1011601e4021802705ae1c4407481a1039e0b543cf8d231a1e0bda0e7c4510d664d3c8bd41a18e2222ec0d0820102173cf43c9867f11da191c28c967481d3009c03c808b01420b5c388804302164e1c3cf820113ae22249a784511b8a33cc39f85010d4e1a0c074410b9176042c334879f0401042e08588bb1b4e073a100c71113ae268cb3b934e839f4f6433889a4821722ec0d08711021506863888f1b22cd042e08584bf1e21042e45d86311e3624549b140a180f2010c013810b0e221244050897b27ca4d3c63d8cfd122a06842d58fbb0b3e1d6c2b441a18cfe1e4c505410b80f2010c013810b039e211410282010e963cf45c889170f3a0682102cc3d098211ec48c88a503c615843094201972e3b944c988ed2655073e0858027008604340e7879f1416078c23d8bc509de191a0f1d3e5125a25320e7d38701150436086874b1e7a2e4448b87990343310c452410d91763b8c08685bd187904365cb8ee52696264a085c079010e1954045409792ce25944f78b912551022e01d807905ae01e401d81a10f5e2c3469d8043004e123404581cf12362e4475e8dc48117407caf54079804e010c0858079012e022c3858201136e0434a0b8f45122e344c67e8a9d1e36114462584fe82971d5c3de91af11da191c788410d8e1626dca0b8917189a26544d2410b80f24afc04b4079804e010c0458e55012e00ec03c81591d762d24013870b0086))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fe00f80c7092202fc1e7803f01b2040e0cd8c1f10d22ee427040c786e6002205fc027058a0c7401f80d90cd2007c24880bf12f6381c063867f1232259461c9672818f007c4bd8e070cfe25940d988eb11de306c2ea40bf863a002406c803f003e009c87a84071196231c4118817027a2cda049c2bd004d00261de801f001202fc04980c708a20cf2063c02700fa3a1406c40bf803e024c00484910679024e00f800901b200fc013807b1e1e27a44f58d131d763dc47f18a9d1692024c23484f7017e37b41eb8f0d133e470467640bf81b2009c41883f306c60c44462832f2725024e01f8009003e0c74355408d984a4d0a004c0d9270e023401f802700fa056400f8d13153a036404984f708a200244f48bc917fe3dc47f784530582522412b4093811a00fc013807d02b23aec5a4837701b227a47b88fef17fe0024272956514a6024cad280a386c614c415382888127036427484e5007e009c03e815913d23dc47f78bff04ad023600f800909220234231800901b200fc00f82c1046e27a454c82e52aca13f2046c01f0012124400480d9007e007c2808a99046e0b02004c0d9007e007c013807b057a3c3c4f489e713d6344c7b88d771bfa2a74004810f09d62e746b595a10ffe115423481cb03be1b9436c828b1a2a0a0a004c00901b200fc0138f0f13d23dc41b38d13153a27ac65489e71baa01ec2348fef23ca0a9427b84e509d255946a883fb1ace27cc5a68b790126028c288808d20aa07a40f981a7035609fc2b684db0c1502360138f0f13d232545ff8bc91d82023405cc2a712c1024e01f802701b23c3c4f48f711fde344c54e846909ee13a42728d51169a27cc53b8367054a0af403d88ab13d637f46548c951792007c3278c4712ae023405c86cf184a07c421f871b034e1902046c01f08b2094a004c02701b200fc15e88ab1e1e27a47b88363065e0d9c14f83cf21360024228832d07523862004c03f003e009c06c82bd00f617441e7909b11563c3c4f48f7106c60cbc1b3829f1a262a744f58ca917fe2f2427b84e509d238641dc92c70e660ea46b881470aca07441968f89001202fc0638c530a6656bc04984ad1b32268c4a28947235e02343514093804e3c3c03d89e913d632a45ff8265011b05ec0f481a70356174a01fc01f06aa040c01f80d90696009c03e815904da344c5868a9d0f5e570ca1d852d0dba50f201fc0d90206024c22e845308a2023400f803f0e1e009c03e81111b0627a45ff8bc91d760b0467e9489120217a4190881f05a2225c29d8804812703640468103004e01f47688110811b00fc1aa801f1aa622ac38794ad122a352c6768cfd134a39b48d7834301261a849639326807f0d5464980d9020646441aa801f1aa6395c45580d9020611a4013807d0222360c4f58ca9083621b4a5686cf184a58dc5de87b7122a00fc046817b133a133c2fb411186aa040c013807d028a51c46898a9d13d22ffc5e480d909d60444ad29489251a531412bc2570989044601380d9020601f42758d6928e1040e1aa802707b6040c1d7801f0222124408183550e1e342c138411182060d541ed802702220ebe2da8e568223009c03d810302220d5406c827109d60ebc1e984511ad50f4e00f8355295a245467e963713490ef69c380d8875f0f6c9524271803e009c45594ad06de24546a58bb904e10ea601388a11c45040e1aa801f01b21ed41d48491192631d4081805f01b64a0a1d4c35506e61ed2050cf1b01410e0643b863122f61b821aac22306a90dde635802686eb15242fd857e86ab0dd41aa802721ea0d3480f8aad13d23aec5838bff16921ebc262857311950dd61aa8373a0b2009a1aac01f063a12441aa8cf0867b1c3c7a7934f06790d5606c801f063a12440139387069a04446c68c331b7635644f484e509d2208c40b8bff192a332c190434d803e1da218ec0d9004e01ec0ac8ebb1692344c54e88cb118e06a440b8af5004e01ec0ac89e917fe20fc2984223858a009a07cc01f09220ef407c41a9804e208ca00412387860c943178c5a81f30f0c013805f17d60cb419591b705762ee4a5840d9804e036482c803a81b3007c0d880f90246009c01d807b003e056475d8b49035220c4462888901b202441f7904c81b330fc61280d88353007c091848d15b603e4013803b00f605644f48f71003e048c0d489eb19522ffc2f484c50a2a088c40b8573095d0b862b592f51afd088e01395ed007507f68db8ac7207a16ca0d4c48d0a8a0ea4612963712ca38d20a9c9a5122e0144ad78b708247007c0d8866b01f3007c50a83df10e200ec9fa8026807f009c03d89e913d62f245ff8ca9291214c40f9915903e205fc0d481a703561ac200fc01f007e4424013403f803e009c03d803b247e00fa020c1bf176230ec12a869524a60a5a01fc027007e4c0c0fe803f079e01040cd801f01f2009c7a485b50f09010601f8041003e009c37480f903fa1ebc8848b03098e16ec03280711ee2055445587ed0b5238f2020c03f004e4c0c00f8027221207f402f8223004e007c37487af161a341c280803f804e007c37480f903fa00ec03d803f216620cc4f5963327824eac6fe86b500821fe421d89fe803f007c0a9846b069a048c013883300fa05644f489eb1ee23f8c800831c82a707f407c89b70076054c17081bd099a234c76342e18076) (ReplayFast.packedGroup 6 0x169a036c6d92aad01960048663004e035c06f8cc680ab00241ee8a1480a701540298009013e0c9c15d86148087002409a865102e9009e0048663241d008e00486631ff5007e5a08b4b17922ffc76b8531218a1ac2004c0230116002400f80650112113c0138c3d00e1009e0138023008603640368f451caa344c4ea8e82804f01b4013809300fa088c0ac83bb115643fa049c09301b2009c0048099011601b402f8e491cfe0eec06093f081270024045808900ca008c00f94230eca0c3c1bc832c8113010c06c802300da002401380fb0a42026422e807d0142114c0ac8ed5069e27a2038c071032606449958403045e19ba032c0d90116007c013845126021242021c0890086022c004801f089e01b4013802301b2019403e81591d762d246898a9d13d23dc4742828708a2275461e810e8113002400f879f004e019403e815913d2325411188bb134a268c6c28f0c80e30024045801f1b2e3cf4038826e80cb007c04584910012010c06c8d2300ca3b5427e805f153e084c65a809280cb022c0048043003e1e7c032849101b2009c04c8023071a001c04a8029065a0fc466b832908963d62038c269063e176a032c0090286010c045801f0f3e0dfa021c02301b2009c00480fb00e20262011c065004e01f401180430226055c75d8b4922a2022464940a180da036495080268113010c0328027004601b406c807d0226055c75d8b4922a2007c04592691a262c1c54e92a701b6410c27f84e714ed010e032808b0012007c038844f1a36022402188770141010e021806d00ca009c03e800902b227a46898bff160e1ebc36886dd062a4b3a021c06d00460364032802700fa022c004801f0f56379c5868b071a76341c55694a100864a9c94584e724d238fa044c0090116007c930879504622c4c09f9298804701b401380230b6a356c11180648047022c004801f0286022476680b31a361e7c89e838d0eca299491d81fb004623d421440b38012022c00f81c108fa4cb43dd408980ca01c6013807d00da00241dd815913d2344c5e48b070f5e1b4436e92fd259d019606c8065004e002404c801f011612440448f451a262c1c0388fcb1762024e36780928113007c045849101b2009c004809900e23f2c044813f008101c6032806d0012036401384f101b20194013801f01162ab450f8a9d0a3d01961e1806d004e02cc2da8e5700ca01b401381590352344c75d8b071692410c4b6406580da0f0c01380b30b6a395c04580f91196009c038806500da2d045a58b4917fe34ec12e40b381160d32049c7af00d9022e1b9806c80f70ffc48e406d8012007c03d870f00da1d0422795af038602942ae406d81b201b4013808b00fa05646898a9d01664a344f48bc9003e002403d824f17fe3dc404981f91fde2e7481e819a816701b4013808b00fa05644f48bc9003e002403d824f192a2ffc7b8809303f222ac09d83bf12ae0d8c262898109461444a5380b30145024e00f807b0e1e00240138741213a16e404987512b5e070c7c289170c320122049c08b00f603b2045c01f00f61c3c004806d01b2009c04c849101f636d44db87412ca6365cad7407b80da04f404580d908d2009c7878d13153a27ac7f189e91ee201ec5ce928d0221022e09e80eb0012036400f8027212e024c327877d0115024e036809301b104f6075806d01b2009c15e8144822343ac1e4881f0a8d03ae06c806d004e3c3c6898a9d001203eca69809880db002400f81550e1e01b408880eb24e608e40fc80272582314c0a888a300aa1592036c06d027a009c03e815913d22f240048111003e05540fc870f04a6093c4db817b042a0524228821306e2548c14d414981b2009c03e815913d22f24127821517fe094c6898a9d251a27ac7f1800909ee138c69c829b037e0524057819b081a0c4c185881f059e171a0cdc0270bd2044c00483210a12225c390865e82ab036495f806c82a736240a6c201028f145428892b8828b002400f89b71156054a09ec01f0222002443089b7115621b48af89a48223088c03640ed803e0024013807d02b227a475d8bc9192a2d240aa83590e810296244905e80db002406c801f004e0264052849120063f2c03681f901da1df46de8e0703e903b600480a5003e01b413881f880db036401380090132029400f90031f9612443878db5033601b40a386fa80db03640138009003e01b4463813d119622248b280f91bf22a2c76a8e85080a10b423840a58012036400f802702221ed4052814501d9029600f81110f6a03640138009013205340a2801f0012036401385291a6e029443b411181b2009c03d80090132007c0ac8ebb169204447e590970b720e0486c84dd11120f0c91e411181b2009c004809900f6056475d8b4913d232545e4801f029a0554088819b8986123a0aac01f085d051e004801f11721c3c6da8c4f0f66365c0e19403052d05163be8c9281db036401380090132007c0764111803e0f0c0048027035e0bac488400981b24e1c004410f9e1a335c3fe8cfc817f30e44a68cfd201633bc35c89851339002600480be818f3c3401fc8ab133e259c4b292611e21002601f802700fa05644f48bff1ee2002406c830306c60eec29885110fda58fa05fc009007e02fc87a80c71ee22ffc64a83630a6225fc39184a51315031e00480d913d22a645818c5702a9)) (q (ReplayFast.packedGroup 6 0x2a6454b8a9b1ee235dc7f185f521d601fc2c885890be24aea2fac17d0e4917ce6ff85e2860320ac40f830123660e6a052c4d307ce343493080a48be320ac40f8e0a8bc714e436885808bbf2e7432c8a788bbb05541be422b84a6093c782835d06620ccc11545db83f205bc84245d784ba1c3c745456384ba158a2eac1191a99174605984f101cd173607383728b7f47d412945bd9df2051414445b98a22131219cc3390ad621222dac25702e2038426d45ab854a2f942898a84899f1b8c5a8894087c304d41f083f101c6133a2d4c175021e02a42eb451f814e0554013435584ae3a2c5e08743211109560d48451027e08440c79249052e1ae4220825506a90f660bc83d9021e04ac13643cf84120f3a18cc17b027d017628f803a808306a409983c30166010413683190aaa017207cc0e701f1164e0738287091d0c0e12e83028b230454903458f8aaa0fc22c6ce1d1411162608d95588abb000ca3d436b835206441e3836b06550f1e0c883c7162a09b420e431f83220c9c2ae80fa858b0b1418f812d07e114762ad851c8adb14e436c81ab0d6d134626882b702be066c0c887668ac3063c20e455d857205ca2a8c09f032215340b98127057243bc1ed8443092d153604f8191048e03ea1d6c0a3098a14c452885110aee29f2021c191008609741d683f30182066a2a3c09d08a211ac38882130422063c0df829704da05c408983ed0411151640d8e5e8a8347947f791b1098a2f94ad345359ee22ffc7f795510145036e26285e901b514ce6b883b6897f231c5a08c9513062ffc7b885e90e7e0d9c0518515081e12fa297c191063e0354136819b025a043a294c9830a523e7426240dd832204c42904031813e064412b845105d611b4205907b06560cb43f781a300620372175c19104ae1c341758db50a4114ae28982a50be90f4e01d80a7080a02a485085d702e90f3e1e98125052e0f3c07080f88a133b64129824f0a62104410a855b0a1208ac2158a111aca364a294d03504a5148612b809f021d147608b860e804f095c01383d301c205ca27fd31104a64ae46a784ff0236351a27fc32f02de04d44568e18877b07e40b782eb077a035414444f1826609141e883ed1d9a02741e681bf1df21c1cb0044df8aa216349a244dd823635ba26dc34d04ba05c413684cf8aaa17bc3e78614898f1d1461244c3883e167225fc2b314662942020c04104d912de09984b7010a0f5225bc0f9021e04bc13644af84ba064402183f30947021413643dd84e20f7406a826d033604bc087446781ce05d203dc13102d6091c03d819b068a119c1db407b826205ac03d80fb119a37e2249cddf0a122d5c47c448f84ae027c07c430f850e0c3c0cd80f889133e0c10b8be2890b133c0af400980123c0a238c0091b951166004897688830024b34440b8012102a21fc00926b510860048420874300241d0443b8012189a217c0090f89079e00481e6885b002455342478012091a0ecc00903b110a600486c4884b002476e441f80124b8a17fc00905fd0e9e00483a6883b0024639441b80121f8a206c0090da9101e0048b3a814f0024053440580121bda1ffc00915d90fce00485f287e3002466340ab801202aa1f7c00920c10fae0048baa87d3002472543e780124d5a1f2c0092cd50f8e004967c87c3002457d43df80124ba21eec0090a5d0f6e0048f9287b3002483943d78012530a1eac00929e10f4e004947887a3002465943cf8012453a1e6c009297d0f1e00494c08787002465843bd8012517a16dc00905b50eee0049396875f00249bc43a9801244c21c0c00918250dfe004906286f300249b343778012330a1b9c00924990dc6004937686b30024a2343558012510a1a7c00928d50d360049176863f00244aa431d8012474218ac00924010c3e00490d48607002486542eb80124452172c00922850836004820c858b002486342c18012436a097c009025d04b6004812c857b00247004133801204ca095c00902550a5e0048d948107002404140e180120382144c00918fd039e00480e6850f00241ec428380120f1a138c00907c502160048084813b002404e409f8012027a0b0c00902c109b6004866484d30024631425d8012194212bc0090cc50916004864c844700243334209801222fa0fcc0090ca5058e004816282d300240b4416d801205b20fac00918b9077e0048dee8137002404d41d18012383a0e5c00917f906a60048c6e83370024674419180120f320bcc00907cd05c6004817082eb00240ba417780120f720b9c009117905be00483d482d700241f0416780120fa20b2c00917a5057e0048eee82b300245c9415780122a520aac00907a104d60048134826300240984151801236ba0a4c009041105160049106828700246be413f801231f2093c009024d04960048124827b00240b2413b8012057a06bc00901ad04a6004816a81ab002406a408f8012023a089c00902dd043e004817681c7002407140fb801205ca07cc00902f103b600480e7078e05bc45e82b902523e4a075c5110dca160a06fc07500d22f8a06dc51111cd03660048cc701ae33a435440b3801202747ef40a180124b6204cc00901ce09941178166812b00243318d9a812711b40438cba811700240738c5b04ca09bc3a282448113002432890e680cb00241e3806480fb1104a4f40718cfa) (ReplayFast.packedGroup 6 0x25845b98a2e85a7007c6a28009801209fe1118bf2821711b437784fb15322a6c5e48bff19522da4a44855d097624fa004c0f5003e20b44608b41001208dc08584ae825b3c8c26c410b905a23045a58d0716822ffc7b891bb24fa139452980a28013007c07a882d11822d0c6fe8b4b1a0e3b5c5a08c9517fe042c12e82d301ce002413f808b81ce06a41f28561083a04b415c808b05b259fa13fc82d11822d2c6838c3116862da498d8dfd167e375476b86ef15ba2fe40f2827f09f512ee2e389030ba509fe274956514ee35344fb851d031a09fc0f642d3803e20b44608b4b1a0e2d0464a8bff1792260c4bf88dd097613ec22b948911ba0b4a25dc4e509d20b4e6ef8b7f05273b0405c410b905a14bc214846d0dde25fc27d8c310aba07944ab84e90526311a07ac01f04ae042c23580f509d60b4c72b84f915322a5c7b88c9519d647941be8bcb07a70484b42437d88d613ac27c8a991ee240f48f28a9719d632545e4897f1d66286c76090eb1ede258408d8eb485a7007c8df8d9c81eb007c0138eb115322a7466d8d9d046e03d2085c257013e042c1318bd111aa33bc3f487e725da0c9c02d859884c7351400f410b84ae042c5f94143813e154415b8f0902ae0cb407d84150762316a094c09f04ae07d42c781ca8217095c04f806507e601c6463806d86122d0200fc03b003e01b42b185dd02160ce403f837d02ee01c40b3406d803e00ec0368055136e147c2f885970446097412b807f00e320c44628b4116962d0c7b88bff194237f42f5848b269203ac2ef406d807601b4111825d04ae01c40bb815504e2050c053407180da088c12b825d003e00ec8268a15025201fc41888c502862d045a18bc91ee22ffc6fe948926920eb2036c01f0076309c038806d02ee059c0aa82710286029c2639086828701fc41888c51696328424585eb16822f245a18b3f0bea286c8c0824f276a29dc29f848880db01c400f8c27025201b450a83d30f1a3adc3e0867b0e5e142c09bc947235901b6038803b025201fc00f904d228e06c428585a9106227bc0808135118a01b424d8b41169614d45e48ca105a63e82094c01f00fb12341d34071803e309c38587c1235e1a6434b870b2066455a00fc07d003e26dc21e8071099a1d5c7639505027a04a414d829d04de08c435f8a0c80e3007c4db859700fa0ce421e82230076041403f883300e2050c2378137027a0a7470881a5194504de08289b70076142c76382630976111409b443d936e049e8ee81bd0f82313c35f86bd1905041612b8104803f00ec03e833908de01c400f822304ae20b4377807f024e1714053812100da340c2fb81771a0238445a08b4b1ee22ffc76b843d0bbd17de03e8339003e088c12b81271d8d17160aa8ec6824f00ec03f882d08de1334131842b118a2d045a58bc91dae3bc49da401f836a049c03e8339020a20cc01d86ef00e2029c237891f024201fc03685f702ee340450d85c5003e38422fbc12700fa0ce4082807107a64ec219cc2711ca1049e038807d020a00ec0aa95eb1d8e142c419807f099a132c13185a90856111c2218101024e30dc03690ed1aaa23145a08bc92769041688f87430e9e2f048d787c080fb01c401d8105136e050c28f822304ae20b44608b4116962d0c6508dfd16d2079456e807d0b2e17c4237807f263624fc60b93491dda17ac7bc8901122626845ad8a3112ae29ec541800506720ad22f8c9b7007609c41d3847f08e63b1c25584ad1a3a09a22cbc15506fe04c4763829d082a11144b4451f936e00ec1eed1dd0f821a3c16f85a70cfe1afc35e831b913e214a16fc7310e5e0b3602889a0820b06d4038803b020a095c377882d11822d0c6fe8b6915ba0b34053914d02aa11bc03f8ec71dda358c2158a29244a0b7c4de8b64859b00ec41686ef11822d0c6fe8add167e37545a08bff07ba0b32082c07100760414377882d11822d0459f8b4317fe37546fe8add06360f760908bef0ba50c6e01d81050dde01c441688c1168637f40f28b69167e37545a08f7102aa3b1c2858451127e24046bd82cd2b5e45342648d630f7e01fc215876b0b0221ec9438a28859b00ec377882d11822d0c5b481550a16114449f89011282237460b8dfd15ba079459f8dd516963b5c5a08c951ee22f244bf895713421dac28e800517c62d6c5be8a37059a01fc86294b8859b21c423f82b309360d9476085ca820b01c428f911f00e2041441788c116962cfc76b8ca11baa0b3418d807102420e0c01d846f0fbe447c3e0876b235e147431186110d021a5c29b859700be3bc497f9210863701c441788c116862da401d846f0d9e32045e0893f0e5e24044ce951b0cb50b3601d81551dc20192082d11f04e221c404f848f0a4210140b9914b005600a41d3810508fe12b42cf826199021bcc4d089a3100e24a2038c78d04ba1efc3e082610eae313c35f82cd084201c466b42cd82660a72038c26106aa09743c687c10f7e313c35d81f500e21a9401d807f10661d5c23781430842247c18d8d01118a171450d801f8a22007a130c25d0f1a1efc3e080710d1e00ec0a183dd0e3219f435286bb0b4e07d416681b504c10b3603f883308de502c5148b43059e0b441668dfd16d248948ed858087bb09743c687c10f7e0e845e081330cd901c6347803b085e0f74138871900e239422c8c46909ee))) (q (q (ReplayFast.packedGroup 6 0x2ed413684151fed03ce03889b7031a03cc11187c103a61efa079c18d003e001403880f3106611ac6ce8fab16822d2c64a8d0712fe260c27c84a111ba061c1f6928f1c7e29dc51a82d3037b26dc12e82810512020c86b418797fe0a0c184825d01fe2f32079c17903220a1c41688c316822d2c5e48f71192a341c947818680e3007c0c68005037a0734235807102d605bc27584f915322a5c54d8f7108b633ac6548fe316d2479481e8f6f02425694377807f25fe26a2038c0710399034631d826100be0a2418880d101e509861e6805b2629073600f8005031a05e40e68190837b06f40c8841d050d06360c68104834f44740098be30566069c719418d84ae0634386826121390a0609982bd053a06fc1f8412f84ae027438694e9025e56ccac64261803e001407b818d04ae06f414041ef813a095c17381f4837b3ac454e8cdb1b3a05ac1be816e831b095c0c68d9b031a03dc00f80051d622a6454b8a9d1ee232546758cdb1b3a05ac0b78bcb23ca13ac1e9418d803e03dc12b80051d622a6454e8bc9192a336c6ce816b02de292c4bf837d1dfa255c4db842b06aa09843e04127a07a11b413690eb06ce00d443582410d9e2f8c00bc013002e07ca07bc00502f219ac14340f58e76063c14b40d788d620b44608b4b1a0e32845a08f7101ea01fc81e85eb26a2138c27c4023905a23045a18b6908d64c6c6fe8b4b1dae1bbc03f8bf9145207bc3fc8435031a477c912400981ae0dda002c009004626dc002802d8446049a002c009004626dc1cf801f005a03dc3ab81bd2a0a0974367800507522e92002c82d11922d0c5b48dfd1696328423681e515ba2f0c49f800500fe3de42f58311019a1fe40759225081e2b04474400591ae0b6c480882d11922cfc6ea8b4b1a0e2d047b889a51342258c1c287f10f9a202c0cf8c3d09a64a3c27c903d09c2138c0028be3088a2d6c53b829d1226238446f81010d5e161a16dc4d501ce0b6c772822d1fa2066c62d811305720a5a07bc01f0012008c4db839f105a23245a18b691b8203dc23589b729020dac0958163076254143a18c4f0386584c39a93b718ca1ec21d8c6cf174a24fc4b28da282570ec414e40f78012007c01189b7073e00b46e0836b04ba20b44648b411ee206a42028367053e03dc0958caf05ae0f141c24405803e002401189b7073e37040d480f7052e0ae416b8631078b202c193439f84ae1d1c1aa43958262066c238826d01ce0b8c91e83b711620d5a016c00900460f144db8131053600b4416829d034a007c1ca8a6b073d0f164db8131053a52041d8c92b038645fa1cfc46b0dde355a1cac1311f5603de0d480f686f713dc54b8a9b1baa3f8c1ca858684fb164427b8a99152e2a6c6838f7119d632a42fa85ab03e209f47b7436ba1fa1d0c3a791af26d5008e004802304463d221aac257223d008e03880228647095c38685f90701022e4178fa880470024011822302c9008e011808b003e0736275882d2375022e0118009003e07343ab8dc101160c6e18b8c3d08f20daa18bc52f062e05cc09d818f04dd0c5e1f280d504da0b8c1db8ccf11620d5c90a896719b9073600f8023105a23245a58d0725022d045ff8f711792002418b81cd09fa13943998366839b06a423a81cc862f3dfc00f41ff97de2bfa0e6c2c503fe09fc0b9813b057207342118753064509fe08983f105c63fe419541ff8336058c211886e839b05cc15c8d7107621e0462d40e380a605cc15c832d064e35c424b4053848e044a011c09f0046014c00f84eb04ae00241aa8405118e0734140405384ae123c29083f101c6014a011c0090045033e80680c50b85008e00f83550062157a004c009136e008c03882230f821efc06781d303bf56bc35f86bd136e0c6a0e9c68f0b4e19f4398872f0e3239d2067c9b7019d03d66ce8b4316d237f45a58ca1105e11ac377807f1ef207940668bf90bca400415a8c45244901c61e2801e805b26dc12b87c109061efa011c009136e008c1118bd10f821efc0ef868f00e203d401685a709460f62016c68f03be2f4433e87310e3226d40d4802d021d03d64db81310a5e0a6c39885a680e3088c0ef8521013e0374095802d86f60a5a011c009003e008c03880f5105a37cc5a08b4b16862f247b88c951a0e37f45b4903d251e061c0ff84f908a211b40d481d3005907fe13f84e3062e06a40e981ff005b09b4b0c961308820cb4ad78297005a099a18bc82d0dde079456e8bf917b909fe12e84b6830f25fc39f89830bce2e741b18367180a237439180b704a103d64db8257019f1f043df80cf0e1901c60388042804700244db801f004620b44608b41168632545b480f5030e11b4377893f120232220c3c9b703520c5c0c340f5803e0024011882d11822d2c6838b41192a25fc4ab850108a211b44db892b07dd002600f80f5001211ac1cf822304fe13ac26c84f915322a5c7b8845b19d647947b78121115113661cf82231cad12ee1dc899f134a0d0c84541f783ee007a1cfc01f001203d40fbc83303ed0b4e4608b4b19422d045ff873f0bd214c428a855b056a2f8c0358312801303d400482d30446395c25d8121003e13ac7958a99152e32546758dd509da0e7c5f78383066a131e4c1897f11b652a225dc223115110767958a9914362f247b88c9504a63b04875836712fe3acc66580170566) (ReplayFast.packedGroup 6 0x58c1194051978a251c4b9899e803f4d241e54005800a03bc4db801f044642746138c2505be1c3a00fc0ef00a2001400f808d04ba4274682870e811b014400f800501ae02ac077870f213a095c41888c51696341c5a08bff136e131428881af282e1a940e1808d0b4630a401a87f10ac906be7b88fef192a0c249468983173a35445a694a681df00140778223035e1e34811801f000a03bc0d781b30446052c83f805108d213ac27b8a991ee243ac54b8ceb17922a6c7608367173a479481e8253054a29b40c08f6f1cb2046c7d08be3294a2fb448489de836705bc84d41af800a03bc111814b003e41fc02881af0e1e10343e0876b0f121e0c8d786810d321a6c0d984eb0242352410b81d508a213dc54c8a9717923dc4675825323ca3fbc8f18d4e83ab254448c8d80836703bc0b4c22302d106be00280ef0446007c83f8051029611a4b47816909d6048427b8a99152e2f246758a4b049e478c7de8eaa82d305bc5f9414b82d6395a077c00501ae1c3c077878d04ba1f02077c00501ae1c3c077814b000a035c00f88c71696341c5a08c9501de140422881af000a1c3c055801f21fa1ef43c48783235e562c0c9913702d24bda077c00501ae02ac028801f03660c8c41888c516822d2c5e48f7117fe272c8f2930b01de075462794890d4a0eb20eac01f00a2001406b80ab03660c8c41888c51696272c5a08f71261647940778bff0cb23fbc59f8dd51a0e2f2438787bd235e1a044768c7b08a239b427b849b09d2119453b811d03fd06ce4638d4500d9067e12e908c81df13aca3940d7803e3414028408d918a513c2e94051800a06cc4db80510446098484e8c2705be3092028c1b3136e0014028825d0266317c14d40518366001402880ab09221c3c3a081a92c26084c11c869b189e05ec33f871b118e2d045e48f71192a0c241288b9d21d6362c4bf40518366001404680d7212e01443ab80ef2a09014600281b301ae231c5a08c9500a2067a0d7d5af12fe255c6264051936e2f1411780511911067e00281b301ae067c6309504833f26dc84b8281184a1bd43db823120d6486c134813d2cb9035e046801f0366001411d819f136e2f144b380d704f9067e00281b3003e023411d88b904c605b409e81af136e09cc14e829b122e07547018c4f282e1f3c02b8c251286067c194823d2c45098e00281b3011a007c11d81af117226dc1398917122a014479f81d5189e505c3e78963184a250c0cf861f047a135a0eac9b7122e2454a0b8385187e30920d7c9b7026206441a381af053a0a6c45888eb242a0edc6b882e303aa380c37a8cec847738dc4638b4117920c2452584e71df902360d989b7000a0a1c04682630476039c15b847b178a346c117829b03b2014414b89a1057242ea15bc0e7058226dc22c82818336058c78a4263936e098c23d8bc50f02259c7f8827d989a505a131c86504c6023414382c1065a0c94042844b04e730d467e4263936e0aec15b87d32aea24544d0423b836626dc4638b41179232544bf8957134244a4028408d850e26dc098829b00a6066c4e1823b178a023211fc8b128f906ce002801f0366088c0bc8bd11cae22a446a88ab19de37b43ea87e50fd2098411f907e84c312441ff423f824208fc27b8a99152e2f247b88d771496094c7608ed906ce06048bc82b30ef2390a11fc4511e7e12c211cc4910e1e06a4a1191af18cd073612b870b27ca33f48d7891725e106ce1318005039a03a40d987570a5e068607787bd235e23b428c89510c8e2f12077cc2512ca03bc0d041b38366157c00f422586c612741b387c7055a18dcab287ed292907de2729489287213da0f4cf7117fe0a9c3b041b3800a0734228833d003e11540d941df88aa117c40b882303be28e43ff8219291257a450f82b315a20eaa0efcb650f9624341538ad5159e288c09b93b4836700140e680e9003e231c5a08b4b17923dc45ff8d0706ce0d8c27e849d0e6503a603881d308f62f143c0834312ce12d4074815f189a3104398823f0365074e03881590c6107360e984af0322009c0e6801f1c6e139425f41d3839a08dc62c41cd832201c40e6852f01da066c0b1834502be14cc68d41cd800a007c05588c716822d2c5e48bff192a341c4bf84fd0e6e255c2728b7f0526311a0c6c24d04e607a20c3c0030b8d04de3bc856c8257000c1298ebf0b8d03de4c18ccb272a40d207ac0df236d03ce8ac80f303e215740d58fa081e71b642b98dd10a91035e380813680e30ae415d82b702e60892016c191026a22ec02280d9033603ea011c70b04ae102c21d81290b26027c12b819100461e248d781a30a4e1494193832b063e05cc60d836d2c09008e04f825703221ee434b85a70cfa1cbc0d189a3064e22c47f04005804600144db80d7005900160c680711066007c2358023000a035c111816b02de0dac27586ef00fe03cc3ab87bf1f4e1dac3c6868102422ad429d837a81e701fc275827c81af06340fb8071839a26dc0028179031a007c0118fab06d6520409e812a804701c44db80f30046088c84981df0f7d008e07b80f300e226dc00f818d000a008c06b83ed01ea039c11c92eb174a3be41b885bd06f256ba011c01f000a03dc6ce8b4b1a0e2d047b8846b01e601c44db818d02620a0c14e829b034a08b411891e509f2008c3b2923b038607040df82890ea2)) (q (ReplayFast.packedGroup 6 0x15541f6826d013e05c2034c82d0dde37cc5a08b431ee237f42bd858103ca144c03485af1f6902a605180051112006c00f88930266097486689b701ce05c426f80051112006c00f88930266097405180e702e200dc160831d0eaa02a442785c28147006c002801f112600dc236888904ba0c742d08fab0a022a645e48bff192a041476c8095a3f61524759851b1556465201bc0051112097418e909d184e1cb4612401f803626dc0028889003e11b401b8095105a1bbc6f98b4316d224fc48089a4806f006c00f846d136e04c414d82152c15007e4db8131053a0a6c0028889077e269439e84b3122e380c612867f00165414121875080370014444801b003e00dc449878d04ba421c3df95af0d7a1aec2f68b2b133900de0aa85c50a1613246b184b90886111caf8401f806e534c01b8595003d00de051801f09d63e5c54e8cdb006e232a00bc017056500de00280a31126006c00f825d019e3eac04f84eb1f2e2a647b8903d153632a454b8d7717fe22344448241024e136c0b8800f020200da067c0e7061d028e00f801b03223eac01340918062022e759813880634344ab2401b803e0014444801b006202442e281550a16105424c84010886111c1dc8645133e216c1ab84bb099501e6129824f02fa1222018c01f0116006e002888900621084018825d0f1a007c002846d00f222342758f9715322a5c54d8f7117fe35dc5b480a3207a0d8c1b383910036033c5f287e1055a0abc4a091790db61b9c3bd871d0a91033e00f8079014613ac7cb8a991ee20d9c5ce903d153632a45e4846d000a3ed48ca8a39034e1b6c3738ec115fd006e4448241006e003c00d834d05da1522051c03100f2028c143841a8147007c27580a280f3007c236803104ba1e340028889026a18ec03c85011f562a6404f82370396153c06740799f5604a2018c01f000a22244498191006201e48a583a708fe11cc2568d990952504440783b880f3223c445889308da140454c8a9d17923dc466d83632ad20a42018c00511264514002889300e200c403c809f01d718c45dc83da814720b421940799f56007a018c01f08da00144498191111e00c412b814300f223647598c0d17162e1436d86e71446341c5b484fb127213a48eb891302fe2d6c126821b14f501e6018846d1126223c445813915022dec51780792aca13ec54c8bc917fe32544bf9489052501e623688dd02fe15344c181731716003c1588412806311b441686ef181a236446e81392aca042a00fc031003e00140cf889305ca41fc69582568063007c002819f11260b9483f8257111e222c444802100621d5c0d04031806232545ff897f00f2232c5a58d070e6e13f45bf87cb09ca144c0ae896080f300c464a897f17fe3dc44118b0b14a20d8c25280a28043064403880ed0336058c242886e803f007c010856280eb291c54c830d09ee0a9415084e51c51008600f80051126177403c802108d2223c0fb80751ee24c2c0f44075800a008400f88930bba11a403c80eb03ee03a403a82570e16291c54c84f709d203bc02f8067020e288c5319311294903be234903b09160a9407840eb83ee223c44988250a0207a454c40e984361964046cebf049d01e600288930042007c046870b0bba001444481cd09ea01e4571408d8042007c0028893011a177203ac469106201fc075888f1116224c0748bff08d201fc07580ef00ea2a6c55f84f71dae328427284e901e63ffc57f40f397da0aa453b40ef80fe37f403a40e980fe11a45238a99156e0c4418984f7269203a42748aff00061a2a046c07f106211a4447888b011a2f245ff80ef09ca13a407a818701e503d65e48777043615dc126872902fe443c4af40f381d601d455f8ed7031a44740bf86d914f103ae8ac858d01d503be447807f106211a427b8a9b1bfa4d242d140e984ea1bac155408d80fe11a45028a99156e456427b934909ca13a42d18ad51446292c599824e8043007c010856280fb066c1964075a69209d41ba403195322d0439b88cb10461f2a010c01f000a224c2ee80e9111e222c03a870b04ae00c421d85010a1e008203ac05115322d0428081df119501465e48f7117fe52242f48760803f0014444801f0f1a108402880ef29a501460028889003e10843c6805109d6329c4ab8cfe80a30014444825d0f1a04d40c8863b188e386442c873904bd008e2b389a4803f00144448893003e008c0aa85c50a1627bc25684a912e1008e44594d315322a745e48c9519b6260c4bf93e102722dec5a99035049a086c729401f80fa0014449801f046e2a645a085011196077c018401f800a223c4458893004601440d7876b235e1a0400f80750a022a5c54e8d7719b6023407a88ca80eb01a403a845f08aa0784755812b194a3534ab2408d842e045c09581db0509007e447801f0a022a6454d8a9d17922ffc64a8ca919b6260c4bf88cb0eb2238c1fb80f2803f223c44588931112114422f8455011a232c5a08b43192a37f44bf9349003e2574a55857717922ffc64a824d0a92144c07b41af800a224c011888f1116222406b88cb10461f2c39b80ef97022a6206bcb811681023603881590322459432b815718f638fc48c8dad1bb5007e9a480eb003e09d42bf85fb0c0618142a48ad515a2288c5168b8721320772028c005112601c40c88889184a0b14028832d0336) (ReplayFast.packedGroup 6 0xe0c87b8e5f16f625849bf4045800a006c0158043036a021c3d78b0719b638145818c95008a224c6fa83a0808b00140da9567118220b440a83a1013e04843ba8623070618445f685370b3a1a448fd87170d4a2bfa021c00509d63c2a01bc2870336058c0e4402b804e06d4162802b000a01c414381571b6e11fc1968425033616dc022402b800a01c414388bb183616dc2168157032d009e0028d290037001400d80870f5e2c0c5868c951a0e3cac2469031050e24645c79294803f007c0738071050e11ec5e28d1b2a81007e0738071050e048c1d9832480370a1c162801b115652b41b78bb902c6018a00dc287003622ec06c83e3008a066a00dc005010e0b143d78b03192a25fc4ab8bff00e20a1c2db809f064e055c1968113076a267c9be89470346166c28784c4800b0014444801b0446007c4db87bf004e47349b540278036088c00f89b70f821efc0028889004e26fc35e89891339009e00d8223003e26dc1ee401f8036088c021802b06d6009c00f80371436015c0328eb115322f247b88c951d82094c1b3836323f60b744bf406580ae007c01580370086009c00d822309d643f4002870f00ca1f0444b81210ed61e243c191af1a921a0434c869b042e075422884f715322a5c5e48f711aee094c7f791e5196e0f2202bc02b006e007c013801b04460dac021841d04c100de00d82231b9d00ae013801f008613ac00d8223006e41fc0348057005501a600d822306aa56bc3c486f30f81015e236883300fe0d0201bc01f0086009c27580050056286cb47803708d213dc54c8a9715362f247b88d771d82292c129931121d60d8c1b381811cb20e2c1c882a50516540c3bd86ad13be01e453b4043803606d201bd68f0242225c44a84eb08d213dc54c8a9717923dc46bb8ec11496094c988836306ce0f248bc81811cb20e2c152950313b900ae00d8223000a22240bc88d4804f006c0b4401f8036088c0a5401b800a006c01d8027003e224c12e8133008600ac01b83ed062a0f5201bc02b004e001400f8893026609744db801b03520a740df83cc8057010c0028889004e007c449825d063a168400d80370076015c01583ed078500ae00d801f004e0014449803704ba222418e85a10086015c0d482bd018a03f401593a480af20b42f340438036001400f889304ba22240138133219a010c2c780b28087009c002801f1126006c0de401f804e006c002888900d20b5c00f8027000a222402b8043105e01b412e831d0b42179a036c06d2a5901a600d8027136e04c414e81bf03860a6c3b2923b045a08bcad7826d173e1c0c14484150329010e02b801f004e0374021806d1be5015e01389b7003604c414d800511121c3c3a083bf0e6212cc7369342804f006c01d8005004e224c44684eb04ba0dac02b806500d211ac1f684f915322a745e48f7117fe325466d91e5207a31ac1e8809526163b04a4b406980360014013889300ca09741b5805700761074034870d00dd01a600d8005004e224c032825d06d600ec02b84eb1be62d045a58f71192a341c27c928f08c23acc7da8b9d1bbd019612e878d2045015e00280271126006c1818287015600ec444805700ca027409785b480cb006c0558005004e224c1818287007611ac275962e80af20bc235888d1d622a6454d8bc9192a3f8c4c18eb311ba3ed451c8013291243a2009c311061a004c15a40278036007c02b8065004e0c8c3ab8df316823dc4034930b00ca006c01d8005003e015c01383230eae01a42358df31696341c5a08f71011204e403a84f880d3064418d4027803600ec0328057000a009c235806903de54b45a08091169501a60328027105e006c01d846b003e015c00288891be62d045a58f71192a116c6508d0709f200c43c6825d026a03440fa4031827200c2013c01f003600ec0328057000a12bc0c880271be62d045a58c951a0e01a401d8df316823254228846108ae0f1c054849b011638fa054c1a9032204b401d406580ae006c38780650eae02a43de8e6d235e23b4323406580ae006c11c907f04ae00140cf888f111600ec00f8c6b16822d2c7b88d0700ca13e498580a39cbe01d67f7956480cb007c00d8057047241fc12b8c6b16823dc45a18dfd192a20c40cf8005111e222c98580bd0076114c22e91e517da2a0472f8b4d1c7e019429e94b70afe1a0c70a406597c60cdc1b14057803600ec00f805700ca041411b8a990a023ac422882ea80cb006c01d8057003e00146f98b4116963dc45ff82371a0e0dac27e927d04ba089409c4057803600ec00f870f00ae095c19183810f8208dc3c48783235e2a6434c869b0a0211440ea405780ca006c387801f00760014444883101460dac2eb888b111e02a42288e6d08fa259c620899f26fa24546278ee5095225c409e816d07820b2c1798075006a015c5e48f711df247941b1817b01620922054c01b0679028e11b945880cb006c387801f007612440d482eb042605ec19e823704a62a645a08a1f0a0213f452f8b4e803f006c032801f18d62d2c683803b1d6202aa00fc01b035201c40028283015610a4444801f08f23fd41a1827f090204ec5dc8c5b095a5042048cc951a0e01a604884fa803f06a403896068037001400d89b7003e165c449825d0a3e10f200fc01b000a222400f889304ba04cc8668537006e028c054806907a2)))) (q (q (q (ReplayFast.packedGroup 6 0x19402b876f0ee60054034806f84b201b68f285ae80d31dac66b81f91e761e3c60f8161299d005600280570ee6009c00081b5002e019c8e98a9f196a2a6c5b48fe3195211b404388330dae005202bc005002e00040da805700cf00042ed802b800a00040da85ad004d005e0008179005607e400b809f15420d340874017800a005c3b9876f000206d401581f902ca009c8588f0b160613942748c952185005e002801b000206d401581f902ca335c0bc802708da021c3d4809316062c3427583df1ee2325476b8e191d66260c19788dd2aca28d400b83648057001400081b5004e11b468c8b0d1a0e019c6c8802a80cf001400081b5004e34645868d07160632545ff846d010e4dfc4c18c311e16237427483fb16f2196405c402b800222ac0da802706a6006a013c02b004d015e2758234804f00040bc8027008b07e44544027804e00140008179080e06d4104809f1f322f9c7cd8947129212c2013c005004e00040bc84070089014605f8004808b00140908001036a13ac04387a716062c345ff8a2d0b12081c2e94027804e00ae000802b0369009e002800102de22ac00d8087080e1aac46a87ad26fe07e41048b03160e2c144ab8bff192a38744c188d7004e2b742e986a5026e2404676899d0e2a1e82013c0050002021c3d68b03192a260c5838e0517fe2c143eb801d106a1fcc3fa87f7026e184408e85d2803b155c8e386090ade152200ac93f16c64712000c0050002021c67c8057000a0004013833919222c3476b8b03192a2ffc043882d10422054217801d04822aac8fd85bb098a162c28d81ab002a00640f5401d800a32445818bff054d0006013806d008a000405382fe80030014022801b00a2009c043801d143600043d38b0d160e3b5c66d88c500de0ccc19a8f170d8603944794001800a006c02880451436009c00e806d000223145a08b4b17923dc45ff8ed713961314298806900ea019c98885e080eb00143b9876f010e23cca428073830219da034c0050036292c3b98a1b0f921f1c19a85590a060d840398ab105f601d2000c0050ee61dbc3ba801b00a2011450d8027003a01b440c882500d21f2c78b8a83158e2aac5ad890b00f2131429885b3066600045348a1f1bbe297c7f7407995aa2b4451189e11496377a034c01b00d2011203ac27b073501ce00287730ede1dd404390c511e629dc55986770a96145c4e88be280df001400d8a1b010e3b5c53189cb06c20bf41828307073a045488e404580da01440138155008a2c0c5ff85310b4201bc1d08245026a22ec667863b0c721e4c2aa855317220bcc23b916880df009c172801b008a2c0c5ff8bc929122c1c66d8f7100a20a9c03788c5111e4c2c3b0801a80df009c172801b008a2c0c5ff85310ab60a9c5868ed71ee22f2403680511032209405a80e51e2d01b60028051009f20c40274069a1d629645308ceb1442093c13d827915190146002802704e2413424680870f5e2c0c5e48bff192a5224028842f013e289449b8fdd12fe14a4149806396e62d32028c0050036009c138904d010e1ebc5818bff098a2f24a448a4b160e336c5868a2d1ee216ec2f4851500a2018c8b188c719ee07f48ca8fb50ad62f8c08d82e080c700140138271209a021c3d78b031792522464a8bff0b76123409a88bb199e3b047ee897f0a52210c5a68b7312c10146002801b004e09c482680870f5e2c0c5ff84c50a2217a42dd8775126e0a9c32c855b245e018c40b805080c700140439243221a037c2134027804e11b4692800500ae009c417882d003619a468c86d7048220ec03191bf2b8d018e122809f026a22ec0e585ef04d9009e013802b858e0012013c00500ae006c3348087004e018c034802b021901a60028775191a2224449888b0fe6560c3ea806908f62f142438c3d135d01a60028191013e0cac0f18d71177223bc61e87d312c60e92031c0050f5e2c0c5838c9519b6260c22488c70fae02ea02bc04f0009009e0228b0d1a0e3cac0228b0719b6231c40b8823004e2cdc41f8005010e16ea013c005010e1dd468c8e4f191d006e013801b099605dc76340459922001200dc0050036021c01381b50f5e2c0c5868b07160a2ffc76b8cdb16d2018c237882f217224fc03288c10ff6015c02283a102722d8403480730b9d01a6002846f010e0d22022c005010e1ebc5828b6924be11bc4a08b071c3a2c3476b8b0100fe01140f285831de243140f989a9127a26ac3b7856b12ba29fa02bc005036a021c3d78b0719b620bc4608b0516d211bc49f87fb161a3b5c03290b916062ffc5e480570742222c3e59489098a173c00a88f280af00143fd8b0d1dae11bc032882f160e3874043807f1de2431402b91d90b01018e013817700c50196002808700ce597a031c005209a190c0da405790621762022c00519222c145b48b071c3a2c3476b808700fe20cc86281f32636079492f8d3e804f0014163801b804e006c19c4027800a0b2401340438f5e0012015c2c90009009e002801b004e021c0158999192500ae04f828709a2038a013c00500e20a1c0e9847b178a121c3c08967068621dc62d8c1b074a036200dc005003600ac0218027014e06d46fa82fe80870014015801b008606d40228057112637d41224057800a06d404387af160e336c7028b0d145a559c460882d102a0e8409087750c46) (ReplayFast.packedGroup 6 0x222491590dd0e921a7c0e193c6804f000444988c716822d2c5e48d0700b9007600081a90262064408740158076000600e80270002059c0224001800a005467d8001004e1e7c00e8133053600540d8802b05fe08bc41889ef15b6141c4658d6316822464645402b800a007401381b100021e7c2cb80871d3a3712013c00500020074043802d0056059c2858ec7099a358c25c8445088e4c8c01387a50ed63c044d0889d12e9009e0028027005a0074000802b02ce00541e7883300fe021c2ec40138cee2bfc51c8b632386004a016c027003a00540158167005a3b8401e82091e9100f600280870002007401581670a1600540138ec7082a1264223844519061dac3d38b0317fe00b41538ee1160a2da45838e1d161a3b5c995868108de01fc41985e31dda2b741cb80cd028100b600280870002007401581670a1600540138ec7082a1264223844519061dac3d38b071c3a2c3476b842b08de028403f88330bc63bb456e83971e42280c489402b800a009c67d8014804f007401381b100560b94449803d000a007401381b100560b944498087005a1dac01bcc8d000900b60168036807b06c44ab94ff012d00b600e8001046208bc5c889ef20dd00ae002801d0362021c6e3801d0002015409881550b8a0dfc72e89ef095600b2013c005003a015400a808700fe009c0b38ec70a1611444f7849b095212ac256802b006e1dac3d38b03161a17647b88bff1dae328440f8111072e06b42e3403780020b32016c00103b202b46c98007009603f4089402b803a059c000813105d1009e002804f0029007600282c7002b000400a8271003a1e7c0998ec7139e142c20a8968803b00140008015067209c4043801d004e41340168b4116923dc464a8cb50f4a1dac3b8802b006e0a5c007800513063acc4bf854311ba236c57f8b7d146e0acc1af83310b9500de138829b045a08bc0cd847f0226096c282402b800a021c0008015067209c4013802d169232d43d2876b01ce1324282847f08e608bc015402d802a009ca4d8e2b0039009e0028001002a0ce413880870a1611fc3d7849b0b764dfc581855b0aae15dc5e48961049e53845be401d802a09c452780050002005419c80870f5e2c0c64a8bff179204c49bf8983049e1964253850880370b04073817902260a5c15c8099119a52b40ce8327101e012200bc6110c4628ea00ac0051a52005c010801b003a0052010c1790089007600280871b8a34243d7838f1599006e0028015002e0a1c02280010266021c68487af09c6139c5868b071a0e336c280916308a2117c71f88cb22ca027c122832d01f60ae401083f0802f005c3b580150002009c0bc801b079e00740bc8001079e3c3402889a112ce2f1200ec005010e1ebc5818b0d17fe3254683956d0a024a9c3ff8b570039006e0028015002e1dc43b68005010e1ebc5818b0d1792341c52591ff0a0213f457f801a804f1bfc002401b88aa29ba00bc005010e005400d81790002005c1e787ad16062c345ff8c951a0e55b428084fd08a211542718d51169a00747868050803b036c4c14017800a021c00a80170f4e2c0c5ff8659000a021c3d38b031792093c76c8a4b17fe3dc40008367098a4dd43f0824a803758a40024017800a021c00b876d0ee2009c3d78b03161a2f2464a8d07000a0054649834b0ed6000400d847b178a007468d822f01ce00ae13585a504d1007600a8451178a13ec24d84e71bbe0072013c0050dfe0052010c09f050e10b4195805b0c2900760398252802f001404387a71606325400b8015003600140438c9b0f4d006e1438e570412295463a8325010a112c8188050802f00143788015800a000404381310322005445d801d1c320cbc56687ae802b001400080150ed6007c043876d0ee2005c3d78b0317922ffc64a91ff15fe2d54294801b0d55007e0c88131053608b41178394803700140438dc50bfa16ea00bc191000204c400b801f0042119a00bc005002e00040988191047e091c03d8071002a1dc43b680870f5e2c0c5868b07192a3b5c6838e051c3a13ec013809f065a0c9c15f8bc5177237e403083430fa6260c31287e70956006a013c0050002021c2db80fb00be07c48ac84371d12372429e803d15ba18348b24017800a06440008131047e01ec03880150ee21db4043845108be115400b8159064a0cb43e98d710336027c3ea8d1b0f0202bc11987af26fe44345818bc9192a260c249895b094e46dca3f824c802b00140c880010262021c00a88bb1c320cbc00e8005159a1eb200ec8bb032204c4016823f0ebe00dc15f4015800a0054043921c803700140c8809f064e2ee43e987d5065a2f1424d80010262021c00d843703da05ec0c0903500662d341c98cf501a61c6c2d8401b800a000404384f301ee2a3c4fe935e802f0644038815f00f90056002845508be114404380150f5a2c0c5838bff19b6006c4658017191a1fcc44582030989006e0c88001026222ac70c8ccf10a248546b88294802f001404387ad160e336c5868d0716063dc45a784fc802b00140c880010262021c03d8071047e05643d687d3064a0cb45818b070faa10b46b882e303362f245ff8c951c0a16dc1ea823302be1e044bf8983221a205c00e8a8122ca2d3471f90352d110006002801b000206d4013846d002e00ac03391d315322a6c7b88c951952)) (q (ReplayFast.packedGroup 6 0x298427e8a21258a390200dc001115605bc0988e190352026c91e832d0052185a009c005000200540048027003613ac0db81a9092205e4196829f00263d7427b4013800a000400a8009003606dc248802702f206a419680131c0e1d240158253053e13ac3ba81211a9208642048a89086206647ad8a26805700540028001001206dc0d4877514322f246bb8b0303321e9c0d2820e8037004c0008027018d004e002948b01d22c0c5e48bff192a094ca4484c5054e25fc4c18ccb0d1a3e744b0806311cd00260138c930002005400280270056002402e801b01560284419846b0dd2014c54c8a9b153e32547f18b69196a3acc92f893f2636004c3d24053802a001400080270056002402e801b01560284419846b005a039c374816b041a13e494684e300a6044c08082970192019403086bd274609bc1338d1b088e0522032c015000a20cc23586e90f4a3c7c5838b051c0a2da400b925f1c7d0186002876b0eda1dc4757894116ce3254643897c80a70004073828902c60bba00dc00101ce00240d4805305b2006a02ec001002a00140158027014202ac8588b0d1a0e14040028001002a02ac05090b1161a341c0188b031792114402983f104a606fc18c4053800206a422c40319d620052004c00102d622ac0988e19068a0d0c14485cd00123c941ac402b802a0004055802702d601145868d07006200ac8e981a901f208246498015000200140228b0d1a0e474c0d48a2d0eea06640d28c2d09d604845838e1d1c0a2c0c64a8eb309f6005c2288053027e08442538227249225f435292b280b700143748b0516d22c1c70e94b88063009c0188c9280a7001400a80010dd2188c23084571c7e29dc5008037002e144c2c1857b007214e40dd40178c464e6400b4037904e1512018c001000a00543ba80ab008a2c34516802b09d648245838e050242188c87b8d0713962c0c64a8eb309f6118422b8e3f14a6397c19f88970746200c308402b808a2c346838027002a00040558eb106b5009e00a80050056224c4638b49196a2d2c683879b004d00ae000801500b600ac04e8027026200c4016876502121c1c1098ef9037e09b41f28495082a105c13782650d2e08b46054031802a001402d8031004e082c3c54031800200ac04e803100a600dc025c3a916ee012a029c005002a00ac013803700a638ac5a58b491a0e32d43cd40538002001404e813106e60a0c029800906b20304417876b0f2e45d41218889142d00de00a8031005601145868d0700ba3cac01b405d802a3ac401340378002027403880ea80630054000802b013a009c01880e700b600b402e80370d9e35041098ef91a3612540df8265082e0a341168765001a149c01940378002005400280270062016c015809d0b9a224c4638b4b00ba20bc2358b4316d2328485c8941006e497c49f88db00271db43b8801280bb0004015809d0b9a00b4073828708820a5c08482b91a36026202dc015004e032c02240318002001400a802b013a009c018805b0f561e1c3b58009270a48da004c00102620dcc141835900120a7202dc0150056009c5868b071a0e336c7588e2b00a70004143809d0262014a018c045160e336c018805b118100c600a8027008a2c0c64a898311ba3acc5868d071792223c44580310f9613ec22b94891bbd016e00a8027008a2c0c64a898311ba3acc5868d0717fe205449884fb186213a41904055800200b40a2828907ce30ec23c8ff5187a4cba024c89f1fe900b60008193005900ae0028df5004f000400a80490e220274015802701560154022804b00b6224c2a388c716822d2c7b88bff192a341c4c1928d09f2138c2a0405b80021c4404e813100ae1d943ce819328463be473681bf051e09b413382650d2e12a42cd8569116e20441e0404b80020f9c025802d1df1015e000813114c90156000801500921c4404e802b004e2c0c5868b071ee232546838cdb118e4f847b38893111604e4548805502621d94340804b28461144736875909f2126c2e04055800202ac00a80a309f9014627e845d09ca29da024c005002a0004055802b18d62d2465a8b431bfa2d045ff88310b6e009c01e86d1008a01241f681d1009f09b401a85d2809300040158c6b169232d4022883116822ffc5a18dfd007a1b3c01381310eca012c024876b053629941168288809700040c9867907ce3cf42de4049800a00ac6358b49196a20c45a08bff168637f401e86d1167e375464a8f711306012444785a28093012c2bb804880973a342a44049800a000405586dd0da22bfc5aa94a6808b522c002403d800a52dc3d287710ba500ae00a8001000a009c0d48491284600ac3888213005a1dd401d8893024213ac515403b800206442b08b1504d900ae0008005004e06a424894230b6e14bc44988c7169628b401d86cf005500ee0008005002a084c10881a5005a1dd40cc402d8002063c99582972ca500ae00280270b6e371c29740278002001405580270056073c01688cb19be2d042fe8704805b000400280ab004e00ac0e788931116223c4448711104a1b0c01682051e22268c24d876b03d2338a016c0151a4e0c2454c84fd0a02114c1828ddf093e57a2015c005000220c46358cdf19ee2d043b687710dba2f247b885be804f00540028001015619a40d48491004e064400e85b70e22073c10982111762) (ReplayFast.packedGroup 6 0x132006c001004e05bc00381a90922006c1958b15007635c49364007800a00040048007001e00445e48f71001a06dc0188a9f196a4b443d792d50da619dc4fc8d610455003600a8001002200240078027001a08240038165083a31b2008c015000a003c0038a9916061e6a007c00d000e0024013800f00622a6418481e6801f00140008015004e0034104800702ca0074a45877501d22c0c5868bc917fe325451682532622522415384c512fe332c349801912c2047496f8b78801b001400a8001000e42c45818b0d1792341c1298031001a3cac9478585246e13f46c484e3029900360028015000e42c45818bc9049e2c346838c95001a127c25384fb12fe002a006c005002a001c8588b0317fe0a9c5e48253049e2c145b48b071c0a2c3468386e9004e00341fa84610312104427d8941104e206c01b8a8317da2a4459a84f3113209dc366400d800a00540008027115605bc00390b116062f24127821517fe0a9c1298b0516d22c3468386e9002613ec0088131013648f47208e19053610e4061932b127e00343408037001e27d40c54011800a0054000800721622c3468384fb16062ffc1538bc904a62c145b484e92aca29c401b8b5b099e016c00892b8802700545ff82a7192a001c22b8ddf16fe002c4bf865912c1002e00a8451004e05bc0818008800f0004013802f17fe001c04e87110412053a003c015000a0004004802f1792094c1278bff1ee2001c01f80270026002c014802b00a601741fc83f709c60cc4110821d09ee2f845368a97153e33ac65a8da90ae2541c2a4405d802a00140298009005e2f241298f71000e00fc0138013001600a4015805d07ea0a840c2835d066629b402f8a45149a3f8c6ea8cb5153615c427b96450aee1db4b25405f861a0c2c40f806b1c15017600a8001005e2f24129800700260174273815314ed01760028015000e00fc029805f1cbe225c0138013001600a440f90e90056002427b8a9715362a7c6758fe3196a15c402e830d1f7a478c15185d480bf00040178bc904a6004c4fa8a130402144400c818a805f00040058027005e08147c88f74805f005400280070056002454c84f709c6009c009800b00524a345818a47007e15c4029802f1432287c52f805d05420d741998387061a0c2c40f806b00ee382a02ece3f14e243a472f8b5b103e225c29d890f15c900be0028053160615c4003803f004e004c0058029049e094c0178189030a01741688a6d1cbe087c6e4405d800a0024129802f0312009c0098007001600a41508053160615c4523803f00560c34185881f0af2397c85b8dc8805f0054029800700562a6427b84e3007e009c009800b005243a40174053804e004c003800b005214ac004402f802a0014000802f00a6001c0158a9909ee138c0138013001600a49468a7713ee094c5818571148e017436e92b91e0a01dc185405d802a0004002800b1cda259c127800700562a6427b84e3004e004c014928d1606299c85b87a72c8a02dc3b5811905aa22241ce4053802a000400280130056001c54c84f7049e0854129817b09c6009c0058029251a2c0c533803f04261b3c93090b70f2e259405b89a32c922224677839d0faa43a201fc009054e41f4875402f800a00540008b030ae2001c0158009153213dc27180270026002c014928d148e017c14480af26a2207c0178a1f15a2297c153949905fa0cea017c01500020a2409280af09c6093cb2282150e36056c7b081fb1c0e19fa014c001092200a2015c015000200140058009000e004c01384510052114c22e803f005e02f40158bc91ee22ffc127825302f6084c36792610e362f8405b872b06ba138c10e830505f237ac0308dfd290e2c142b8402b802a009c009800b08a200fc017800700520024533802b09c60cc40298253143a287c3928ad114be0a9c1ae8bfb05f20e641cd81191a6100be000871104124f949a78213005e167a015c005002a009c009800700161144014845d08a600ac53b4053802a00140008b030ae2009c00980070016114401480bd007e11740bd82130d9e42dca838052807f00540008005004e004c003800b08a200a422e800900be027414480af007e138c198805d17923dc45ff824f04a60d7411082a3060a0be403094870be615c2030c00500021b742888deb0a922afc4e58da880bb000400a8007001200fc19884e3051202bc0138013001611440148a6700ba287c5688a5f054e0d745fd82a305f2357a02ec015000a000404e8b030ae2001c01f84e30936017c013801300161144014845d049e094c110950700a61b3c7884053802a00145818ab714ce117422980090f4e160c2be8603060100fe00a8001013a009c009800700161144014845d08a629dc6c4803f179208040a38252807f000400a8005004e004c003800b08a200a422e845314ee0274015cb03208500a600081a902f2381c19583ef265618b40df81c105e9002e00a8005000200240038013004e31b454c8b03254e140427e87af0f564b54228846309ce1b3c3b5877114ee410c57f809d04123cd414c86810b3a172497340078002004c013800902de22ac0988ccf003600a401f8919122a01341798151000e002c07e4029802a0024014836880370004248801a805300540048013004e22ac0b781311c320cbc22884630036114c18483631532))) (q (q (ReplayFast.packedGroup 6 0x33ac54c8f710da21b743d5876f0cee3724006806d002a13ac08d806b059e35bc7f28311066251b2006c01509d620ac40f8e5f066a40f48f284dd1375002600a80050006000402186cf015606a4010866922c6232c3d5876f0ee6002412284c28013001436e8632800f000c0028001026a010c36780070f3e0a6c00582150012003412787ab143e1a9c5688cdb0a621314635871d03ad003600180010f3e0e3404780568013000c000913d037e04d43cf829b0352124404d94030425001e00280150006000402186cf117604d405587ab0ed61dbc3b98007001600243348245083e18f2004c0050dba2bfcb1580088017000c2ed4009802a14042968050800f000c00a8001015606a424880210cd200ec1094003802a00040048b0d1a0e2c0c64a8003001a001c0058f2b002600444bf870716ee255c99582311ce9002e01380030412001c0b7852f00160f3a004c04500221b3c0044011802a000401380030412027400383d9005a00341098ef91a8212540df841504da537c1e640098002001400a8011001200340228013004e000c104809d000e0f6423583cf02de1e94606876d0ee2006c00080150012004c013800700060f3c0b78209013a0f6400680171d5d00460008005001a011400980270006082404e800707b2207441480110da61b7c7b5892f0b16143c4c18abd0a9100460008005002a003402280270006082404e800707b211ac1e7816f00121e943b687710022006e27184f915323dc45ce4011800200540048013004e001c00183cf02de082404e83d9001a004400bc4e7251e2a6454b8f71192a33ac263806f066a047c6b740118026003475794410021004e0008003013a001c02540118002000c0138209013a001c1ec83cf02de003440e83c90011000e00a8011001a000c235801309c613e454f8d07196a005a009c01b00262c3200dc0170027341c0094017800a003400188330dd22afc56a803c802700540048003001a11ac27c8011251e20cc5318ca1207a004c0358f62802740f49588f3280230014001800d0dd2004c008876b0f4a00240098027115605bc0988e19065e2b32009c005002a0034001846b0dd21dd490e4011800204c401388ab02de333c70c8007001248ec14d829d07fa48540df88fc8017001400a800d08d63312001c015000a0034374800319720014000800b09363fd4013817903520034003802d0c5630ec0e181bf03824e8c13684031e323fda005c0030026002a007c00103520042005c005001e1dc400540138002009c0bc81a9000e04040908441005a09b407081bf18763fd411783ea801f001400081a9000e002c3b58775001e0f9c02483e8801f001400a800b0eda1dd4001800d0dd2004c2638b8b170e2e146838ad116d24a3c0078eaf002e250449d803716c1005e00a8001000a009c0bc8441024a001c016800d04aa39f40e1828d2746099a009c009001a225419a80131d5e260c5c58a6321d5004e00a84e70a1a4a3a005c005002a000400181a9001a1ba400387a5161a341c795800b002301541f38f3d07d2060c7b0400b802a001400686e90f4a2c34683928f160e38145818c951d66260c00b82f6800700140008007004e05e4455801b001a1ba400587a5160a2da45838e051606325400480030d4a14e4009802b0022126c7fa80a9078d00ae2ab91c70c11006e000809b247a09b2009c001004e22ac0bc81a9001a001c0048f3d062e30f426083891ae211e42b089b11876113461b4011800a005433a86e9130625fc46e896116f22dec1fd803708ae215a001c005002a000400686e900161e945868a2d16062ffc0d48007001e026c1f285610202000c24d84e51fea0a2c0d28c3a801f001c0274003800a002c00686e90f4a000c58185770e09002e00280070ed61dd400f40038002001400a800d0dd21e945828b69160e38747028b0d145a2c0c64a8007001e00d429e826d0c16184404d85571a8e3914005800304ea1fcc3fd893e8007001429e8003001a1ba4003857d0af600e401b8285142608a2007c005001a1ba43d281c7160500360068007001e004400c8013002a00140008007004e003c00c8011005a0024006809d0e2208242a38ef904260ebc7cd81c3037e39b43b5826d0ad208bc1dd88a301020f5a00cc001005a113c05283a907ce100c93085bd09de1eea009c0050012004c3b6877100323dc45ff903d0036047c2ff85230a91006e00280150012004c3b6877100323dc464a8983005225fc5ff801b09c60cc44ad86f9112e17f413a8548805335e447294e48037001400a8019192a25fc009876d0036140454b8a9f19d632d48218b7d14ee172c2738aea803700540028001001200647b8903d00261dc405e8453294a29dc29e82cf1402410c0dc80471619006600a800515322c0c94692a70a02410c2318a768027001400a80091f361eac231845316062c345838f71192a341c702903d12fe4a9ca528ddf0a7a047c5bf860b0c4615dc4b040118002001c016844f001a009c0d4849102f2508c61d832b265606fc31682f4801f00143ba800d000a4e4400a400d801e00347b88009004e22ac0b7813106a1003600a8045161a341c0078009001a13f429684e50a69003e00a80050002003401388ab02de001c54c8b03008a04c40168765199e1c2428087ab08a21dac10989a50c5a) (ReplayFast.packedGroup 5 0x336c004806f1792093c10a80b8802b005c635801480133dc4054808700360024029805b00e2006200dc0a90146002a004c04d001201440b78175021e01941364009805e2d3c01540078012001a00cc0b500fd001e0038019009e01cc00b801b00a601c421d805d0a1e05eca3a84c4803301bc054801900a601c404c80b300c201ec05b80c501050066054802318d62d045a58bc91ee2341c81e80b1005200641278b9d1fde3bec00840298152008c6358b4b1a0e02c45a08f71207a47946508c9517fe20c40218045007e25fc4c18055006e028467a802913762d34167806b038900de02280a912b21c8c4ae85490aea144c95d80371c3d015638f809e8047010c022803f0d9e01bc00a8011013e1c7c390824f14422e244bf80ae802b019c037805100f6015400a806500450056033806f013a0f3402c808f00bd000e20e80148003000400185d10029033600183e08083000c00080408197000400a800309fd032600080030779031e00a8001000613c2061c0030f1d02ce0008003016503062c28014817f0004001838c800b4b4400240bd8dae001205dc0011fed02e6001843e816f000c0008418816b0004001841e81634a3400a40af8002000c7a640ad80060fca055c001289102a600080aa814f150c00240a580020f9a051c669002902868278004813f000c967409d8002594a04dc001287d026600080030785025e0018aa0812b000c9b240938002000c1a74091a51e0052047c00300024cb2045c0031491022691b8014810f3cac00a4085a3a60052041c00320290206858800480ff00047dd407d8006155203dc00319ad01e600188ba80ef00044954075800206fa039c001092101c6000871080df000c3cf406d800644f2034ccd90009019e001813280cb0004041406380020a22030c3ed0029017e0008ef880bb0004109405b8002027202bc0030c7901560018f8a80a7000c1224051800607e2027c001035101360018134809704fc00a40498dd20012023c6d30009011636e8004807f1b44002403d8ee6001201dc4e3002900e600081c0806f117400a403588d60052017c501002900ae27e8014804f1eb40024021800618ea00dc0050002000c00481a90922005c02187ab0d9e1b4436e8213259e05ec38e82531d7e14c200bc001000612440d481330d81003600192cf0efe144457c8afd154612f45a08f7117fe325481e82f10a91002600a80050002000c05580071e562a6454e8c9519b6010c004800d013a00443b7877315e21a1400b89830f1d005e00a83ed0cd2004e00183d080231eac002400d80020054002800701563cac54e8cdb0012010c54d8fe3152e)) (q (ReplayFast.packedGroup 4 0x37cc5a18b69168232540058049004e20b4016806f12fe029c4ab800d0d5e24fc03b804a8027004c073802d00de019c14d809b017e0a7411780391a36100c05d82c30d2e00ca009c0e700de018c11680ab0129002e0338b0719b6002c6f9801180a6016c06383cd00ea0102005cb0719b6039c6f980b2800b002400180070016010c0088005008e027c390871d011a14c2005cb0d160e341c66d80c10122009401d802a8013000c00380090026020402880670015004e0048003012601bc033807b00a2008400380810166031404b80fc80132c0c5ff80088017016c04583cc8013000c037806700f6014407f80208007001c001804d00f2002400580810022014c02d876b00ae01f41e680a30199002e5838cdb1be6232c029805b105e02b2004c00b0007000c5868d07010d000e00380030012024a001c0070102014c0048013002a000c0b240158026021c54c8f7121d62f2454b8d77192a001c004808100b6030c7609489000e47ec7f791e506c6131c01e80ca8027001c0048081002605e40428a99192a00544bf8957002e1b3c0348026802f001c040805b00a602d42ce4015800e020402d80c2801302f4ae38b4b1a0e0222003c00716062c346838b0719b600240548019002e005403880b3018e035405b4019800e2c0c5868d07160e) (q (ReplayFast.packedGroup 2 0x1bc002807900da001c064801f014a000406b8c6a800f000c002806700de0a6c10a8007049e2f2454c8b0300620204029801c800b000c0338009000a004c0088009000e000c0028df316862da45a08bff00160124013882d001a00d449f86af0b7214c438e809e801b000c002800f0012001c00180050026) (ReplayFast.packedGroup 0 0x6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700048 : (runProg 6 (evenMask 217) (s700048,get4 s700048 0) p700048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  intro h6 h16 h24 h30 h40 h46 h63 h64 h80 h95 h116 h118 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u127 := (R Z3916 u63 63)
  have good : Claims4 f s700048 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u49 Z2589 49),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z605,Z3428,Z605,Z605⟩,(R u89 Z1277 89),Z1993⟩,⟨⟨Z165,(R u118 Z2783 118),Z165,Z165⟩,⟨Z744,Z3575,Z744,Z744⟩,Z1432,Z2117⟩,⟨⟨Z300,Z2999,Z300,Z300⟩,⟨Z998,Z3758,Z998,Z998⟩,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z2261⟩,⟨⟨Z472,(R (R (R Z3183 u30 30) u46 46) u54 54),Z472,Z472⟩,⟨(R u118 Z1140 118),Z3874,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R Z1843 u40 40),Z2410⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2639,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z628,Z3456,Z628,Z628⟩,(R u89 Z1321 89),Z2014⟩,⟨⟨Z187,Z2817,Z187,Z187⟩,⟨Z894,Z3619,Z894,Z894⟩,(R u25 Z1460 25),(R u105 Z2153 105)⟩,⟨⟨Z320,(R u127 Z3042 127),Z320,Z320⟩,⟨Z1032,Z3786,Z1032,Z1032⟩,Z1750,(R u41 Z2289 41)⟩,⟨⟨(R Z509 u73 73),(R (R u127 (R Z3260 u95 95) 127) u128 128),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R Z1173 u24 24),Z3908,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1871,Z2430⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u49 Z2694 49),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z667 u73 73),Z3505,(R Z667 u73 73),(R Z667 u73 73)⟩,Z1366,Z2057⟩,⟨⟨(R u65 Z225 65),(R (R (R Z2861 u40 40) u54 54) u64 64),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z925,Z3663,Z925,Z925⟩,Z1536,(R u105 Z2207 105)⟩,⟨⟨Z345,(R Z3078 u64 64),Z345,Z345⟩,⟨(R Z1068 u17 17),Z3827,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1774,Z2357⟩,⟨⟨Z544,Z3332,Z544,Z544⟩,(R Z1200 u95 95),Z1913,(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨⟨Z146,(R u118 Z2764 118),Z146,Z146⟩,⟨Z716,Z3533,Z716,Z716⟩,Z1407,Z2073⟩,⟨⟨Z284,Z2962,Z284,Z284⟩,⟨Z967,Z3688,Z967,Z967⟩,Z1552,Z2236⟩,⟨⟨Z385,(R (R Z3131 u57 57) u63 63),Z385,Z385⟩,⟨(R (R (R Z1118 u6 6) u24 24) u54 54),Z3855,(R (R (R Z1118 u6 6) u24 24) u54 54),(R (R (R Z1118 u6 6) u24 24) u54 54)⟩,Z1810,Z2376⟩,⟨⟨Z579,Z3370,Z579,Z579⟩,Z1243,Z1957,(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2613 113),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z612 u80 80),Z3436,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u25 Z1291 25),(R Z1998 u40 40)⟩,⟨⟨Z175,Z2787,Z175,Z175⟩,⟨(R Z748 u16 16),Z3581,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1436,(R u41 Z2125 41)⟩,⟨⟨Z305,Z3019,Z305,Z305⟩,⟨Z1009,Z3762,Z1009,Z1009⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2265⟩,⟨⟨Z478,(R u118 Z3192 118),Z478,Z478⟩,⟨Z1160,Z3878,Z1160,Z1160⟩,Z1848,(R u127 Z2414 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2643,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z643 u9 9),Z3464,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1340,Z2018⟩,⟨⟨Z191,(R u127 Z2821 127),Z191,Z191⟩,⟨Z898,Z3637,Z898,Z898⟩,(R u89 Z1478 89),(R u41 Z2172 41)⟩,⟨⟨Z330,(R Z3049 u121 121),Z330,Z330⟩,⟨(R Z1039 u116 116),Z3792,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1754,(R Z2300 u46 46)⟩,⟨⟨Z518,Z3317,Z518,Z518⟩,⟨Z1178,Z3914,Z1178,Z1178⟩,Z1879,(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z2705 u54 54),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z692 u6 6) u16 16) u30 30),Z3510,(R (R (R Z692 u6 6) u16 16) u30 30),(R (R (R Z692 u6 6) u16 16) u30 30)⟩,(R u89 Z1381 89),Z2061⟩,⟨⟨(R u65 Z232 65),(R (R (R Z2865 u24 24) u40 40) u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z934 u81 81),Z3670,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1540,(R u105 Z2211 105)⟩,⟨⟨Z349,Z3094,Z349,Z349⟩,⟨Z1076,Z3831,Z1076,Z1076⟩,Z1785,Z2364⟩,⟨⟨Z548,Z3337,Z548,Z548⟩,Z1231,(R Z1923 u97 97),(R u49 Z2495 49)⟩⟩,⟨⟨⟨Z150,(R u118 Z2771 118),Z150,Z150⟩,⟨(R Z720 u80 80),Z3540,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1411,Z2077⟩,⟨⟨Z288,(R Z2971 u57 57),Z288,Z288⟩,⟨Z971,Z3703,Z971,Z971⟩,Z1559,Z2240⟩,⟨⟨Z392,Z3139,Z392,Z392⟩,⟨(R u118 Z1125 118),Z3860,(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R Z1817 u97 97),Z2381⟩,⟨⟨(R Z586 u16 16),Z3393,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1247,Z1963,(R u118 (R u113 Z2555 113) 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u113 Z2617 113),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z616 u80 80),Z3445,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u25 Z1298 25),(R Z2002 u40 40)⟩,⟨⟨Z179,Z2794,Z179,Z179⟩,⟨Z765,Z3610,Z765,Z765⟩,Z1440,(R u105 Z2145 105)⟩,⟨⟨Z309,(R Z3023 u57 57),Z309,Z309⟩,⟨(R Z1014 u24 24),Z3767,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1723,Z2269⟩,⟨⟨Z497,(R u118 Z3204 118),Z497,Z497⟩,⟨Z1164,Z3896,Z1164,Z1164⟩,Z1859,(R u127 Z2418 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2647,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z648,Z3489,Z648,Z648⟩,(R u25 Z1344 25),Z2022⟩,⟨⟨(R u1 Z205 1),(R u127 Z2828 127),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z906 u17 17),Z3649,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u89 Z1491 89),(R u41 Z2183 41)⟩,⟨⟨Z334,Z3067,Z334,Z334⟩,⟨Z1044,Z3800,Z1044,Z1044⟩,(R Z1759 u97 97),(R u105 Z2309 105)⟩,⟨⟨Z522,Z3321,Z522,Z522⟩,Z1186,(R Z1896 u33 33),Z2462⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u118 (R u113 Z2714 113) 118),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z696 u6 6) u30 30) u46 46),Z3521,(R (R (R Z696 u6 6) u30 30) u46 46),(R (R (R Z696 u6 6) u30 30) u46 46)⟩,Z1394,Z2065⟩,⟨⟨(R u65 Z239 65),Z2876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z943,Z3675,Z943,Z943⟩,Z1544,Z2228⟩,⟨⟨(R (R (R Z375 u6 6) u16 16) u40 40),(R Z3102 u116 116),(R (R (R Z375 u6 6) u16 16) u40 40),(R (R (R Z375 u6 6) u16 16) u40 40)⟩,⟨Z1084,Z3845,Z1084,Z1084⟩,Z1796,Z2368⟩,⟨⟨(R Z559 u73 73),Z3343,(R Z559 u73 73),(R Z559 u73 73)⟩,Z1235,(R (R (R Z1947 u6 6) u40 40) u54 54),(R u113 Z2511 113)⟩⟩,⟨⟨⟨Z154,(R u118 Z2775 118),Z154,Z154⟩,⟨Z724,Z3555,Z724,Z724⟩,Z1418,(R u41 Z2085 41)⟩,⟨⟨Z292,Z2986,Z292,Z292⟩,⟨(R Z985 u81 81),Z3726,(R Z985 u81 81),(R Z985 u81 81)⟩,(R Z1576 u63 63),Z2247⟩,⟨⟨(R Z401 u80 80),(R u127 Z3146 127),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1129,Z3864,Z1129,Z1129⟩,Z1822,Z2387⟩,⟨⟨(R Z590 u16 16),Z3399,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1251,(R u118 Z1969 118),Z2575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2635,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z621,Z3451,Z621,Z621⟩,(R u89 Z1317 89),Z2009⟩,⟨⟨Z183,(R Z2809 u63 63),Z183,Z183⟩,⟨(R (R Z773 u80 80) u95 95),Z3615,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,Z1444,(R u105 Z2149 105)⟩,⟨⟨Z316,(R u127 Z3032 127),Z316,Z316⟩,⟨Z1020,Z3774,Z1020,Z1020⟩,Z1731,Z2273⟩,⟨⟨Z501,(R u127 Z3251 127),Z501,Z501⟩,⟨(R Z1169 u24 24),Z3902,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z1867 u116 116),(R u127 Z2425 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2652,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z658,Z3496,Z658,Z658⟩,(R u25 Z1354 25),Z2026⟩,⟨⟨(R u1 Z212 1),Z2832,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z921,Z3654,Z921,Z921⟩,Z1529,(R u105 Z2197 105)⟩,⟨⟨Z341,(R Z3074 u64 64),Z341,Z341⟩,⟨Z1052,Z3823,Z1052,Z1052⟩,Z1770,(R u105 Z2319 105)⟩,⟨⟨(R Z535 u9 9),Z3326,(R Z535 u9 9),(R Z535 u9 9)⟩,(R Z1196 u95 95),Z1901,(R Z2482 u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u113 Z2724 113),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z704,Z3527,Z704,Z704⟩,Z1402,Z2069⟩,⟨⟨Z277,Z2957,Z277,Z277⟩,⟨Z956,Z3682,Z956,Z956⟩,Z1548,Z2232⟩,⟨⟨(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40),Z3113,(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40),(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40)⟩,⟨(R Z1094 u81 81),Z3850,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1800,Z2372⟩,⟨⟨Z565,Z3351,Z565,Z565⟩,Z1239,(R u118 Z1953 118),(R u49 Z2525 49)⟩⟩,⟨⟨⟨Z158,(R u118 Z2779 118),Z158,Z158⟩,⟨Z739,Z3561,Z739,Z739⟩,Z1428,(R u105 Z2101 105)⟩,⟨⟨Z296,(R Z2993 u121 121),Z296,Z296⟩,⟨Z991,Z3752,Z991,Z991⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),Z2257⟩,⟨⟨(R Z405 u80 80),(R (R (R Z3179 u46 46) u54 54) u64 64),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u118 Z1134 118),Z3869,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z1838,Z2400⟩,⟨⟨Z595,Z3420,Z595,Z595⟩,(R u25 Z1261 25),Z1988,(R u49 Z2579 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u49 Z2591 49),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z606,Z3430,Z606,Z606⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z1994⟩,⟨⟨Z172,(R u118 Z2784 118),Z172,Z172⟩,⟨(R Z745 u16 16),Z3577,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1433,(R u41 Z2119 41)⟩,⟨⟨Z302,Z3007,Z302,Z302⟩,⟨Z1003,Z3759,Z1003,Z1003⟩,Z1643,Z2262⟩,⟨⟨Z473,(R (R (R (R Z3184 u30 30) u46 46) u54 54) u64 64),Z473,Z473⟩,⟨Z1142,Z3875,Z1142,Z1142⟩,(R Z1844 u40 40),(R u127 Z2411 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2640,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z632,Z3458,Z632,Z632⟩,(R u89 Z1322 89),Z2015⟩,⟨⟨Z188,(R u127 Z2818 127),Z188,Z188⟩,⟨Z895,Z3620,Z895,Z895⟩,(R u25 Z1464 25),Z2169⟩,⟨⟨Z326,(R u127 Z3043 127),Z326,Z326⟩,⟨Z1036,Z3787,Z1036,Z1036⟩,Z1751,(R u41 Z2293 41)⟩,⟨⟨(R Z510 u73 73),(R (R u127 (R Z3261 u95 95) 127) u128 128),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1174,Z3909,Z1174,Z1174⟩,Z1873,Z2435⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u49 Z2698 49),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z669 u73 73),Z3506,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u89 Z1369 89),Z2058⟩,⟨⟨(R u65 Z226 65),(R (R (R Z2862 u24 24) u54 54) u64 64),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z926,Z3665,Z926,Z926⟩,Z1537,(R u105 Z2208 105)⟩,⟨⟨Z346,Z3081,Z346,Z346⟩,⟨Z1070,Z3828,Z1070,Z1070⟩,Z1775,Z2358⟩,⟨⟨Z545,Z3333,Z545,Z545⟩,Z1228,(R Z1918 u97 97),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨⟨Z147,(R u118 Z2768 118),Z147,Z147⟩,⟨Z717,Z3534,Z717,Z717⟩,Z1408,Z2074⟩,⟨⟨Z285,Z2964,Z285,Z285⟩,⟨Z968,Z3697,Z968,Z968⟩,Z1555,Z2237⟩,⟨⟨Z386,(R u127 Z3133 127),Z386,Z386⟩,⟨(R (R (R (R Z1119 u6 6) u24 24) u30 30) u54 54),Z3856,(R (R (R (R Z1119 u6 6) u24 24) u30 30) u54 54),(R (R (R (R Z1119 u6 6) u24 24) u30 30) u54 54)⟩,(R Z1813 u97 97),Z2377⟩,⟨⟨Z580,Z3384,Z580,Z580⟩,Z1244,(R u118 Z1958 118),(R Z2548 u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2614 113),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z613 u80 80),Z3437,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u25 Z1292 25),(R Z1999 u40 40)⟩,⟨⟨Z176,Z2790,Z176,Z176⟩,⟨(R Z749 u16 16),Z3585,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1437,(R u41 Z2126 41)⟩,⟨⟨Z306,(R (R Z3020 u57 57) u63 63),Z306,Z306⟩,⟨(R Z1010 u24 24),Z3763,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2266⟩,⟨⟨(R Z483 u9 9),(R u118 Z3193 118),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1161,Z3879,Z1161,Z1161⟩,Z1851,Z2415⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z644 u9 9),Z3465,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1341,Z2019⟩,⟨⟨Z192,(R u127 Z2822 127),Z192,Z192⟩,⟨Z899,Z3639,Z899,Z899⟩,(R u89 Z1479 89),(R u41 Z2174 41)⟩,⟨⟨Z331,Z3052,Z331,Z331⟩,⟨(R Z1040 u116 116),Z3793,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1755,(R u105 Z2303 105)⟩,⟨⟨Z519,Z3318,Z519,Z519⟩,⟨Z1180,Z3915,Z1180,Z1180⟩,Z1880,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u118 (R u113 Z2708 113) 118),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z693 u6 6) u16 16) u46 46),Z3512,(R (R (R Z693 u6 6) u16 16) u46 46),(R (R (R Z693 u6 6) u16 16) u46 46)⟩,(R u89 Z1382 89),Z2062⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z2866 u24 24) u40 40) u54 54) u64 64),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z936,Z3671,Z936,Z936⟩,Z1541,(R u105 Z2212 105)⟩,⟨⟨Z352,(R (R Z3099 u116 116) u128 128),Z352,Z352⟩,⟨Z1078,Z3832,Z1078,Z1078⟩,(R Z1786 u33 33),Z2365⟩,⟨⟨Z555,Z3339,Z555,Z555⟩,Z1232,Z1924,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨Z151,(R u118 Z2772 118),Z151,Z151⟩,⟨(R Z721 u80 80),Z3542,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1412,Z2078⟩,⟨⟨Z289,Z2983,Z289,Z289⟩,⟨Z972,Z3704,Z972,Z972⟩,Z1561,Z2241⟩,⟨⟨Z395,Z3140,Z395,Z395⟩,⟨Z1126,Z3861,Z1126,Z1126⟩,Z1818,Z2382⟩,⟨⟨(R Z587 u16 16),Z3394,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1248,(R u118 Z1964 118),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z2626 u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z617 u80 80),Z3446,(R Z617 u80 80),(R Z617 u80 80)⟩,(R Z1314 u30 30),Z2006⟩,⟨⟨Z180,Z2797,Z180,Z180⟩,⟨Z768,Z3611,Z768,Z768⟩,Z1441,(R u105 Z2146 105)⟩,⟨⟨Z310,(R (R Z3025 u57 57) u63 63),Z310,Z310⟩,⟨(R Z1015 u24 24),Z3769,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1724,Z2270⟩,⟨⟨Z498,(R Z3207 u128 128),Z498,Z498⟩,⟨Z1166,Z3897,Z1166,Z1166⟩,Z1862,(R u127 Z2422 127)⟩⟩,⟨⟨⟨Z87,Z2648,Z87,Z87⟩,⟨Z652,Z3491,Z652,Z652⟩,(R u25 Z1345 25),Z2023⟩,⟨⟨(R u1 Z206 1),Z2829,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z907 u17 17),Z3651,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u89 Z1492 89),(R u41 Z2184 41)⟩,⟨⟨Z335,Z3068,Z335,Z335⟩,⟨Z1045,Z3803,Z1045,Z1045⟩,(R Z1761 u97 97),(R u105 Z2313 105)⟩,⟨⟨Z529,Z3323,Z529,Z529⟩,Z1187,(R Z1897 u33 33),Z2463⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u113 Z2718 113),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R (R Z697 u6 6) u16 16) u30 30) u46 46),Z3522,(R (R (R (R Z697 u6 6) u16 16) u30 30) u46 46),(R (R (R (R Z697 u6 6) u16 16) u30 30) u46 46)⟩,Z1399,Z2066⟩,⟨⟨Z244,(R u118 Z2882 118),Z244,Z244⟩,⟨Z944,Z3677,Z944,Z944⟩,Z1545,Z2229⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R (R Z3103 u116 116) u128 128),(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R Z1090 u81 81),Z3847,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1797,Z2369⟩,⟨⟨(R Z560 u73 73),Z3345,(R Z560 u73 73),(R Z560 u73 73)⟩,Z1236,(R (R (R (R Z1948 u6 6) u40 40) u46 46) u54 54),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨Z155,(R u118 Z2776 118),Z155,Z155⟩,⟨Z736,Z3557,Z736,Z736⟩,Z1425,(R u41 Z2086 41)⟩,⟨⟨Z293,Z2987,Z293,Z293⟩,⟨(R Z986 u81 81),Z3730,(R Z986 u81 81),(R Z986 u81 81)⟩,(R Z1579 u63 63),Z2254⟩,⟨⟨Z402,(R u127 Z3147 127),Z402,Z402⟩,⟨(R u118 Z1130 118),Z3865,(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z1832,Z2389⟩,⟨⟨(R Z591 u16 16),Z3412,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1253,(R u118 Z1970 118),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2636,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z622,Z3452,Z622,Z622⟩,(R u89 Z1318 89),Z2010⟩,⟨⟨Z184,(R Z2813 u63 63),Z184,Z184⟩,⟨(R (R Z774 u80 80) u95 95),Z3616,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,Z1447,(R u105 Z2150 105)⟩,⟨⟨Z317,Z3033,Z317,Z317⟩,⟨Z1021,Z3776,Z1021,Z1021⟩,(R Z1736 u33 33),Z2276⟩,⟨⟨Z502,(R u127 Z3254 127),Z502,Z502⟩,⟨(R Z1170 u24 24),Z3903,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z1868 u116 116),Z2426⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2681,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z659,Z3498,Z659,Z659⟩,(R u25 Z1355 25),Z2027⟩,⟨⟨(R u1 Z213 1),(R u127 Z2833 127),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z922,Z3656,Z922,Z922⟩,Z1530,(R u105 Z2198 105)⟩,⟨⟨Z342,(R Z3075 u64 64),Z342,Z342⟩,⟨Z1056,Z3824,Z1056,Z1056⟩,Z1771,(R u105 Z2320 105)⟩,⟨⟨(R Z536 u9 9),Z3327,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1197,Z1906,(R Z2483 u80 80)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u113 Z2725 113),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z705,Z3528,Z705,Z705⟩,Z1403,Z2070⟩,⟨⟨Z281,Z2958,Z281,Z281⟩,⟨(R Z958 u17 17),Z3683,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1549,Z2233⟩,⟨⟨Z380,Z3114,Z380,Z380⟩,⟨Z1095,Z3852,Z1095,Z1095⟩,Z1801,Z2373⟩,⟨⟨Z567,Z3357,Z567,Z567⟩,Z1240,Z1954,(R u49 Z2526 49)⟩⟩,⟨⟨⟨Z159,(R u118 Z2780 118),Z159,Z159⟩,⟨Z740,Z3570,Z740,Z740⟩,Z1429,(R u105 Z2102 105)⟩,⟨⟨Z297,(R Z2994 u121 121),Z297,Z297⟩,⟨Z992,Z3753,Z992,Z992⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),Z2258⟩,⟨⟨Z459,(R (R (R Z3180 u30 30) u54 54) u64 64),Z459,Z459⟩,⟨(R u118 Z1136 118),Z3870,(R u118 Z1136 118),(R u118 Z1136 118)⟩,(R Z1839 u40 40),(R Z2403 u63 63)⟩,⟨⟨Z599,Z3424,Z599,Z599⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1989,(R u49 Z2586 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2600,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z607,Z3433,Z607,Z607⟩,Z1288,Z1996⟩,⟨⟨Z173,(R u118 Z2785 118),Z173,Z173⟩,⟨(R Z746 u16 16),Z3578,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1434,(R u41 Z2120 41)⟩,⟨⟨Z303,Z3008,Z303,Z303⟩,⟨Z1004,Z3760,Z1004,Z1004⟩,(R (R Z1654 u95 95) u128 128),Z2263⟩,⟨⟨Z476,(R u118 Z3189 118),Z476,Z476⟩,⟨Z1148,Z3876,Z1148,Z1148⟩,Z1845,Z2412⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2641,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z633,Z3460,Z633,Z633⟩,(R u89 Z1323 89),Z2016⟩,⟨⟨Z189,Z2819,Z189,Z189⟩,⟨Z896,Z3632,Z896,Z896⟩,(R u25 Z1465 25),Z2170⟩,⟨⟨Z328,(R u127 Z3044 127),Z328,Z328⟩,⟨(R Z1037 u116 116),Z3789,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1752,(R u41 Z2294 41)⟩,⟨⟨Z512,(R (R u127 (R Z3262 u95 95) 127) u128 128),Z512,Z512⟩,⟨Z1175,Z3910,Z1175,Z1175⟩,Z1874,(R (R (R Z2456 u40 40) u46 46) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u49 Z2699 49),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z670 u73 73),Z3508,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u89 Z1370 89),Z2059⟩,⟨⟨(R u65 Z227 65),(R (R (R Z2863 u24 24) u40 40) u54 54),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z931 u81 81),Z3666,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1538,(R u105 Z2209 105)⟩,⟨⟨Z347,Z3082,Z347,Z347⟩,⟨Z1071,Z3829,Z1071,Z1071⟩,Z1782,Z2359⟩,⟨⟨Z546,Z3334,Z546,Z546⟩,Z1229,(R Z1920 u97 97),(R u49 Z2490 49)⟩⟩,⟨⟨⟨Z148,(R u118 Z2769 118),Z148,Z148⟩,⟨(R Z718 u80 80),Z3536,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1409,Z2075⟩,⟨⟨Z286,Z2965,Z286,Z286⟩,⟨Z969,Z3699,Z969,Z969⟩,Z1556,Z2238⟩,⟨⟨Z389,(R u127 Z3134 127),Z389,Z389⟩,⟨(R (R (R Z1120 u6 6) u30 30) u54 54),Z3857,(R (R (R Z1120 u6 6) u30 30) u54 54),(R (R (R Z1120 u6 6) u30 30) u54 54)⟩,(R Z1814 u97 97),Z2379⟩,⟨⟨Z581,Z3385,Z581,Z581⟩,Z1245,Z1959,(R u118 (R u113 Z2553 113) 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u113 Z2615 113),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z614 u80 80),Z3439,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u25 Z1296 25),(R Z2000 u40 40)⟩,⟨⟨Z177,Z2791,Z177,Z177⟩,⟨Z761,Z3608,Z761,Z761⟩,Z1438,(R u41 Z2127 41)⟩,⟨⟨Z307,(R (R Z3021 u57 57) u63 63),Z307,Z307⟩,⟨(R Z1011 u24 24),Z3764,(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R (R Z1658 u80 80) u128 128),Z2267⟩,⟨⟨(R Z484 u9 9),(R u118 Z3201 118),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1162,Z3881,Z1162,Z1162⟩,Z1853,(R u127 Z2416 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2645,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z646,Z3467,Z646,Z646⟩,(R u25 Z1342 25),Z2020⟩,⟨⟨Z193,Z2823,Z193,Z193⟩,⟨Z901,Z3641,Z901,Z901⟩,(R u89 Z1480 89),(R u41 Z2181 41)⟩,⟨⟨Z332,Z3060,Z332,Z332⟩,⟨(R Z1041 u116 116),Z3794,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1756,(R u105 Z2307 105)⟩,⟨⟨Z520,Z3319,Z520,Z520⟩,Z1181,Z1881,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u118 (R u113 Z2712 113) 118),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z3514,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,(R u89 Z1383 89),Z2063⟩,⟨⟨(R u65 Z237 65),(R u118 Z2869 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z941,Z3672,Z941,Z941⟩,Z1542,Z2221⟩,⟨⟨Z353,(R (R Z3100 u116 116) u128 128),Z353,Z353⟩,⟨Z1082,Z3842,Z1082,Z1082⟩,(R Z1789 u33 33),Z2366⟩,⟨⟨Z556,Z3340,Z556,Z556⟩,Z1233,(R (R (R Z1945 u40 40) u46 46) u54 54),(R u113 Z2506 113)⟩⟩,⟨⟨⟨Z152,(R u118 Z2773 118),Z152,Z152⟩,⟨Z722,Z3543,Z722,Z722⟩,Z1413,Z2079⟩,⟨⟨Z290,Z2984,Z290,Z290⟩,⟨Z980,Z3706,Z980,Z980⟩,Z1567,Z2242⟩,⟨⟨Z398,Z3141,Z398,Z398⟩,⟨Z1127,Z3862,Z1127,Z1127⟩,Z1820,Z2384⟩,⟨⟨(R Z588 u16 16),Z3395,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1249,(R u118 Z1966 118),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z618,Z3447,Z618,Z618⟩,(R u89 Z1315 89),Z2007⟩,⟨⟨Z181,Z2803,Z181,Z181⟩,⟨(R (R Z771 u80 80) u95 95),Z3613,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,Z1442,(R u105 Z2147 105)⟩,⟨⟨Z314,(R u127 Z3030 127),Z314,Z314⟩,⟨Z1017,Z3771,Z1017,Z1017⟩,Z1725,Z2271⟩,⟨⟨Z499,(R u127 Z3248 127),Z499,Z499⟩,⟨Z1167,Z3898,Z1167,Z1167⟩,(R Z1865 u116 116),Z2423⟩⟩,⟨⟨⟨Z88,Z2650,Z88,Z88⟩,⟨Z653,Z3493,Z653,Z653⟩,(R u25 Z1352 25),Z2024⟩,⟨⟨(R u1 Z207 1),(R u127 Z2830 127),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z908 u17 17),Z3652,(R Z908 u17 17),(R Z908 u17 17)⟩,(R Z1497 u95 95),(R u41 Z2185 41)⟩,⟨⟨Z336,Z3072,Z336,Z336⟩,⟨Z1046,Z3820,Z1046,Z1046⟩,(R Z1763 u97 97),(R u105 Z2314 105)⟩,⟨⟨Z530,Z3324,Z530,Z530⟩,Z1193,Z1899,Z2466⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u113 Z2719 113),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z702,Z3524,Z702,Z702⟩,Z1400,Z2067⟩,⟨⟨Z275,(R (R Z2891 u116 116) u128 128),Z275,Z275⟩,⟨Z946,Z3679,Z946,Z946⟩,Z1546,Z2230⟩,⟨⟨(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40),(R (R Z3104 u116 116) u128 128),(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40),(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40)⟩,⟨(R Z1091 u81 81),Z3848,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1798,Z2370⟩,⟨⟨(R Z562 u73 73),Z3347,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1237,(R (R (R Z1949 u6 6) u46 46) u54 54),Z2522⟩⟩,⟨⟨⟨Z156,(R u118 Z2777 118),Z156,Z156⟩,⟨Z737,Z3559,Z737,Z737⟩,Z1426,(R u41 Z2090 41)⟩,⟨⟨Z294,Z2988,Z294,Z294⟩,⟨(R Z988 u81 81),Z3733,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1606,Z2255⟩,⟨⟨(R Z403 u80 80),(R Z3156 u121 121),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u118 Z1131 118),Z3866,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z1833,Z2391⟩,⟨⟨Z593,Z3417,Z593,Z593⟩,(R u25 Z1256 25),Z1972,(R u49 Z2577 49)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u6 6),Z2637,(R Z61 u6 6),(R Z61 u6 6)⟩,⟨Z626,Z3454,Z626,Z626⟩,(R u89 Z1319 89),Z2012⟩,⟨⟨Z185,(R u127 Z2815 127),Z185,Z185⟩,⟨(R (R Z775 u80 80) u95 95),Z3617,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,(R u25 Z1458 25),(R u105 Z2151 105)⟩,⟨⟨Z318,Z3034,Z318,Z318⟩,⟨Z1023,Z3783,Z1023,Z1023⟩,(R Z1737 u33 33),(R u41 Z2287 41)⟩,⟨⟨Z503,(R (R u127 Z3258 127) u128 128),Z503,Z503⟩,⟨(R Z1171 u24 24),Z3904,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R Z1869 u116 116),(R u127 Z2427 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u49 Z2692 49),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z660,Z3500,Z660,Z660⟩,(R u25 Z1356 25),Z2028⟩,⟨⟨(R Z218 u6 6),Z2836,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z923,Z3658,Z923,Z923⟩,Z1534,(R u105 Z2199 105)⟩,⟨⟨Z343,Z3076,Z343,Z343⟩,⟨Z1057,Z3825,Z1057,Z1057⟩,Z1772,(R u105 Z2321 105)⟩,⟨⟨(R Z538 u9 9),Z3328,(R Z538 u9 9),(R Z538 u9 9)⟩,(R Z1198 u95 95),Z1911,(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨⟨Z139,(R u118 Z2762 118),Z139,Z139⟩,⟨Z707,Z3530,Z707,Z707⟩,Z1405,Z2071⟩,⟨⟨Z282,Z2959,Z282,Z282⟩,⟨(R Z960 u17 17),Z3684,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1550,Z2234⟩,⟨⟨Z382,Z3115,Z382,Z382⟩,⟨(R (R (R Z1116 u6 6) u24 24) u30 30),Z3853,(R (R (R Z1116 u6 6) u24 24) u30 30),(R (R (R Z1116 u6 6) u24 24) u30 30)⟩,Z1808,Z2374⟩,⟨⟨Z569,Z3363,Z569,Z569⟩,Z1241,Z1955,(R u49 Z2530 49)⟩⟩,⟨⟨⟨Z160,(R u118 Z2781 118),Z160,Z160⟩,⟨Z742,Z3572,Z742,Z742⟩,Z1430,(R u105 Z2106 105)⟩,⟨⟨Z298,(R Z2996 u121 121),Z298,Z298⟩,⟨Z993,Z3754,Z993,Z993⟩,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z2259⟩,⟨⟨Z470,(R (R (R Z3181 u30 30) u46 46) u64 64),Z470,Z470⟩,⟨(R u118 Z1137 118),Z3871,(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R Z1840 u40 40),(R Z2405 u63 63)⟩,⟨⟨Z600,Z3425,Z600,Z600⟩,(R u89 Z1272 89),Z1991,(R u49 Z2587 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2612 113),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z611,Z3434,Z611,Z611⟩,(R u25 Z1290 25),Z1997⟩,⟨⟨Z174,(R u118 Z2786 118),Z174,Z174⟩,⟨(R Z747 u16 16),Z3579,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1435,(R u41 Z2121 41)⟩,⟨⟨Z304,Z3009,Z304,Z304⟩,⟨Z1005,Z3761,Z1005,Z1005⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2264⟩,⟨⟨Z477,Z3191,Z477,Z477⟩,⟨Z1159,Z3877,Z1159,Z1159⟩,Z1846,Z2413⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2642,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z634,Z3462,Z634,Z634⟩,(R u89 Z1324 89),Z2017⟩,⟨⟨Z190,Z2820,Z190,Z190⟩,⟨Z897,Z3635,Z897,Z897⟩,(R u25 Z1466 25),(R u41 Z2171 41)⟩,⟨⟨Z329,Z3045,Z329,Z329⟩,⟨(R Z1038 u116 116),Z3791,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1753,(R u41 Z2295 41)⟩,⟨⟨Z517,(R u127 (R Z3263 u95 95) 127),Z517,Z517⟩,⟨Z1177,Z3911,Z1177,Z1177⟩,Z1875,(R (R (R Z2457 u16 16) u40 40) u46 46)⟩⟩,⟨⟨⟨Z113,(R u49 Z2700 49),Z113,Z113⟩,⟨Z671,Z3509,Z671,Z671⟩,(R u89 Z1371 89),Z2060⟩,⟨⟨(R u65 Z231 65),(R (R (R (R Z2864 u24 24) u40 40) u54 54) u64 64),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z933 u81 81),Z3668,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1539,(R u105 Z2210 105)⟩,⟨⟨Z348,Z3088,Z348,Z348⟩,⟨Z1072,Z3830,Z1072,Z1072⟩,Z1784,Z2363⟩,⟨⟨Z547,Z3335,Z547,Z547⟩,Z1230,(R Z1922 u97 97),(R u49 Z2491 49)⟩⟩,⟨⟨⟨Z149,(R u118 Z2770 118),Z149,Z149⟩,⟨(R Z719 u80 80),Z3538,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1410,Z2076⟩,⟨⟨Z287,(R Z2970 u57 57),Z287,Z287⟩,⟨Z970,Z3701,Z970,Z970⟩,Z1558,Z2239⟩,⟨⟨Z391,(R u127 Z3135 127),Z391,Z391⟩,⟨(R (R (R (R Z1121 u6 6) u24 24) u30 30) u54 54),Z3859,(R (R (R (R Z1121 u6 6) u24 24) u30 30) u54 54),(R (R (R (R Z1121 u6 6) u24 24) u30 30) u54 54)⟩,(R Z1815 u97 97),Z2380⟩,⟨⟨Z585,Z3392,Z585,Z585⟩,Z1246,(R u118 Z1960 118),(R u118 (R u113 Z2554 113) 118)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u113 Z2616 113),Z35,Z35⟩,⟨Z615,Z3441,Z615,Z615⟩,(R u25 Z1297 25),(R Z2001 u40 40)⟩,⟨⟨Z178,Z2793,Z178,Z178⟩,⟨Z763,Z3609,Z763,Z763⟩,Z1439,(R u105 Z2144 105)⟩,⟨⟨Z308,(R (R Z3022 u57 57) u63 63),Z308,Z308⟩,⟨(R Z1012 u24 24),Z3765,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1712,Z2268⟩,⟨⟨Z496,(R u118 Z3202 118),Z496,Z496⟩,⟨Z1163,Z3893,Z1163,Z1163⟩,Z1857,Z2417⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2646,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z647,Z3488,Z647,Z647⟩,(R u25 Z1343 25),Z2021⟩,⟨⟨Z194,(R u127 Z2827 127),Z194,Z194⟩,⟨Z902,Z3644,Z902,Z902⟩,(R u89 Z1490 89),(R u41 Z2182 41)⟩,⟨⟨Z333,Z3066,Z333,Z333⟩,⟨Z1042,Z3799,Z1042,Z1042⟩,Z1757,(R u105 Z2308 105)⟩,⟨⟨Z521,Z3320,Z521,Z521⟩,Z1184,Z1885,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u118 (R u113 Z2713 113) 118),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R (R Z695 u6 6) u16 16) u30 30) u46 46),Z3515,(R (R (R (R Z695 u6 6) u16 16) u30 30) u46 46),(R (R (R (R Z695 u6 6) u16 16) u30 30) u46 46)⟩,(R Z1392 u95 95),Z2064⟩,⟨⟨(R u65 Z238 65),(R u118 Z2870 118),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z942,Z3674,Z942,Z942⟩,Z1543,Z2223⟩,⟨⟨(R (R (R Z374 u6 6) u16 16) u24 24),(R Z3101 u128 128),(R (R (R Z374 u6 6) u16 16) u24 24),(R (R (R Z374 u6 6) u16 16) u24 24)⟩,⟨Z1083,Z3843,Z1083,Z1083⟩,(R Z1791 u33 33),Z2367⟩,⟨⟨Z557,Z3341,Z557,Z557⟩,Z1234,(R (R (R Z1946 u6 6) u40 40) u46 46),(R u113 Z2507 113)⟩⟩,⟨⟨⟨Z153,(R u118 Z2774 118),Z153,Z153⟩,⟨(R Z723 u80 80),Z3553,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1414,Z2080⟩,⟨⟨Z291,Z2985,Z291,Z291⟩,⟨Z981,Z3719,Z981,Z981⟩,Z1570,Z2243⟩,⟨⟨(R Z400 u80 80),(R u127 Z3145 127),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u118 Z1128 118),Z3863,(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z1821,Z2386⟩,⟨⟨Z589,Z3397,Z589,Z589⟩,Z1250,(R u118 Z1967 118),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2634,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z620,Z3449,Z620,Z620⟩,(R u89 Z1316 89),Z2008⟩,⟨⟨Z182,Z2806,Z182,Z182⟩,⟨(R Z772 u80 80),Z3614,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1443,(R u105 Z2148 105)⟩,⟨⟨Z315,(R u127 Z3031 127),Z315,Z315⟩,⟨Z1018,Z3773,Z1018,Z1018⟩,Z1730,Z2272⟩,⟨⟨Z500,(R u127 Z3249 127),Z500,Z500⟩,⟨Z1168,Z3901,Z1168,Z1168⟩,Z1866,(R u127 Z2424 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2651,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z654,Z3495,Z654,Z654⟩,(R u25 Z1353 25),Z2025⟩,⟨⟨(R u1 Z211 1),(R u127 Z2831 127),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z920,Z3653,Z920,Z920⟩,Z1528,Z2195⟩,⟨⟨Z340,(R Z3073 u64 64),Z340,Z340⟩,⟨Z1050,Z3821,Z1050,Z1050⟩,Z1765,(R u105 Z2315 105)⟩,⟨⟨Z531,Z3325,Z531,Z531⟩,(R Z1195 u95 95),Z1900,Z2472⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u113 Z2720 113),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z703,Z3525,Z703,Z703⟩,Z1401,Z2068⟩,⟨⟨Z276,Z2946,Z276,Z276⟩,⟨Z953,Z3680,Z953,Z953⟩,Z1547,Z2231⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3105,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R Z1093 u81 81),Z3849,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1799,Z2371⟩,⟨⟨(R Z564 u73 73),Z3349,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1238,(R (R (R (R Z1950 u6 6) u40 40) u46 46) u54 54),(R u49 Z2524 49)⟩⟩,⟨⟨⟨Z157,(R u118 Z2778 118),Z157,Z157⟩,⟨Z738,Z3560,Z738,Z738⟩,Z1427,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z295,Z2991,Z295,Z295⟩,⟨Z989,Z3735,Z989,Z989⟩,(R (R (R Z1627 u16 16) u24 24) u30 30),Z2256⟩,⟨⟨(R Z404 u80 80),Z3158,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1133,Z3868,Z1133,Z1133⟩,Z1834,Z2397⟩,⟨⟨Z594,Z3418,Z594,Z594⟩,(R u25 Z1257 25),Z1977,(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z2638,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z627,Z3455,Z627,Z627⟩,(R u89 Z1320 89),Z2013⟩,⟨⟨Z186,Z2816,Z186,Z186⟩,⟨Z883,Z3618,Z883,Z883⟩,(R u25 Z1459 25),(R u105 Z2152 105)⟩,⟨⟨Z319,Z3035,Z319,Z319⟩,⟨Z1029,Z3784,Z1029,Z1029⟩,Z1749,(R u41 Z2288 41)⟩,⟨⟨Z504,(R (R u127 (R Z3259 u95 95) 127) u128 128),Z504,Z504⟩,⟨(R Z1172 u24 24),Z3907,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z1870 u116 116),(R u127 Z2428 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u49 Z2693 49),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z666 u73 73),Z3503,(R Z666 u73 73),(R Z666 u73 73)⟩,(R u25 Z1357 25),Z2029⟩,⟨⟨(R u65 Z221 65),Z2840,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z924,Z3660,Z924,Z924⟩,Z1535,(R u105 Z2200 105)⟩,⟨⟨Z344,(R Z3077 u64 64),Z344,Z344⟩,⟨(R Z1067 u17 17),Z3826,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1773,Z2326⟩,⟨⟨Z543,Z3331,Z543,Z543⟩,(R Z1199 u95 95),Z1912,(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨⟨Z141,(R u118 Z2763 118),Z141,Z141⟩,⟨Z714,Z3531,Z714,Z714⟩,Z1406,Z2072⟩,⟨⟨Z283,Z2961,Z283,Z283⟩,⟨(R Z962 u17 17),Z3686,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1551,Z2235⟩,⟨⟨Z383,(R (R Z3127 u57 57) u63 63),Z383,Z383⟩,⟨(R (R (R Z1117 u24 24) u30 30) u54 54),Z3854,(R (R (R Z1117 u24 24) u30 30) u54 54),(R (R (R Z1117 u24 24) u30 30) u54 54)⟩,Z1809,Z2375⟩,⟨⟨Z575,Z3368,Z575,Z575⟩,Z1242,(R u118 Z1956 118),(R u49 Z2531 49)⟩⟩,⟨⟨⟨Z161,(R u118 Z2782 118),Z161,Z161⟩,⟨Z743,Z3574,Z743,Z743⟩,Z1431,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z299,(R Z2997 u121 121),Z299,Z299⟩,⟨Z997,Z3756,Z997,Z997⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2260⟩,⟨⟨Z471,(R (R (R (R Z3182 u30 30) u46 46) u54 54) u64 64),Z471,Z471⟩,⟨(R u118 Z1139 118),Z3872,(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R Z1841 u40 40),(R Z2408 u63 63)⟩,⟨⟨Z601,Z3427,Z601,Z601⟩,(R u89 Z1273 89),Z1992,(R u49 Z2588 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700048 ok700048)
